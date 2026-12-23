import RCompress.Formats.Brotli.ParallelRead
import RCompress.Algorithms.DirectPackets
import RCompress.Algorithms.SegmentJobs
import RCompress.Algorithms.ParseTrim
import RCompress.Algorithms.RecentPolicy

/-!
An encoder that several jobs run and whose stream several workers read.

A segment becomes one compressed meta-block. It has one literal tree, and its codes are
trained for it alone. An empty last meta-block ends the stream. The parse of a segment is
any function of the last window of input and of the segment. The hash-chain parse of the
reference encoder is an instance, and so is every valid parse on a finder with the newest
positions.

The distance codes are right for every ring in front of the segment. This is the only
condition on them. `explicit` names every distance by its number. `own` uses a short code
where the distance has been recorded in the segment itself.

The segments may follow a lead, which is any chain of meta-blocks. So the first segment
can use literal contexts and the four distances that every stream starts with.

`segment_ahead` proves that a worker without the output in front reads such a meta-block,
from an unknown ring and at any bit position, and finds the tokens of the parse.
`stream_jobs` proves that the number of jobs leaves no trace in the stream, `stream_ahead`
that every meta-block behind the lead is read ahead, and `stream_decode` that the formal
decoder returns the input. The statements say nothing about the size of the stream.
-/
namespace RCompress.Brotli.SegmentWriter
open Wire LZ Encode ReadAhead

variable {e : Environment} {w n d k bit pos : Nat} {lim : Limits} {prior xs : Bytes}
  {ps : List Phrase} {mode : Config} {bs : Books} {ts : Trees} {q : Partial} {rest : Bits}

/-! ## One meta-block -/

/-- The header of a compressed meta-block with n bytes that is not the last one. -/
def openHeader (n : Nat) : Bits :=
  false :: (low 2 (Uniform.extra n) ++ (low (16+4*Uniform.extra n) (n-1) ++ [false]))

theorem open_ok (lo : 0 < n) (hi : n ≤ 16777216) :
    header.accepts ⟨false,.coded n⟩ (openHeader n) := by
  apply accept_of_run
  have size : Uniform.extra n < 3 := by unfold Uniform.extra; grind
  have fit : n-1 < 2^(16+4*Uniform.extra n) := by
    unfold Uniform.extra; split <;> try omega
    split <;> omega
  have valid : ¬(Uniform.extra n ≠ 0 ∧ n-1 < 2^(12+4*Uniform.extra n)) := by
    unfold Uniform.extra; split <;> try omega
    split <;> omega
  simp [header,details,openHeader,readLow_emit (by omega : Uniform.extra n < 2^2),
    Nat.ne_of_lt size,readLow_emit fit,valid,Nat.sub_add_cancel lo]

/-- A code that names the same distance behind every ring refers to a known entry. -/
theorem sees_right {p : Distances} {i : Index} (right : ∀ r, q.Agrees r → i.Valid p r d) :
    q.sees i.code = true := by
  cases seen : q.sees i.code with
  | true => rfl
  | false =>
    obtain ⟨a,b,one,two,_,_,differ⟩ := Partial.short_open (p := p) (extra := i.extra) seen
    exact absurd ((right a one).2.2.1.trans (right b two).2.2.1.symm) differ

/-- The last packet of a segment has literals only. -/
theorem glance_tail {hide : Bool} (good : Command.Valid ⟨xs.length,n,hide⟩)
    (send : Compatible bs ts ⟨xs,n,hide,none⟩) (rest : Bits) :
    glance e (ts.coding mode.params) {} q pos xs.length
      (wire mode.params bs ⟨xs,n,hide,none⟩ ++ rest) = .done (xs.map .lit,q,{},rest) := by
  have parsed := Grammar.run_append _ (ending good send e ⟨#[],q.fill {}⟩ mode.params) rest
  unfold glance
  rw [show (instruction e.context (ts.coding mode.params) {} (q.fill {}) 0 0 xs.length).run
    (wire mode.params bs ⟨xs,n,hide,none⟩ ++ rest) = _ from parsed]

/-- A packet with a copy. The copy is one token of the scan. -/
theorem glance_back {len : Nat} {hide : Bool} {i : Index}
    (good : Command.Valid ⟨xs.length,len,hide⟩) (send : Compatible bs ts ⟨xs,len,hide,some i⟩)
    (right : ∀ r, q.Agrees r → i.Valid mode.params r d) (reuse : hide = true → i.code = 0)
    (positive : 0 < len) (room : xs.length+len ≤ k) (near : d ≤ min e.window (pos+xs.length))
    (rest : Bits) :
    glance e (ts.coding mode.params) {} q pos k
      (wire mode.params bs ⟨xs,len,hide,some i⟩ ++ rest) =
        .done (xs.map .lit ++ [.copy d len],q.record i.code d,{},rest) := by
  have index := right _ (Partial.fill_agrees q {})
  obtain ⟨context,spec⟩ := linked (h := ⟨#[],q.fill {}⟩) (show xs.length < k by omega) good send
    index reuse e
  have parsed := Grammar.run_append _ spec rest
  unfold glance
  rw [show (instruction e.context (ts.coding mode.params) {} (q.fill {}) 0 0 k).run
    (wire mode.params bs ⟨xs,len,hide,some i⟩ ++ rest) = _ from parsed]
  dsimp only
  rw [ite_eq_left (sees_right right)]
  have fit : len ≤ k-xs.length := by omega
  simp only [effect,Nat.ne_of_gt index.2.2.2,near,fit,remember,↓reduceIte]

/-- A command that writes something makes progress. -/
theorem scan_step {c : Coding} {s s' : Categories} {q' q'' : Partial} {bits mid : Bits}
    {us vs : List Token} (positive : 0 < k)
    (first : glance e c s q pos k bits = .done (us,q',s',mid))
    (grow : 0 < ReadAhead.extent us)
    (later : scan e c s' q' (pos+ReadAhead.extent us) (k-ReadAhead.extent us) mid =
      .done (vs,q'',rest)) :
    scan e c s q pos k bits = .done (us++vs,q'',rest) := by
  exact scan_cons positive first (progress_iff.mpr (.inl (by omega))) later

/-- The body of a segment. The packets have to be right behind every ring that agrees with
    what is known. Then the scan finds the tokens of the parse. -/
theorem scan_data (room : lim.window ≤ e.window) (path : Meaning lim prior ps xs)
    {packets : List Packet} (q : Partial)
    (right : ∀ r, q.Agrees r → ∃ t, Schedule mode.params r ps packets t)
    (live : ∀ x ∈ packets, Compatible bs ts x) (rest : Bits) :
    ∃ q', scan e (ts.coding mode.params) {} q prior.length xs.length
      (data mode.params bs packets ++ rest) = .done (ps.flatMap Phrase.tokens,q',rest) := by
  induction path generalizing q packets with
  | nil h =>
    obtain ⟨_,sched⟩ := right _ (Partial.fill_agrees q {})
    cases sched
    exact ⟨q,by rw [scan]; rfl⟩
  | @literals h xs nonempty =>
    obtain ⟨_,sched⟩ := right _ (Partial.fill_agrees q {})
    cases sched with
    | cons spell later =>
      cases later
      cases spell with
      | @tail _ n hide good =>
        have first := glance_tail (e := e) (q := q) (pos := h.length) (mode := mode) good
          (live _ (List.mem_singleton.mpr rfl)) rest
        have size := extent_literals xs
        have step := scan_step (vs := []) (q'' := q) (rest := rest) nonempty first (by omega)
          (by rw [size,Nat.sub_self,scan]; rfl)
        exact ⟨q,by simpa [data,Phrase.tokens] using step⟩
  | @copy h ins d len block ps ys range produced copy path ih =>
    obtain ⟨_,sched⟩ := right _ (Partial.fill_agrees q {})
    cases sched with
    | @cons _ _ _ _ packet _ qs spell later =>
      obtain ⟨send,others⟩ := List.forall_mem_cons.mp live
      cases spell with
      | @back _ _ _ hide i good index reuse =>
        have valid (r : Recent) (agree : q.Agrees r) : i.Valid mode.params r d ∧
            ∃ t, Schedule mode.params (r.record i.code d) ps qs t := by
          obtain ⟨t,sched⟩ := right r agree
          cases sched with
          | cons spell later => cases spell with | back _ index _ => exact ⟨index,t,later⟩
        have reach : d ≤ min e.window (h.length+ins.length) := by
          have := copy.2.1
          rw [List.length_append] at this
          exact Nat.le_min.mpr ⟨Nat.le_trans range.1 room,this⟩
        have positive := range.2.1
        have first := glance_back (e := e) (pos := h.length) good send
          (fun r agree => (valid r agree).1) reuse positive
          (show ins.length+len ≤ (ins++(block++ys)).length by
            simp only [List.length_append]
            omega) reach (data mode.params bs qs ++ rest)
        obtain ⟨q',body⟩ := ih (q.record i.code d) (fun r agree => by
          obtain ⟨r,front,rfl⟩ := Partial.record_back agree
          exact (valid r front).2) others
        have size : ReadAhead.extent (ins.map Token.lit ++ [Token.copy d len]) =
            ins.length+len := by
          rw [extent_append,extent_literals]
          simp [ReadAhead.extent,Token.size]
        have front : h.length+(ins.length+len) = (h++ins++block).length := by
          simp only [List.length_append]
          omega
        have back : (ins++(block++ys)).length-(ins.length+len) = ys.length := by
          simp only [List.length_append]
          omega
        have step := scan_step (vs := ps.flatMap Phrase.tokens) (q'' := q') (rest := rest)
          (by simp only [List.length_append]; omega) first (by omega)
          (by rw [size,front,back]; exact body)
        exact ⟨q',by simpa [data,Phrase.tokens] using step⟩

/-! ## Distance codes for every ring in front -/

/-- A choice of packets that is right for every ring in front of the segment. -/
structure Spelling (w : Nat) (mode : Config) where
  packets : List Phrase → List Packet
  right : ∀ ps, (∀ x ∈ ps, Feasible w x) → ∀ r, ∃ t, Schedule mode.params r ps (packets ps) t

/-- Every distance is a number. -/
def explicit (width : legal w) (mode : Config) : Spelling w mode where
  packets := Encode.direct mode
  right _ valid r := direct_ok width valid mode r

/-- The packet that the recent policy of the library takes if its code refers to a known
    entry, and an explicit distance otherwise. -/
def choose (mode : Config) (q : Partial) (x : Phrase) : Packet :=
  let packet := immediate mode (q.fill {}) x
  match packet.index with
  | none => packet
  | some i => if q.sees i.code then packet else explicitPacket mode x

theorem choose_ok (width : legal w) {x : Phrase} (valid : Feasible w x) (mode : Config)
    {r : Recent} (agree : q.Agrees r) : ∃ t, Spells mode.params r x (choose mode q x) t := by
  have spell := option_sound (mode := mode) width valid
    (List.mem_of_mem_head? (immediate_first mode (q.fill {}) x))
  unfold choose
  generalize immediate mode (q.fill {}) x = packet at spell ⊢
  cases spell with
  | tail good => exact ⟨r,.tail good⟩
  | @back xs d n hide i good index reuse =>
    dsimp only
    split
    next seen =>
      obtain ⟨inside,extra,eq,positive⟩ := index
      have same := Partial.short_fill (p := mode.params) (extra := i.extra) agree seen {}
      exact ⟨_,.back good ⟨inside,extra,same.symm.trans eq,positive⟩ reuse⟩
    next => exact explicit_ok width valid mode r

/-- What is known of the ring behind a packet. -/
def behind (q : Partial) (x : Phrase) (packet : Packet) : Partial :=
  match x, packet.index with
  | .back _ d _, some i => q.record i.code d
  | _, _ => q

def ownPackets (mode : Config) : Partial → List Phrase → List Packet
  | _, [] => []
  | q, x::ps => choose mode q x :: ownPackets mode (behind q x (choose mode q x)) ps

theorem own_ok (width : legal w) (mode : Config) (ps : List Phrase)
    (valid : ∀ x ∈ ps, Feasible w x) {q : Partial} {r : Recent} (agree : q.Agrees r) :
    ∃ t, Schedule mode.params r ps (ownPackets mode q ps) t := by
  induction ps generalizing q r with
  | nil => exact ⟨r,.nil r⟩
  | cons x ps ih =>
    obtain ⟨first,others⟩ := List.forall_mem_cons.mp valid
    obtain ⟨m,spell⟩ := choose_ok width first mode agree
    have next : (behind q x (choose mode q x)).Agrees m := by
      generalize choose mode q x = packet at spell ⊢
      cases spell with
      | tail => exact agree
      | back => exact Partial.record_agrees agree
    obtain ⟨t,later⟩ := ih others next
    exact ⟨t,.cons spell later⟩

/-- **Short codes inside of a segment.** The first use of a distance names its number. Later
    ones may refer to it. Nothing refers to a distance in front of the segment. -/
def own (width : legal w) (mode : Config) : Spelling w mode where
  packets := ownPackets mode {}
  right ps valid r := own_ok width mode ps valid (Partial.agrees_unknown r)

variable {S : Spelling w mode}

/-- The meta-block of one segment with n bytes. -/
def segment (S : Spelling w mode) (method : Method) (n : Nat) (ps : List Phrase) : Bits :=
  match train method mode (S.packets ps) with
  | some x => openHeader n ++
      (preludeBits mode x.books ++ data mode.params x.books (S.packets ps))
  | none => []

/-- **A segment is read ahead.** A worker with an unknown ring, or with any ring, reads the
    meta-block at any bit position. It needs the number of bytes in front and finds the
    tokens of the parse. -/
theorem segment_ahead (room : lim.window ≤ e.window) (ordinary : e.large = false)
    (method : Method) (path : Meaning lim prior ps xs) (valid : ∀ x ∈ ps, Feasible w x)
    (size : Write.fits xs) (q : Partial) (bit : Nat) (rest : Bits) :
    ∃ q', block e bit q prior.length (segment S method xs.length ps ++ rest) =
      .done (false,ps.flatMap Phrase.tokens,q',rest) := by
  obtain ⟨_,sched⟩ := S.right ps valid {}
  obtain ⟨x,hit,ready⟩ := trained method sched
  obtain ⟨ts,described,live⟩ := ready.sends.wire
  obtain ⟨q',body⟩ := scan_data (e := e) room path q (fun r _ => S.right ps valid r) live rest
  have books := preamble described
  rw [← ordinary] at books
  have one := Grammar.run_append _ books (data mode.params x.books (S.packets ps) ++ rest)
  have flat : (ts.coding mode.params).Flat := coding_flat one rfl
  refine ⟨q',?_⟩
  have head := Grammar.run_append _ (open_ok size.1 size.2)
    (preludeBits mode x.books ++ (data mode.params x.books (S.packets ps) ++ rest))
  unfold segment
  simp only [hit,List.append_assoc]
  unfold ReadAhead.block
  rw [head]
  dsimp only
  unfold payload
  dsimp only
  rw [one]
  dsimp only
  rw [ite_eq_left flat,body]
  rfl

/-! ## The segments of an input -/

/-- A parse of segments that depends on the last window of the input in front. -/
structure Parse (w : Nat) where
  least : Nat
  tokens : Bytes → Bytes → List Token
  valid : ∀ h s, Expands (limits w least) h (tokens h s) s
  near : ∀ h s, tokens (retain (normal w).size h) s = tokens h s

/-- The hash-chain parse of the reference encoder. -/
def reference (w least slots depth : Nat) : Parse w where
  least := least
  tokens := Graph.encode (limits w least) slots depth
  valid := Graph.encode_spec (limits w least) slots depth
  near h s := by
    have cut := Graph.encode_tail (limits w least) slots depth h s (Nat.zero_le _)
    rw [List.take_zero,List.append_nil,List.drop_zero] at cut
    exact cut

/-- Any valid parse on what a finder with the K newest positions of every hash offers. -/
def onFinder (w least K : Nat) (hash : Bytes → Nat)
    (parse : Bytes → (Nat → Newest.Sight) → List Token)
    (valid : ∀ h s, Expands (limits w least) h
      (parse s (Newest.sight K (normal w).size hash h s)) s) : Parse w where
  least := least
  tokens h s := parse s (Newest.sight K (normal w).size hash h s)
  valid := valid
  near := Newest.parse_window parse K (normal w).size hash

variable {gs gs' : List (List Bytes)} {ctx : ContextTables} {src : Sources}

/-- What a job writes for the segment s behind the bytes h. -/
def piece (P : Parse w) (S : Spelling w mode) (method : Method) (h s : Bytes) : Bits :=
  segment S method s.length (phrases (P.tokens h s))

theorem piece_local (P : Parse w) (S : Spelling w mode) (method : Method) :
    Segments.Local (normal w).size (piece P S method) :=
  fun h s => by rw [piece,piece,P.near]

/-- The tokens of all segments and of the empty meta-block behind them. -/
def tokensOf (P : Parse w) : Bytes → List Bytes → List (List Token)
  | _, [] => [[]]
  | h, s::ss => P.tokens h s :: tokensOf P (h++s) ss

/-- Wider limits accept the same tokens. -/
theorem expands_wide {p r : Limits} (window : p.window ≤ r.window)
    (least : r.minLength ≤ p.minLength) (most : p.maxLength ≤ r.maxLength) {h out : Bytes}
    {us : List Token} (ok : Expands p h us out) : Expands r h us out := by
  induction ok with
  | nil h => exact .nil h
  | @cons h t ts first rest step _ ih =>
    refine .cons ?_ ih
    cases t with
    | lit => exact step
    | copy d n =>
      obtain ⟨⟨near,some_,low,high⟩,copy⟩ := step
      exact ⟨⟨Nat.le_trans near window,some_,Nat.le_trans least low,Nat.le_trans high most⟩,copy⟩

theorem tokensOf_spells (P : Parse w) (h : Bytes) (ss : List Bytes) :
    Spells (environment ctx src (normal w)).limits h (tokensOf P h ss) (ss++[[]]) := by
  induction ss generalizing h with
  | nil => exact ⟨.nil _,trivial⟩
  | cons s ss ih =>
    refine ⟨expands_wide (p := limits w P.least) ?_ (Nat.le_max_left ..) ?_ (P.valid h s),ih _⟩
    · exact Nat.le_refl _
    · exact (by decide : 16777216 ≤ 16779333)

/-- Every segment of the serial stream is read ahead. -/
theorem parts_pieces (P : Parse w) (S : Spelling w mode) (method : Method)
    (h : Bytes) (ss : List Bytes) (size : ∀ s ∈ ss, Write.fits s) (bit : Nat) (r : Recent)
    (fill : Bits) :
    Parts (environment ctx src (normal w)) (· = {}) bit r h.length
      (Segments.serial id (piece P S method) h ss ++ (stop ++ fill)) (tokensOf P h ss) fill := by
  induction ss generalizing h bit r with
  | nil =>
    refine .last (q := {}) (q' := {}) (r := r) rfl Partial.front_unknown ?_
    unfold ReadAhead.block
    rw [Segments.serial,List.nil_append,Grammar.run_append _ stop_ok fill]
    rfl
  | cons s ss ih =>
    obtain ⟨fits,size⟩ := List.forall_mem_cons.mp size
    have path := converted (P.valid h s)
    obtain ⟨q',first⟩ := segment_ahead (e := environment ctx src (normal w)) (S := S)
      (Nat.le_refl _) rfl method path (eligible path fits.2) fits {} bit
      (Segments.serial id (piece P S method) (h++s) ss ++ (stop ++ fill))
    rw [show (phrases (P.tokens h s)).flatMap Phrase.tokens = P.tokens h s by
      simpa [phrases] using restored [] (P.tokens h s)] at first
    rw [Segments.serial,List.append_assoc]
    refine .more (q := {}) (r := r) rfl Partial.front_unknown first ?_
    have next := ih (h++s) size
      (bit+((piece P S method h s ++ (Segments.serial id (piece P S method) (h++s) ss ++
        (stop ++ fill))).length -
        (Segments.serial id (piece P S method) (h++s) ss ++ (stop ++ fill)).length)) (q'.over r)
    have place : (h++s).length = h.length+ReadAhead.extent (P.tokens h s) := by
      rw [List.length_append,expands_extent (P.valid h s)]
    rw [place] at next
    exact next

/-! ## The stream -/

/-- The stream of all jobs: the window, the lead, the pieces and an empty last meta-block.
    The lead stands for the bytes h and may be empty. Each job gets the last window of
    input in front of its segments. -/
def stream (P : Parse w) (S : Spelling w mode) (method : Method) (h : Bytes) (lead : Bits)
    (gs : List (List Bytes)) : Bytes :=
  pack ((normal w).wire ++
    (lead ++ ((Segments.jobs (normal w).size id (piece P S method) h gs).flatten ++ stop)))

variable {h : Bytes} {lead : Bits}

/-- **The number of jobs leaves no trace.** -/
theorem stream_jobs (P : Parse w) (S : Spelling w mode) (method : Method)
    (same : gs.flatten = gs'.flatten) :
    stream P S method h lead gs = stream P S method h lead gs' := by
  rw [stream,stream,Segments.jobs_count (piece_local P S method) h same]

/-- **Every segment is read ahead.** The meta-blocks behind the lead fit together when each
    of them is read from an unknown ring. Their tokens are those of the parse. -/
theorem stream_ahead (width : legal w) (P : Parse w) (S : Spelling w mode) (method : Method)
    (size : ∀ s ∈ gs.flatten, Write.fits s) (r : Recent) :
    ∃ bs fill, unpack (stream P S method h lead gs) = (normal w).wire ++ (lead++bs) ∧
      (window false).run (unpack (stream P S method h lead gs)) = some (normal w,lead++bs) ∧
      Parts (environment ctx src (normal w)) (· = {})
        (8*(stream P S method h lead gs).length-bs.length) r h.length bs
        (tokensOf P h gs.flatten) fill ∧
      fill.length < 8 ∧ fill = List.replicate fill.length false := by
  let bits := (normal w).wire ++
    (lead ++ ((Segments.jobs (normal w).size id (piece P S method) h gs).flatten ++ stop))
  let fill := List.replicate (padding bits.length) false
  have whole : unpack (stream P S method h lead gs) = (normal w).wire ++ (lead ++
      (Segments.serial id (piece P S method) h gs.flatten ++ (stop ++ fill))) := by
    rw [stream,unpack_pack,align]
    change bits ++ fill = _
    simp only [bits,Segments.jobs_serial (piece_local P S method),List.append_assoc]
  refine ⟨_,fill,whole,?_,parts_pieces P S method h gs.flatten size _ r fill,?_,?_⟩
  · rw [whole]
    exact window_read (shared := false) (w := normal w) ⟨width.1,width.2⟩ _
  · rw [List.length_replicate]
    unfold padding
    omega
  · rw [List.length_replicate]

/-- **The formal decoder returns the input.** The lead is any chain of meta-blocks of the
    format. An encoder can use literal contexts and the first ring there. -/
theorem stream_decode (width : legal w) (P : Parse w) (S : Spelling w mode) (method : Method)
    {m : History} (first : Lead (environment ctx src (normal w)) (normal w).wire.length {} m lead)
    (size : ∀ s ∈ gs.flatten, Write.fits s) (plain : (environment ctx src (normal w)).Plain)
    {limit : Nat} (le : m.bytes.size+gs.flatten.flatten.length ≤ limit) :
    decode ctx src false limit (stream P S method m.bytes.toList lead gs) =
      some (m.bytes.toList++gs.flatten.flatten) := by
  obtain ⟨bs,fill,whole,start,parts,fit⟩ := stream_ahead (ctx := ctx) (src := src)
    (h := m.bytes.toList) (lead := lead) width P S method size m.recent
  have total := congrArg List.length whole
  rw [unpack_length,List.length_append] at total
  rw [Array.length_toList] at parts
  have done := segments_decode plain start
    (by rw [show 8*(stream P S method m.bytes.toList lead gs).length-(lead++bs).length =
      (normal w).wire.length by omega]; exact first) parts fit
    (tokensOf_spells P m.bytes.toList gs.flatten) (limit := limit) (by simpa using le)
  simpa using done

/-- **The bytes of a decoder with several workers.** Every worker writes the bytes that it
    knows behind the bytes h of the lead, and one pass runs the copies that wait. The
    buffer then holds the input. -/
theorem stream_settle (P : Parse w) {rule : List Deferred.Cell → Nat → Nat → Bool}
    (careful : Deferred.Careful rule) {buf : Bytes}
    (len : buf.length = h.length+gs.flatten.flatten.length)
    (front : ∀ i, i < h.length → buf[i]? = h[i]?)
    (known : ∀ (i : Nat) (b : UInt8),
      (Deferred.cellsOf rule (tokensOf P h gs.flatten))[i]? = some (some b) →
        buf[h.length+i]? = some b) :
    Deferred.settle buf (Deferred.listsOf rule h.length (tokensOf P h gs.flatten)) =
      h++gs.flatten.flatten := by
  have run := (tokensOf_spells (ctx := contextTables) (src := { staticLists := [] }) P h
    gs.flatten).expands
  rw [List.flatten_append,show ([[]] : List Bytes).flatten = [] from rfl,List.append_nil] at run
  exact Deferred.settle_segments careful run (by simpa using len) front known

end RCompress.Brotli.SegmentWriter
