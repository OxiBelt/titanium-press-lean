import RCompress.Formats.Brotli.ParallelRead
import RCompress.Algorithms.DirectPackets
import RCompress.Algorithms.SegmentJobs
import RCompress.Algorithms.ParseTrim

/-!
An encoder that several jobs run and whose stream several workers read.

A segment becomes one compressed meta-block. All of its distances are explicit, it has one
literal tree, and its codes are trained for it alone. An empty last meta-block ends the
stream. The parse of a segment is any function of the last window of input and of the
segment. The hash-chain parse of the reference encoder is an instance.

`segment_ahead` proves that a worker without the output in front reads such a meta-block,
from an unknown ring and at any bit position, and finds the tokens of the parse.
`stream_jobs` proves that the number of jobs leaves no trace in the stream, `stream_ahead`
that every meta-block of the stream is read ahead, and `stream_decode` that the formal
decoder returns the input.

The statements say nothing about the size of the stream. Codes and distances could be
chosen better, and a segment may also have short codes for its own distances.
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

/-- An explicit distance does not depend on the ring. -/
theorem sees_explicit {code : Nat} (large : 16 ≤ code) : q.sees code = true := by
  unfold Partial.sees
  split
  all_goals first | omega | rw [ite_eq_right (by omega),ite_eq_right (by omega)]

/-- The last packet of a segment has literals only. -/
theorem glance_tail (valid : Feasible w (.tail xs))
    (send : Compatible bs ts (explicitPacket mode (.tail xs))) (rest : Bits) :
    glance e (ts.coding mode.params) {} q pos xs.length
      (wire mode.params bs (explicitPacket mode (.tail xs)) ++ rest) =
        .done (xs.map .lit,q,{},rest) := by
  have good : Command.Valid ⟨xs.length,2,false⟩ := Write.fill_valid valid.2
  have parsed := Grammar.run_append _ (ending good send e ⟨#[],q.fill {}⟩ mode.params) rest
  unfold glance
  rw [show (instruction e.context (ts.coding mode.params) {} (q.fill {}) 0 0 xs.length).run
    (wire mode.params bs (explicitPacket mode (.tail xs)) ++ rest) = _ from parsed]

/-- A packet with a copy. The copy is one token of the scan. -/
theorem glance_back {len : Nat} (width : legal w) (valid : Feasible w (.back xs d len))
    (send : Compatible bs ts (explicitPacket mode (.back xs d len))) (room : xs.length+len ≤ k)
    (near : d ≤ min e.window (pos+xs.length)) (rest : Bits) :
    ∃ q', glance e (ts.coding mode.params) {} q pos k
      (wire mode.params bs (explicitPacket mode (.back xs d len)) ++ rest) =
        .done (xs.map .lit ++ [.copy d len],q',{},rest) := by
  obtain ⟨positive,bound,short,total⟩ := valid
  have enough := Nat.le_trans (Nat.le_trans bound (size_bound width)) (Encode.room mode)
  obtain ⟨index,large⟩ := numeric_ok (p := mode.params) rfl positive enough (q.fill {})
  have good : Command.Valid ⟨xs.length,len,false⟩ := by
    simp [Command.Valid]
    omega
  obtain ⟨context,spec⟩ := linked (h := ⟨#[],q.fill {}⟩) (show xs.length < k by omega) good send
    index (by simp) e
  have parsed := Grammar.run_append _ spec rest
  refine ⟨remember q (min e.window (pos+xs.length))
    ⟨(numeric mode.params d).code,d,len,context⟩,?_⟩
  unfold glance
  rw [show (instruction e.context (ts.coding mode.params) {} (q.fill {}) 0 0 k).run
    (wire mode.params bs (explicitPacket mode (.back xs d len)) ++ rest) = _ from parsed]
  dsimp only
  rw [ite_eq_left (sees_explicit large)]
  have fit : len ≤ k-xs.length := by omega
  simp only [effect,Nat.ne_of_gt positive,near,fit,↓reduceIte]

theorem scan_step {c : Coding} {s s' : Categories} {q' q'' : Partial} {bits mid : Bits}
    {us vs : List Token} (positive : 0 < k)
    (first : glance e c s q pos k bits = .done (us,q',s',mid))
    (grow : 0 < ReadAhead.extent us)
    (later : scan e c s' q' (pos+ReadAhead.extent us) (k-ReadAhead.extent us) mid =
      .done (vs,q'',rest)) :
    scan e c s q pos k bits = .done (us++vs,q'',rest) := by
  rw [scan,ite_eq_right (by omega)]
  split
  next got => rw [first] at got; contradiction
  next got => rw [first] at got; contradiction
  next got =>
    rw [first] at got
    cases got
    rw [ite_eq_left (progress_iff.mpr (.inl (by omega))),later]
    rfl

/-- The body of a segment. The scan finds the tokens of the parse. -/
theorem scan_data (width : legal w) (room : lim.window ≤ e.window)
    (path : Meaning lim prior ps xs) (valid : ∀ x ∈ ps, Feasible w x)
    (live : ∀ x ∈ Encode.direct mode ps, Compatible bs ts x) (q : Partial) (rest : Bits) :
    ∃ q', scan e (ts.coding mode.params) {} q prior.length xs.length
      (data mode.params bs (Encode.direct mode ps) ++ rest) =
        .done (ps.flatMap Phrase.tokens,q',rest) := by
  induction path generalizing q with
  | nil h => exact ⟨q,by rw [scan]; rfl⟩
  | @literals h xs nonempty =>
    have send := live _ (List.mem_singleton.mpr rfl)
    have first := glance_tail (e := e) (q := q) (pos := h.length)
      (valid _ (List.mem_singleton.mpr rfl)) send rest
    refine ⟨q,?_⟩
    have size := extent_literals xs
    have step := scan_step (vs := []) (q'' := q) (rest := rest) nonempty first (by omega)
      (by rw [size,Nat.sub_self,scan]; rfl)
    simpa [Encode.direct,data,Phrase.tokens] using step
  | @copy h ins d len block ps ys range produced copy path ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    rw [Encode.direct,List.map_cons,List.forall_mem_cons] at live
    have reach : d ≤ min e.window (h.length+ins.length) := by
      have := copy.2.1
      rw [List.length_append] at this
      exact Nat.le_min.mpr ⟨Nat.le_trans range.1 room,this⟩
    have fits : ins.length+len ≤ (ins++(block++ys)).length := by
      simp only [List.length_append]
      omega
    obtain ⟨q₁,first⟩ := glance_back (e := e) (q := q) (pos := h.length) width head live.1 fits
      reach (data mode.params bs (Encode.direct mode ps) ++ rest)
    obtain ⟨q₂,later⟩ := ih tail live.2 q₁
    have size : ReadAhead.extent (ins.map Token.lit ++ [Token.copy d len]) = ins.length+len := by
      rw [extent_append,extent_literals]
      simp [ReadAhead.extent,Token.size]
    have positive := range.2.1
    refine ⟨q₂,?_⟩
    have step := scan_step (vs := ps.flatMap Phrase.tokens) (q'' := q₂) (rest := rest)
      (by omega) first (by omega) (by
        rw [size]
        have front : h.length+(ins.length+len) = (h++ins++block).length := by
          simp only [List.length_append]
          omega
        have back : (ins++(block++ys)).length-(ins.length+len) = ys.length := by
          simp only [List.length_append]
          omega
        rw [front,back]
        exact later)
    simpa [Encode.direct,data,Phrase.tokens] using step

/-- The meta-block of one segment with n bytes. -/
def segment (method : Method) (mode : Config) (n : Nat) (ps : List Phrase) : Bits :=
  let packets := Encode.direct mode ps
  match train method mode packets with
  | some x => openHeader n ++ (preludeBits mode x.books ++ data mode.params x.books packets)
  | none => []

/-- **A segment is read ahead.** A worker with an unknown ring, or with any ring, reads the
    meta-block at any bit position. It needs the number of bytes in front and finds the
    tokens of the parse. -/
theorem segment_ahead (width : legal w) (room : lim.window ≤ e.window) (ordinary : e.large = false)
    (method : Method) (path : Meaning lim prior ps xs) (valid : ∀ x ∈ ps, Feasible w x)
    (size : Write.fits xs) (q : Partial) (bit : Nat) (rest : Bits) :
    ∃ q', block e bit q prior.length (segment method mode xs.length ps ++ rest) =
      .done (false,ps.flatMap Phrase.tokens,q',rest) := by
  obtain ⟨_,sched⟩ := direct_ok width valid mode {}
  obtain ⟨x,hit,ready⟩ := trained method sched
  obtain ⟨ts,described,live⟩ := ready.sends.wire
  obtain ⟨q',body⟩ := scan_data (e := e) width room path valid live q rest
  have books := preamble described
  rw [← ordinary] at books
  have one := Grammar.run_append _ books (data mode.params x.books (Encode.direct mode ps) ++ rest)
  have flat : (ts.coding mode.params).Flat := coding_flat one rfl
  refine ⟨q',?_⟩
  have head := Grammar.run_append _ (open_ok size.1 size.2)
    (preludeBits mode x.books ++ (data mode.params x.books (Encode.direct mode ps) ++ rest))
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
def piece (P : Parse w) (method : Method) (mode : Config) (h s : Bytes) : Bits :=
  segment method mode s.length (phrases (P.tokens h s))

theorem piece_local (P : Parse w) (method : Method) (mode : Config) :
    Segments.Local (normal w).size (piece P method mode) :=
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
theorem parts_pieces (width : legal w) (P : Parse w) (method : Method) (mode : Config)
    (h : Bytes) (ss : List Bytes) (size : ∀ s ∈ ss, Write.fits s) (bit : Nat) (fill : Bits) :
    Parts (environment ctx src (normal w)) bit {} h.length
      (Segments.serial id (piece P method mode) h ss ++ (stop ++ fill)) (tokensOf P h ss) fill := by
  induction ss generalizing h bit with
  | nil =>
    refine .last (q' := {}) ?_
    unfold ReadAhead.block
    rw [Segments.serial,List.nil_append,Grammar.run_append _ stop_ok fill]
    rfl
  | cons s ss ih =>
    obtain ⟨fits,size⟩ := List.forall_mem_cons.mp size
    have path := converted (P.valid h s)
    obtain ⟨q',first⟩ := segment_ahead (e := environment ctx src (normal w)) (mode := mode) width
      (Nat.le_refl _) rfl method path (eligible path fits.2) fits {} bit
      (Segments.serial id (piece P method mode) (h++s) ss ++ (stop ++ fill))
    rw [show (phrases (P.tokens h s)).flatMap Phrase.tokens = P.tokens h s by
      simpa [phrases] using restored [] (P.tokens h s)] at first
    rw [Segments.serial,List.append_assoc]
    refine .more first (.inl rfl) ?_
    have next := ih (h++s) size
      (bit+((piece P method mode h s ++ (Segments.serial id (piece P method mode) (h++s) ss ++
        (stop ++ fill))).length -
        (Segments.serial id (piece P method mode) (h++s) ss ++ (stop ++ fill)).length))
    have place : (h++s).length = h.length+ReadAhead.extent (P.tokens h s) := by
      rw [List.length_append,expands_extent (P.valid h s)]
    rw [place] at next
    exact next

/-! ## The stream -/

/-- The stream of all jobs: the window, their pieces and an empty last meta-block. Each job
    gets the last window of input in front of its segments. -/
def stream (P : Parse w) (method : Method) (mode : Config) (gs : List (List Bytes)) : Bytes :=
  pack ((normal w).wire ++
    ((Segments.jobs (normal w).size id (piece P method mode) [] gs).flatten ++ stop))

/-- **The number of jobs leaves no trace.** -/
theorem stream_jobs (P : Parse w) (method : Method) (mode : Config)
    (same : gs.flatten = gs'.flatten) : stream P method mode gs = stream P method mode gs' := by
  rw [stream,stream,Segments.jobs_count (piece_local P method mode) [] same]

/-- **Every segment is read ahead.** The meta-blocks of the stream fit together when each of
    them is read from an unknown ring. Their tokens are those of the parse. -/
theorem stream_ahead (width : legal w) (P : Parse w) (method : Method) (mode : Config)
    (size : ∀ s ∈ gs.flatten, Write.fits s) :
    ∃ bs fill, (window false).run (unpack (stream P method mode gs)) = some (normal w,bs) ∧
      Parts (environment ctx src (normal w)) (8*(stream P method mode gs).length-bs.length) {} 0
        bs (tokensOf P [] gs.flatten) fill ∧
      fill.length < 8 ∧ fill = List.replicate fill.length false := by
  let bits := (normal w).wire ++
    ((Segments.jobs (normal w).size id (piece P method mode) [] gs).flatten ++ stop)
  let fill := List.replicate (padding bits.length) false
  have whole : unpack (stream P method mode gs) = (normal w).wire ++
      (Segments.serial id (piece P method mode) [] gs.flatten ++ (stop ++ fill)) := by
    rw [stream,unpack_pack,align]
    change bits ++ fill = _
    simp only [bits,Segments.jobs_serial (piece_local P method mode),List.append_assoc]
  refine ⟨_,fill,?_,parts_pieces width P method mode [] gs.flatten size _ fill,?_,?_⟩
  · rw [whole]
    exact window_read (shared := false) (w := normal w) ⟨width.1,width.2⟩ _
  · rw [List.length_replicate]
    unfold padding
    omega
  · rw [List.length_replicate]

/-- **The formal decoder returns the input.** -/
theorem stream_decode (width : legal w) (P : Parse w) (method : Method) (mode : Config)
    (size : ∀ s ∈ gs.flatten, Write.fits s) (plain : (environment ctx src (normal w)).Plain)
    {limit : Nat} (le : gs.flatten.flatten.length ≤ limit) :
    decode ctx src false limit (stream P method mode gs) = some gs.flatten.flatten := by
  obtain ⟨bs,fill,start,parts,fit⟩ :=
    stream_ahead (ctx := ctx) (src := src) width P method mode size
  have done := segments_decode (m := {}) (lead := []) plain start .none parts fit
    (tokensOf_spells P [] gs.flatten) (limit := limit) (by simpa using le)
  simpa using done

/-- **The bytes of a decoder with several workers.** Every worker writes the bytes that it
    knows, and one pass runs the copies that wait. The buffer then holds the input. -/
theorem stream_settle (P : Parse w) {rule : List Deferred.Cell → Nat → Nat → Bool}
    (careful : Deferred.Careful rule) {buf : Bytes}
    (len : buf.length = gs.flatten.flatten.length)
    (known : ∀ (i : Nat) (b : UInt8),
      (Deferred.cellsOf rule (tokensOf P [] gs.flatten))[i]? = some (some b) →
        buf[i]? = some b) :
    Deferred.settle buf (Deferred.listsOf rule 0 (tokensOf P [] gs.flatten)) =
      gs.flatten.flatten := by
  have run := (tokensOf_spells (ctx := contextTables) (src := { staticLists := [] }) P []
    gs.flatten).expands
  rw [List.flatten_append,show ([[]] : List Bytes).flatten = [] from rfl,List.append_nil] at run
  exact Deferred.settle_segments careful run (by simpa using len) (by simp) (by simpa using known)

end RCompress.Brotli.SegmentWriter
