import RCompress.Formats.Brotli.ReadAhead
import RCompress.Formats.Brotli.Stream
import RCompress.Algorithms.DeferredWindows

/-!
A whole stream read by several workers.

A worker reads a meta-block from its first bit. It needs the position of this bit, which
decides the fill bits in front of raw bytes, and the number of output bytes in front of
the meta-block. It needs neither the output nor the ring of distances. If the literal
contexts are not flat, or if a distance code refers to an unknown entry, then the worker
is blocked. A segment may have several meta-blocks. The worker then goes on with the ring
that it has recorded.

The first meta-blocks may use literal contexts. `Lead` collects them: one worker reads
them in order from the start of the stream. `Parts` collects what the other workers find
when their meta-blocks fit together. The formal decoder of the library then accepts the
stream, and its output is the output of the lead and the expansion of all tokens.
`decode_parts` is the other direction: a worker that is blocked can start again with the
exact ring in front of its meta-block, and then only literal contexts stop it.
`segments_decode` is the side of a parallel encoder: every worker can check its own
segment. `parts_settle` is the side of a parallel decoder: known bytes first, then one
pass over the waiting copies. `parts_fronts` and `parts_tree` do without this pass.

Where the meta-blocks start is an input here. The format does not say it, so a decoder
takes it from an index or from an earlier pass. A wrong start cannot do harm, because
the parts must fit together.
-/
namespace RCompress.Brotli.ReadAhead
open Wire LZ

variable {e : Environment} {q q' : Partial} {h next : History} {bs rest : Bits}
  {ts : List Token} {tss : List (List Token)} {bit pos : Nat} {last : Bool}

/-- The payload of a meta-block without the earlier output. `bit` is the position of its
    first bit in the stream. -/
def payload (e : Environment) (bit : Nat) (q : Partial) (pos : Nat) (kind : Kind) (bs : Bits) :
    Ahead (List Token × Partial × Bits) :=
  match kind with
  | .done => .done ([],q,bs)
  | .metadata n =>
    match (alignedLiteral bit n).run bs with
    | none => .invalid
    | some (_,rest) => .done ([],q,rest)
  | .raw n =>
    match (alignedLiteral bit n).run bs with
    | none => .invalid
    | some (raw,rest) => .done (raw.map .lit,q,rest)
  | .coded n =>
    match (coding e.large).run bs with
    | none => .invalid
    | some ((s,c),rest) => if c.Flat then scan e c s q pos n rest else .blocked

theorem Follows.none (agree : q.Agrees h.recent) : Follows e h [] q h :=
  ⟨agree,[],by simp,.nil _⟩

theorem payload_run (plain : e.Plain) (agree : q.Agrees h.recent)
    (reach : min e.window pos = min e.window h.bytes.size) (kind : Kind) :
    match payload e bit q pos kind bs with
    | .invalid => readPayload e bit h kind bs = none
    | .blocked => True
    | .done (ts,q',rest) =>
      ∃ next, readPayload e bit h kind bs = some (next,rest) ∧ Follows e h ts q' next := by
  cases kind with
  | done => exact ⟨h,rfl,.none agree⟩
  | metadata n =>
    unfold payload readPayload readPayloadWith
    dsimp only
    cases (alignedLiteral bit n).run bs with
    | none => rfl
    | some a => exact ⟨h,rfl,.none agree⟩
  | raw n =>
    unfold payload readPayload readPayloadWith
    dsimp only
    cases (alignedLiteral bit n).run bs with
    | none => rfl
    | some a => exact ⟨_,rfl,.literals agree a.1⟩
  | coded n =>
    unfold payload readPayload readPayloadWith compressedWith
    dsimp only
    cases (coding e.large).run bs with
    | none => rfl
    | some a =>
      obtain ⟨⟨s,c⟩,bs⟩ := a
      dsimp only
      by_cases flat : c.Flat
      · rw [ite_eq_left flat]
        exact scan_run plain flat agree reach
      · rw [ite_eq_right flat]
        trivial

/-- One meta-block without the earlier output: whether it is the last one, its tokens,
    what is known of the ring behind it, and the rest of the bits. -/
def block (e : Environment) (bit : Nat) (q : Partial) (pos : Nat) (bs : Bits) :
    Ahead (Bool × List Token × Partial × Bits) :=
  match header.run bs with
  | none => .invalid
  | some (head,rest) =>
    (payload e (bit+(bs.length-rest.length)) q pos head.kind rest).map fun x => (head.last,x)

/-- **One meta-block.** What a worker reads is a meta-block of the formal format behind
    every history that agrees with the ring and has the same reach. -/
theorem block_meta (plain : e.Plain) (agree : q.Agrees h.recent)
    (reach : min e.window pos = min e.window h.bytes.size)
    (got : block e bit q pos bs = .done (last,ts,q',rest)) :
    ∃ next front, MetaBlock e bit h last next front ∧ bs = front++rest ∧
      Follows e h ts q' next := by
  unfold block at got
  cases head : header.run bs with
  | none => rw [head] at got; contradiction
  | some a =>
    obtain ⟨hd,tail⟩ := a
    rw [head] at got
    dsimp only at got
    have both := payload_run (bs := tail) (bit := bit+(bs.length-tail.length)) plain agree reach
      hd.kind
    cases read : payload e (bit+(bs.length-tail.length)) q pos hd.kind tail with
    | invalid | blocked => rw [read] at got; contradiction
    | done x =>
      rw [read] at got both
      cases got
      obtain ⟨next,done,follow⟩ := both
      obtain ⟨a,spec,rfl⟩ := (Grammar.run_iff ..).mp head
      obtain ⟨b,body,rfl⟩ := payload_iff.mp done
      rw [List.length_append,Nat.add_sub_cancel] at body
      exact ⟨next,a++b,.block spec body,(List.append_assoc ..).symm,follow⟩

/-- If a worker finds the bits invalid, then no meta-block of the formal format starts
    there behind any such history. -/
theorem block_invalid (plain : e.Plain) (agree : q.Agrees h.recent)
    (reach : min e.window pos = min e.window h.bytes.size)
    (got : block e bit q pos bs = .invalid) (front : Bits) (eq : bs = front++rest) :
    ¬MetaBlock e bit h last next front := by
  rintro ⟨spec,body⟩
  rename_i hd a b
  subst eq
  have head := Grammar.run_append _ spec (b++rest)
  have done := (payload_iff (bits := b++rest) (rest := rest)).mpr ⟨b,body,rfl⟩
  unfold block at got
  rw [List.append_assoc,head] at got
  dsimp only at got
  rw [List.length_append,Nat.add_sub_cancel] at got
  have both := payload_run (bs := b++rest) (bit := bit+a.length) plain agree reach hd.kind
  cases read : payload e (bit+a.length) q pos hd.kind (b++rest) with
  | invalid => rw [read,done] at both; contradiction
  | blocked | done => rw [read] at got; contradiction

/-- **The position counts only through the reach.** A worker behind at least one window of
    output finds the same with the size of the window as its position. -/
theorem block_reach {pos' : Nat} (same : min e.window pos = min e.window pos') :
    block e bit q pos bs = block e bit q pos' bs := by
  have body (kind : Kind) (bit : Nat) (bs : Bits) :
      payload e bit q pos kind bs = payload e bit q pos' kind bs := by
    unfold payload
    cases kind <;> simp only [scan_reach same]
  unfold block
  simp only [body]

/-! ## The ring behind a meta-block -/

/-- A worker finds the same payload when it gets the ring in front of its segment. -/
theorem payload_over (front : q.Front) {kind : Kind}
    (got : payload e bit q pos kind bs = .done (ts,q',rest)) (r : Recent) :
    payload e bit (.known (q.over r)) pos kind bs = .done (ts,.known (q'.over r),rest) ∧
      q'.Front := by
  unfold payload at got ⊢
  cases kind with
  | done => cases got; exact ⟨rfl,front⟩
  | metadata n | raw n =>
    dsimp only at got ⊢
    cases read : (alignedLiteral bit n).run bs with
    | none => rw [read] at got; contradiction
    | some a => rw [read] at got; cases got; exact ⟨rfl,front⟩
  | coded n =>
    dsimp only at got ⊢
    cases read : (coding e.large).run bs with
    | none => rw [read] at got; contradiction
    | some a =>
      rw [read] at got
      dsimp only at got ⊢
      split at got
      next flat => rw [ite_eq_left flat]; exact scan_over flat front got r
      next => contradiction

/-- **The exact ring behind a meta-block.** The distances that it has recorded are the
    newest ones, and those of the ring in front follow. -/
theorem block_over (front : q.Front) (got : block e bit q pos bs = .done (last,ts,q',rest))
    (r : Recent) :
    block e bit (.known (q.over r)) pos bs = .done (last,ts,.known (q'.over r),rest) ∧
      q'.Front := by
  unfold block at got ⊢
  cases head : header.run bs with
  | none => rw [head] at got; contradiction
  | some a =>
    obtain ⟨hd,tail⟩ := a
    rw [head] at got
    dsimp only at got ⊢
    cases read : payload e (bit+(bs.length-tail.length)) q pos hd.kind tail with
    | invalid | blocked => rw [read] at got; contradiction
    | done x =>
      obtain ⟨us,q₁,r₁⟩ := x
      rw [read] at got
      cases got
      obtain ⟨same,front'⟩ := payload_over front read r
      rw [same]
      exact ⟨rfl,front'⟩

/-- **Only contexts block a worker that has the ring.** -/
theorem block_blocked {r : Recent} (got : block e bit (.known r) pos bs = .blocked) :
    ∃ hd tail n s c mid, header.run bs = some (hd,tail) ∧ hd.kind = .coded n ∧
      (coding e.large).run tail = some ((s,c),mid) ∧ ¬c.Flat := by
  unfold block at got
  cases head : header.run bs with
  | none => rw [head] at got; contradiction
  | some a =>
    obtain ⟨⟨last,kind⟩,tail⟩ := a
    rw [head] at got
    unfold payload at got
    dsimp only at got
    cases kind with
    | done => contradiction
    | metadata n | raw n =>
      dsimp only at got
      cases read : (alignedLiteral (bit+(bs.length-tail.length)) n).run tail with
      | none | some => rw [read] at got; contradiction
    | coded n =>
      dsimp only at got
      cases read : (coding e.large).run tail with
      | none => rw [read] at got; contradiction
      | some b =>
        obtain ⟨⟨s,c⟩,mid⟩ := b
        rw [read] at got
        dsimp only at got
        split at got
        next =>
          cases more : scan e c s (.known r) pos n mid with
          | blocked => exact absurd more scan_known
          | invalid | done => rw [more] at got; contradiction
        next bent => exact ⟨_,tail,n,s,c,mid,rfl,rfl,read,bent⟩

/-- **A worker that has the ring reads every other meta-block.** It finds the tokens and the
    ring behind the meta-block. -/
theorem block_known (plain : e.Plain) {front : Bits} (spec : MetaBlock e bit h last next front)
    (rest : Bits)
    (free : block e bit (.known h.recent) h.bytes.size (front++rest) ≠ .blocked) :
    ∃ ts, block e bit (.known h.recent) h.bytes.size (front++rest) =
        .done (last,ts,.known next.recent,rest) ∧
      next.bytes.size = h.bytes.size + extent ts := by
  cases read : block e bit (.known h.recent) h.bytes.size (front++rest) with
  | blocked => exact absurd read free
  | invalid =>
    exact absurd spec (block_invalid plain (Partial.agrees_self _) rfl read front rfl)
  | done x =>
    obtain ⟨l,ts,q',rest'⟩ := x
    obtain ⟨next',front',spec',eq,follow⟩ := block_meta plain (Partial.agrees_self _) rfl read
    have one := (meta_iff (k := next.bytes.size+next'.bytes.size)).mpr
      ⟨by omega,front,spec,(rfl : front++rest = _)⟩
    have two := (meta_iff (k := next.bytes.size+next'.bytes.size)).mpr
      ⟨by omega,front',spec',eq⟩
    rw [one] at two
    cases two
    have known := (block_over (Partial.front_known _) read h.recent).1
    rw [Partial.over_known,read] at known
    have same : q' = .known (q'.over h.recent) := by simpa using known
    have ring := follow.ring
    rw [same,Partial.agrees_known] at ring
    rw [same,ring]
    exact ⟨ts,rfl,follow.size⟩

/-! ## All meta-blocks -/

/-- What the workers find in consecutive meta-blocks. Each meta-block is read at the bit
    and at the output position where the one in front of it ends. A worker starts with the
    entries `q` of the ring. For a new worker this is nothing. A worker that goes on to
    the next meta-block of its segment has what it has recorded, and a worker that waits
    for the segment in front has the whole ring. The condition `knows` says which of these
    cases are meant. The ring `r` fills the other entries. No worker sees it, it only
    passes from meta-block to meta-block. The last meta-block of the stream is the last
    one of the list. -/
inductive Parts (e : Environment) (knows : Partial → Prop) :
    Nat → Recent → Nat → Bits → List (List Token) → Bits → Prop where
  | last {bit pos : Nat} {bs rest : Bits} {ts : List Token} {q q' : Partial} {r : Recent} :
      knows q → q.Front → block e bit q pos bs = .done (true,ts,q',rest) →
      Parts e knows bit (q.over r) pos bs [ts] rest
  | more {bit pos : Nat} {bs mid rest : Bits} {ts : List Token} {tss : List (List Token)}
      {q q' : Partial} {r : Recent} :
      knows q → q.Front → block e bit q pos bs = .done (false,ts,q',mid) →
      Parts e knows (bit+(bs.length-mid.length)) (q'.over r) (pos+extent ts) mid tss rest →
      Parts e knows bit (q.over r) pos bs (ts::tss) rest

variable {knows : Partial → Prop}

theorem parts_sequence (plain : e.Plain) {r : Recent}
    (parts : Parts e knows bit r pos bs tss rest)
    (ring : h.recent = r) (at_ : pos = h.bytes.size) :
    ∃ next front, Sequence e bit h next front ∧ bs = front++rest ∧
      ∃ out, next.bytes.toList = h.bytes.toList ++ out ∧
        Expands e.limits h.bytes.toList tss.flatten out := by
  induction parts generalizing h with
  | @last bit pos bs rest ts q q' r _ front got =>
    obtain ⟨next,front,spec,eq,follow⟩ := block_meta plain
      ((Partial.agrees_known ..).mpr ring.symm) (by rw [at_]) (block_over front got r).1
    obtain ⟨out,text,run⟩ := follow.text
    exact ⟨next,front,.last spec,eq,out,text,by simpa using run⟩
  | @more bit pos bs mid rest ts tss q q' r _ front got _ ih =>
    obtain ⟨m,a,spec,eq,follow⟩ := block_meta plain
      ((Partial.agrees_known ..).mpr ring.symm) (by rw [at_]) (block_over front got r).1
    obtain ⟨next,b,later,eq',out,text,run⟩ := ih (h := m)
      ((Partial.agrees_known ..).mp follow.ring).symm (by rw [follow.size,at_])
    obtain ⟨first,head,step⟩ := follow.text
    have used : bs.length-mid.length = a.length := by
      rw [eq,List.length_append,Nat.add_sub_cancel]
    rw [used] at later
    refine ⟨next,a++b,.more spec later,by rw [eq,eq',List.append_assoc],first++out,?_,?_⟩
    · rw [text,head,List.append_assoc]
    · rw [head] at run
      rw [List.flatten_cons]
      exact expands_join step run

/-- **Every other stream has such parts.** Workers that wait for the ring read all
    meta-blocks of the formal format, or one of the meta-blocks has literal contexts that
    are not flat. -/
theorem sequence_parts (plain : e.Plain) {front : Bits} (spec : Sequence e bit h next front)
    (rest : Bits) :
    (∃ tss, Parts e (fun q => ∃ r, q = .known r) bit h.recent h.bytes.size (front++rest)
      tss rest) ∨
    ∃ (bit' : Nat) (h' : History) (tail : Bits), Sequence e bit' h' next tail ∧
      tail <:+ front ∧ bit'+tail.length = bit+front.length ∧
      block e bit' (.known h'.recent) h'.bytes.size (tail++rest) = .blocked := by
  induction spec with
  | @last bit h next a spec =>
    by_cases free : block e bit (.known h.recent) h.bytes.size (a++rest) = .blocked
    · exact .inr ⟨bit,h,a,.last spec,List.suffix_rfl,rfl,free⟩
    · obtain ⟨ts,done,_⟩ := block_known plain spec rest free
      exact .inl ⟨[ts],.last (r := h.recent) ⟨_,rfl⟩ (Partial.front_known _) done⟩
  | @more bit h mid next a b spec later ih =>
    by_cases free : block e bit (.known h.recent) h.bytes.size (a++b++rest) = .blocked
    · exact .inr ⟨bit,h,a++b,.more spec later,List.suffix_rfl,rfl,free⟩
    · rw [List.append_assoc] at free
      obtain ⟨ts,done,size⟩ := block_known plain spec (b++rest) free
      rcases ih with ⟨tss,parts⟩ | ⟨bit',h',tail,seq,end_,place,stuck⟩
      · refine .inl ⟨ts::tss,?_⟩
        rw [List.append_assoc]
        refine .more (r := h.recent) ⟨_,rfl⟩ (Partial.front_known _) done ?_
        rw [List.length_append,Nat.add_sub_cancel,← size]
        exact parts
      · exact .inr ⟨bit',h',tail,seq,end_.trans (List.suffix_append ..),
          by rw [place,List.length_append,Nat.add_assoc],stuck⟩

/-- Meta-blocks at the start of a stream that one worker reads in order, with the whole
    output in front of them. They may use literal contexts and any distance code. -/
inductive Lead (e : Environment) : Nat → History → History → Bits → Prop where
  | none {bit : Nat} {h : History} : Lead e bit h h []
  | more {bit : Nat} {h mid next : History} {a b : Bits} : MetaBlock e bit h false mid a →
      Lead e (bit+a.length) mid next b → Lead e bit h next (a++b)

theorem Lead.sequence {mid : History} {a b : Bits} (lead : Lead e bit h mid a)
    (later : Sequence e (bit+a.length) mid next b) : Sequence e bit h next (a++b) := by
  induction lead with
  | none => simpa using later
  | more spec _ ih =>
    rw [List.length_append,← Nat.add_assoc] at later
    rw [List.append_assoc]
    exact .more spec (ih later)

/-- **A stream read by several workers.** The first bits give the window. One worker reads
    the lead, which may be empty. Every other meta-block is read without the output in
    front of it and without the ring. If the meta-blocks fit together and only fill bits
    follow, then the formal decoder accepts the stream, and its output is that of the lead
    and behind it the expansion of all tokens. -/
theorem parts_stream {ctx : ContextTables} {d : Sources} {shared : Bool} {xs : Bytes} {w : Window}
    {m : History} {lead : Bits} (plain : (environment ctx d w).Plain)
    (start : (window shared).run (unpack xs) = some (w,lead++bs))
    (first : Lead (environment ctx d w) (8*xs.length-(lead++bs).length) {} m lead)
    (parts : Parts (environment ctx d w) knows (8*xs.length-bs.length) m.recent m.bytes.size
      bs tss rest)
    (fill : rest.length < 8 ∧ rest = List.replicate rest.length false) :
    ∃ out, Expands (environment ctx d w).limits m.bytes.toList tss.flatten out ∧
      ∀ limit, m.bytes.size+out.length ≤ limit →
        decode ctx d shared limit xs = some (m.bytes.toList++out) := by
  obtain ⟨a,wide,whole⟩ := (Grammar.run_iff ..).mp start
  have size := congrArg List.length whole
  rw [unpack_length,List.length_append] at size
  rw [show 8*xs.length-(lead++bs).length = a.length by omega] at first
  rw [List.length_append] at size
  rw [show 8*xs.length-bs.length = a.length+lead.length by omega] at parts
  obtain ⟨next,front,spec,rfl,out,text,run⟩ :=
    parts_sequence plain parts rfl rfl
  refine ⟨out,run,fun limit le => decode_iff.mpr ⟨by simpa using le,w,a,lead++front,next,wide,
    first.sequence spec,text.symm,?_⟩⟩
  have pad : padding (a++(lead++front)).length = rest.length := by
    rw [List.length_append] at size
    rw [padding,List.length_append,List.length_append]
    omega
  rw [align,pad,← fill.2,List.append_assoc,List.append_assoc,whole]

/-- **What can stop a parallel decoder.** Let the formal decoder accept a stream of the
    ordinary format. Then workers that wait for the ring read all of its meta-blocks and
    these fit together, or such a worker is blocked at one of its meta-blocks. By
    `block_blocked` this meta-block has literal contexts that are not flat. -/
theorem decode_parts {ctx : ContextTables} {d : Sources} {shared : Bool} {xs out : Bytes}
    {limit : Nat} (plain : ∀ w, (environment ctx d w).Plain)
    (ok : decode ctx d shared limit xs = some out) :
    ∃ w bs fill, (window shared).run (unpack xs) = some (w,bs) ∧
      (fill.length < 8 ∧ fill = List.replicate fill.length false) ∧
      ((∃ tss, Parts (environment ctx d w) (fun q => ∃ r, q = .known r)
        (8*xs.length-bs.length) {} 0 bs tss fill) ∨
      ∃ (h next : History) (tail : Bits), tail++fill <:+ bs ∧ next.bytes.toList = out ∧
        Sequence (environment ctx d w) (8*xs.length-(tail++fill).length) h next tail ∧
        block (environment ctx d w) (8*xs.length-(tail++fill).length) (.known h.recent)
          h.bytes.size (tail++fill) = .blocked) := by
  obtain ⟨_,w,a,b,next,wide,spec,text,eq⟩ := decode_iff.mp ok
  let fill := List.replicate (padding (a++b).length) false
  have whole : unpack xs = a++(b++fill) := by rw [eq,align,List.append_assoc]
  have size := congrArg List.length whole
  rw [unpack_length,List.length_append] at size
  refine ⟨w,b++fill,fill,by rw [whole];exact Grammar.run_append _ wide _,⟨?_,?_⟩,?_⟩
  · rw [List.length_replicate]
    exact Nat.mod_lt _ (by decide)
  · rw [List.length_replicate]
  · rw [show 8*xs.length-(b++fill).length = a.length by omega]
    rcases sequence_parts (plain w) spec fill with parts | ⟨bit,h,tail,seq,end_,place,stuck⟩
    · exact .inl parts
    · obtain ⟨head,rfl⟩ := end_
      have here : 8*xs.length-(tail++fill).length = bit := by
        simp only [List.length_append] at size place ⊢
        omega
      rw [← here] at seq stuck
      exact .inr ⟨h,next,tail,⟨head,(List.append_assoc ..).symm⟩,text.symm,seq,stuck⟩

/-! ## The segments of a parallel encoder -/

/-- The tokens of every segment stand for the text of the segment, behind the text in
    front of it. -/
def Spells (p : Limits) : Bytes → List (List Token) → List Bytes → Prop
  | _, [], [] => True
  | h, ts::tss, a::as => Expands p h ts a ∧ Spells p (h++a) tss as
  | _, _, _ => False

theorem Spells.expands {p : Limits} {h : Bytes} {as : List Bytes} (ok : Spells p h tss as) :
    Expands p h tss.flatten as.flatten := by
  induction tss generalizing h as with
  | nil =>
    cases as with
    | nil => exact .nil _
    | cons => exact ok.elim
  | cons ts tss ih =>
    cases as with
    | nil => exact ok.elim
    | cons a as =>
      rw [List.flatten_cons,List.flatten_cons]
      exact expands_join ok.1 (ih ok.2)

/-- **Each segment can be checked on its own.** Let every meta-block behind the lead be
    readable without the output in front of it, and let its tokens stand for a segment of
    the input behind the input in front of it. Then the formal decoder returns the input. -/
theorem segments_decode {ctx : ContextTables} {d : Sources} {shared : Bool} {xs : Bytes}
    {w : Window} {m : History} {lead : Bits} {as : List Bytes} {limit : Nat}
    (plain : (environment ctx d w).Plain)
    (start : (window shared).run (unpack xs) = some (w,lead++bs))
    (first : Lead (environment ctx d w) (8*xs.length-(lead++bs).length) {} m lead)
    (parts : Parts (environment ctx d w) knows (8*xs.length-bs.length) m.recent m.bytes.size
      bs tss rest)
    (fill : rest.length < 8 ∧ rest = List.replicate rest.length false)
    (spells : Spells (environment ctx d w).limits m.bytes.toList tss as)
    (le : m.bytes.size+as.flatten.length ≤ limit) :
    decode ctx d shared limit xs = some (m.bytes.toList++as.flatten) := by
  obtain ⟨out,run,done⟩ := parts_stream plain start first parts fill
  cases run.unique spells.expands
  exact done limit le

/-! ## The bytes -/

/-- **The bytes of a stream read by several workers.** All workers write the bytes that
    they know into one buffer of the output length, and the lead writes its output. One
    pass over the copies that wait completes the buffer. It then holds what the formal
    decoder returns. -/
theorem parts_settle {ctx : ContextTables} {d : Sources} {shared : Bool} {xs : Bytes} {w : Window}
    {m : History} {lead : Bits} {rule : List Deferred.Cell → Nat → Nat → Bool} {buf : Bytes}
    {limit : Nat} (plain : (environment ctx d w).Plain) (careful : Deferred.Careful rule)
    (start : (window shared).run (unpack xs) = some (w,lead++bs))
    (first : Lead (environment ctx d w) (8*xs.length-(lead++bs).length) {} m lead)
    (parts : Parts (environment ctx d w) knows (8*xs.length-bs.length) m.recent m.bytes.size
      bs tss rest)
    (fill : rest.length < 8 ∧ rest = List.replicate rest.length false)
    (size : buf.length = m.bytes.size+extent tss.flatten) (le : buf.length ≤ limit)
    (front : ∀ i, i < m.bytes.size → buf[i]? = m.bytes.toList[i]?)
    (known : ∀ (i : Nat) (b : UInt8), (Deferred.cellsOf rule tss)[i]? = some (some b) →
      buf[m.bytes.size+i]? = some b) :
    decode ctx d shared limit xs =
      some (Deferred.settle buf (Deferred.listsOf rule m.bytes.size tss)) := by
  obtain ⟨out,run,done⟩ := parts_stream plain start first parts fill
  have length := expands_extent run
  have eq := Deferred.settle_segments careful run (buf := buf) (by simpa [length] using size)
    (by simpa using front) (by simpa using known)
  rw [Array.length_toList] at eq
  rw [eq]
  exact done limit (by omega)

/-- **The bytes without a serial pass.** The windows pass from segment to segment, and each
    step runs only the waiting copies that the next window depends on. Then every segment
    finishes on its own, and the segments in a row are what the formal decoder returns
    behind the lead. -/
theorem parts_fronts {ctx : ContextTables} {d : Sources} {shared : Bool} {xs : Bytes} {w : Window}
    {m : History} {lead : Bits} {rule : List Deferred.Cell → Nat → Nat → Bool} {n limit : Nat}
    (plain : (environment ctx d w).Plain) (careful : Deferred.Careful rule)
    (start : (window shared).run (unpack xs) = some (w,lead++bs))
    (first : Lead (environment ctx d w) (8*xs.length-(lead++bs).length) {} m lead)
    (parts : Parts (environment ctx d w) knows (8*xs.length-bs.length) m.recent m.bytes.size
      bs tss rest)
    (fill : rest.length < 8 ∧ rest = List.replicate rest.length false) (wide : w.size ≤ n)
    (le : m.bytes.size+extent tss.flatten ≤ limit) :
    decode ctx d shared limit xs = some (m.bytes.toList ++ (List.zipWith (Deferred.finish rule)
      (Deferred.fronts rule n (retain n m.bytes.toList) tss) tss).flatten) := by
  obtain ⟨out,run,done⟩ := parts_stream plain start first parts fill
  rw [← Deferred.finish_fronts careful wide run]
  exact done limit (by rw [expands_extent run]; exact le)

/-- The same with windows from the maps of the segments and a balanced tree. -/
theorem parts_tree {ctx : ContextTables} {d : Sources} {shared : Bool} {xs : Bytes} {w : Window}
    {m : History} {lead : Bits} {rule : List Deferred.Cell → Nat → Nat → Bool} {n limit : Nat}
    (plain : (environment ctx d w).Plain) (careful : Deferred.Careful rule)
    (start : (window shared).run (unpack xs) = some (w,lead++bs))
    (first : Lead (environment ctx d w) (8*xs.length-(lead++bs).length) {} m lead)
    (parts : Parts (environment ctx d w) knows (8*xs.length-bs.length) m.recent m.bytes.size
      bs tss rest)
    (fill : rest.length < 8 ∧ rest = List.replicate rest.length false) (wide : w.size ≤ n)
    (le : m.bytes.size+extent tss.flatten ≤ limit) :
    ∃ ss : List (List (Provenance.Sym n)),
      tss.map (Provenance.trace (environment ctx d w).limits n) = ss.map some ∧
      decode ctx d shared limit xs = some (m.bytes.toList ++
        (List.zipWith (fun x ts => Deferred.finish rule x.toList ts)
          (Provenance.treeScan (Provenance.frame n m.bytes.toList) (ss.map Provenance.tailOf))
          tss).flatten) := by
  obtain ⟨out,run,done⟩ := parts_stream plain start first parts fill
  obtain ⟨ss,maps,eq⟩ := Deferred.finish_tree careful wide run
  refine ⟨ss,maps,?_⟩
  rw [← eq]
  exact done limit (by rw [expands_extent run]; exact le)

end RCompress.Brotli.ReadAhead
