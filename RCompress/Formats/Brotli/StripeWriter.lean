import RCompress.Formats.Brotli.StripeStream
import RCompress.Formats.Brotli.SegmentWriter
import RCompress.Formats.Brotli.Metadata

/-!
An encoder whose stripes are read at the same time.

The encoder of `SegmentWriter` is used once for every stripe, as if the input started there.
So its parse sees no bytes in front of the stripe, and its distance codes are right behind
every ring. A marker follows each stripe. It is a meta-block of metadata, and its bytes may
be anything.

`block_ahead` connects the two ways to read a meta-block early. What a worker reads without
any output, the guarded reader reads as well, if the copies stay within the stripe.
`stripes_parallel` proves that all workers are accepted for a stream of this encoder and that
their joined output is the input. This encoder uses one literal tree. For stripes with literal
contexts `fast_complete` is the general statement.
-/
namespace RCompress.Brotli.Stripe
open Wire LZ ReadAhead

variable {e : Environment} {c : Coding} {s s' : Categories} {q q' : Partial} {m : Claim}
  {w w' : Own} {k bit pos : Nat} {bs rest : Bits} {a out : Bytes} {ts : List Token} {last : Bool}

/-! ## What is read ahead is read by the guarded reader -/

theorem expands_split {p : Limits} {us : List Token} (run : Expands p a (ts++us) out) :
    ∃ x y, Expands p a ts x ∧ Expands p (a++x) us y ∧ out = x++y := by
  rw [← Provenance.replay_iff] at run
  obtain ⟨x,y,one,two,eq⟩ := Provenance.replay_append.mp run
  exact ⟨x,y,Provenance.replay_iff.mp one,Provenance.replay_iff.mp two,eq⟩

theorem step_ahead (flat : c.Flat) (got : glance e c s q pos k bs = .done (ts,q',s',rest))
    (run : Expands e.limits a ts out) (place : pos = m.pos+a.length) :
    step e c m s ⟨a,q⟩ k bs = some (⟨a++out,q'⟩,s',rest) := by
  have blind := instruction_blind (t := e.context) (s := s) flat (Partial.fill_agrees q {})
    (m.after a).newest (m.after a).older k bs
  unfold glance at got
  unfold step
  dsimp only
  cases read : (instruction e.context c s (q.fill {}) 0 0 k).run bs with
  | none => rw [read] at got; contradiction
  | some x =>
    obtain ⟨op,rest'⟩ := x
    rw [read] at got blind
    dsimp only at got blind
    cases ref : op.reference with
    | none =>
      rw [ref] at got
      cases got
      obtain ⟨op',parsed,same⟩ := blind (by simp [ref])
      have only : op'.reference = none := by
        have := congrArg Instruction.reference same
        simpa [Instruction.plain,ref] using this
      have lits : op'.literals = op.literals := (congrArg Instruction.literals same :)
      have cats : op'.categories = op.categories := (congrArg Instruction.categories same :)
      cases run.unique (LZ.literals ..)
      rw [parsed]
      dsimp only
      rw [only,lits,cats]
    | some v =>
      rw [ref] at got
      dsimp only at got
      split at got
      next sees =>
        obtain ⟨op',parsed,same⟩ := blind (by intro w eq; rw [ref] at eq; cases eq; exact sees)
        obtain ⟨v',ref',equal⟩ : ∃ v', op'.reference = some v' ∧ v'.plain = v.plain := by
          have := congrArg Instruction.reference same
          simp only [Instruction.plain,ref,Option.map_some] at this
          exact Option.map_eq_some_iff.mp this
        have act (m n : Nat) : effect e m v' n = effect e m v n := by
          change effect e m v'.plain n = effect e m v.plain n
          rw [equal]
        have move (p : Partial) (m : Nat) : remember p m v' = remember p m v := by
          change remember p m v'.plain = remember p m v.plain
          rw [equal]
        have tag : v'.tag = v.tag := (congrArg Reference.tag equal :)
        have lits : op'.literals = op.literals := (congrArg Instruction.literals same :)
        have cats : op'.categories = op.categories := (congrArg Instruction.categories same :)
        split at got
        next => contradiction
        next us fit =>
          cases got
          obtain ⟨x,y,one,two,rfl⟩ := expands_split run
          cases one.unique (LZ.literals ..)
          have reach : m.pos+(a++op.literals).length = pos+op.literals.length := by
            rw [List.length_append,place,Nat.add_assoc]
          rw [parsed]
          dsimp only
          rw [ref',lits,cats]
          dsimp only
          rw [tag,ite_eq_left sees,fetch,reach,act,move,fit,Option.bind_some,
            LZ.decode_iff.mpr two,Option.map_some,List.append_assoc]
      next => contradiction

theorem body_ahead (flat : c.Flat) (got : scan e c s q pos k bs = .done (ts,q',rest))
    (run : Expands e.limits a ts out) (place : pos = m.pos+a.length) :
    body e c m s ⟨a,q⟩ k bs = some (⟨a++out,q'⟩,rest) := by
  fun_induction scan e c s q pos k bs generalizing a ts q' rest out with
  | case1 s q pos bs covered =>
    cases got
    cases run
    rw [body]
    simp [covered]
  | case2 | case3 | case4 | case6 => contradiction
  | case5 s q pos k bs positive us q₁ s' mid first moves ih =>
    cases more : scan e c s' q₁ (pos+extent us) (k-extent us) mid with
    | invalid | blocked => rw [more] at got; contradiction
    | done x =>
      obtain ⟨vs,q₂,bs'⟩ := x
      rw [more] at got
      cases got
      obtain ⟨x,y,one,two,rfl⟩ := expands_split run
      have size := expands_extent one
      have grown : (a++x).length = a.length+extent us := by rw [List.length_append,size]
      have later := ih more two (by rw [place,grown,Nat.add_assoc])
      rw [← List.append_assoc]
      refine body_cons (Nat.pos_of_ne_zero positive) (step_ahead flat first one place) ?_ ?_
      · dsimp only
        rw [grown,progress_shift a.length pos]
        exact moves
      · dsimp only
        rw [grown,Nat.add_sub_cancel_left]
        exact later

/-- **What is read ahead is read by the guarded reader.** Let a worker without any output find
    tokens in a meta-block, and let these tokens have a meaning behind the own bytes of the
    stripe. Then the guarded reader reads the meta-block and appends this meaning. -/
theorem block_ahead (got : ReadAhead.block e bit q pos bs = .done (last,ts,q',rest))
    (run : Expands e.limits a ts out) (place : pos = m.pos+a.length) :
    block e m bit ⟨a,q⟩ bs = some (last,⟨a++out,q'⟩,rest) := by
  unfold ReadAhead.block at got
  unfold block
  cases head : header.run bs with
  | none => rw [head] at got; contradiction
  | some x =>
    obtain ⟨⟨last,kind⟩,tail⟩ := x
    rw [head] at got
    dsimp only at got
    rw [Option.bind_some]
    dsimp only
    unfold ReadAhead.payload at got
    unfold payload
    cases kind with
    | done =>
      cases got
      cases run
      simp
    | metadata n =>
      dsimp only at got ⊢
      cases read : (alignedLiteral (bit+(bs.length-tail.length)) n).run tail with
      | none => rw [read] at got; contradiction
      | some x =>
        rw [read] at got
        cases got
        cases run
        simp
    | raw n =>
      dsimp only at got ⊢
      cases read : (alignedLiteral (bit+(bs.length-tail.length)) n).run tail with
      | none => rw [read] at got; contradiction
      | some x =>
        rw [read] at got
        cases got
        cases run.unique (LZ.literals ..)
        rfl
    | coded n =>
      dsimp only at got ⊢
      cases read : (coding e.large).run tail with
      | none => rw [read] at got; contradiction
      | some x =>
        obtain ⟨⟨s,c⟩,mid⟩ := x
        rw [read] at got
        dsimp only at got
        rw [Option.bind_some]
        dsimp only
        split at got
        next flat =>
          cases found : scan e c s q pos n mid with
          | invalid | blocked => rw [found] at got; contradiction
          | done y =>
            obtain ⟨us,q₁,r⟩ := y
            rw [found] at got
            cases got
            rw [body_ahead flat found run place]
            rfl
        next => contradiction

/-! ## An encoder for stripes -/

open Encode
open SegmentWriter (Choices piece)

theorem read_end : read e m bit w [] = some (false,w,[]) := by
  rw [read]
  rfl

/-- A meta-block that is not the last one, and the rest of the stripe. -/
theorem read_more {front : Bits} (first : block e m bit w (front++rest) = some (false,w',rest)) :
    read e m bit w (front++rest) = read e m (bit+front.length) w' rest := by
  have some_ : front++rest ≠ [] := by
    intro none_
    have := block_consumed first
    rw [none_] at this
    exact absurd this (Nat.not_lt_zero _)
  conv => lhs; rw [read,ite_eq_right some_]
  split
  next none_ => rw [first] at none_; contradiction
  next again => rw [first] at again; cases again
  next again =>
    rw [first] at again
    cases again
    rw [List.length_append,Nat.add_sub_cancel]

variable {n limit : Nat} {mode : Config} {ctx : ContextTables} {src : Sources}
  {C : Choices n mode} {h : Bytes} {ss : List Bytes} {gs : List (List Bytes)}

/-- A segment that is written behind the own bytes `a` of a stripe is read there, whatever the
    number of bytes in front of the stripe is. -/
theorem piece_read (C : Choices n mode) {s : Bytes} (fits : Write.fits s) (m : Claim) (a : Bytes)
    (q : Partial) (bit : Nat) (rest : Bits) :
    ∃ q', block (environment ctx src (normal n)) m bit ⟨a,q⟩ (piece C a s bit ++ rest) =
      some (false,⟨a++s,q'⟩,rest) := by
  obtain ⟨q',ahead⟩ : ∃ q', ReadAhead.block (environment ctx src (normal n)) bit q
      (m.pos+a.length) (piece C a s bit ++ rest) =
        .done (false,SegmentWriter.tokens C a s,q',rest) := by
    unfold piece SegmentWriter.tokens
    split
    · exact ⟨q,SegmentWriter.raw_ahead fits q bit _ rest⟩
    · have path := converted ((C.parse.valid a s).older (List.replicate m.pos 0))
      have ahead := SegmentWriter.segment_ahead (e := environment ctx src (normal n))
        (S := C.spelling) (Nat.le_refl _) rfl C.method path (eligible path fits.2) fits q bit rest
      rwa [List.length_append,List.length_replicate,
        show (phrases (C.parse.tokens a s)).flatMap Phrase.tokens = C.parse.tokens a s by
          simpa [phrases] using restored [] (C.parse.tokens a s)] at ahead
  refine ⟨q',block_ahead ahead (SegmentWriter.expands_wide (p := limits n C.parse.least) ?_
    (Nat.le_max_left ..) ?_ (SegmentWriter.tokens_valid C a s)) rfl⟩
  · exact Nat.le_refl _
  · exact (by decide : 16777216 ≤ 16779333)

theorem pieces_read (C : Choices n mode) (size : ∀ s ∈ ss, Write.fits s) (m : Claim) (a : Bytes)
    (q : Partial) (bit : Nat) (rest : Bits) :
    ∃ q', read (environment ctx src (normal n)) m bit ⟨a,q⟩
        (Segments.serialAt id (piece C) a bit ss ++ rest) =
      read (environment ctx src (normal n)) m
        (bit+(Segments.serialAt id (piece C) a bit ss).length) ⟨a++ss.flatten,q'⟩ rest := by
  induction ss generalizing a q bit with
  | nil => exact ⟨q,by simp [Segments.serialAt]⟩
  | cons s ss ih =>
    obtain ⟨fits,size⟩ := List.forall_mem_cons.mp size
    obtain ⟨q₁,first⟩ := piece_read (ctx := ctx) (src := src) C fits m a q bit
      (Segments.serialAt id (piece C) (a++s) (bit+(piece C a s bit).length) ss ++ rest)
    obtain ⟨q',later⟩ := ih size (a++s) q₁ (bit+(piece C a s bit).length)
    refine ⟨q',?_⟩
    rw [Segments.serialAt,List.append_assoc]
    change read _ m bit ⟨a,q⟩ (piece C a s bit ++ (Segments.serialAt id (piece C) (a++s)
      (bit+(piece C a s bit).length) ss ++ rest)) = _
    rw [read_more first,later,List.length_append,Nat.add_assoc,List.flatten_cons,
      List.append_assoc]
    rfl

/-- A marker changes nothing for the reader, whatever its bytes are. -/
theorem marker_read {xs : Bytes} (short : xs.length ≤ 16777216) (rest : Bits) :
    block e m bit w (Meta.chunk false bit xs ++ rest) = some (false,w,rest) := by
  let place := bit+(Meta.opening false xs.length).length
  let text := List.replicate (padding place) false ++ unpack xs
  have head := Grammar.run_append _ (Meta.header_ok false short) (text++rest)
  have spec : (alignedLiteral place xs.length).accepts xs text := ⟨rfl,rfl⟩
  unfold block
  rw [show Meta.chunk false bit xs ++ rest = Meta.opening false xs.length ++ (text++rest) by
    rw [Meta.chunk,List.append_assoc],head,Option.bind_some]
  dsimp only
  rw [List.length_append,Nat.add_sub_cancel]
  unfold payload
  dsimp only
  rw [show (alignedLiteral (bit+(Meta.opening false xs.length).length) xs.length).run
    (text++rest) = some (xs,rest) from Grammar.run_append _ spec rest]
  rfl

/-- The bits of a stripe with the segments `ss` behind the input `h`. Its pieces are those of
    an input that starts with the stripe. The marker behind them gets bytes that `mark` makes
    of the input up to there and of the number of bits. -/
def stripe (C : Choices n mode) (mark : Bytes → Nat → Bytes) (h : Bytes) (ss : List Bytes)
    (bit : Nat) : Bits :=
  let bits := Segments.serialAt id (piece C) [] bit ss
  bits ++ Meta.chunk false (bit+bits.length) (mark (h++ss.flatten) bits.length)

/-- What the markers have to claim. -/
def marks (C : Choices n mode) (mark : Bytes → Nat → Bytes) :
    Bytes → Nat → List (List Bytes) → List Part
  | _, _, [] => []
  | h, bit, ss::gs => ⟨.of h,(stripe C mark h ss bit).length⟩ ::
      marks C mark (h++ss.flatten) (bit+(stripe C mark h ss bit).length) gs

theorem stripe_read (C : Choices n mode) {mark : Bytes → Nat → Bytes}
    (short : ∀ h k, (mark h k).length ≤ 16777216) (size : ∀ s ∈ ss, Write.fits s) (m : Claim)
    (q : Partial) (h : Bytes) (bit : Nat) (rest : Bits) :
    ∃ q', read (environment ctx src (normal n)) m bit ⟨[],q⟩ (stripe C mark h ss bit ++ rest) =
      read (environment ctx src (normal n)) m (bit+(stripe C mark h ss bit).length)
        ⟨ss.flatten,q'⟩ rest := by
  unfold stripe
  dsimp only
  generalize marker : Meta.chunk false (bit+(Segments.serialAt id (piece C) [] bit ss).length)
    (mark (h++ss.flatten) (Segments.serialAt id (piece C) [] bit ss).length) = text
  obtain ⟨q',first⟩ := pieces_read (ctx := ctx) (src := src) C size m [] q bit (text++rest)
  refine ⟨q',?_⟩
  rw [List.append_assoc,first,List.nil_append]
  subst marker
  rw [read_more (marker_read (short _ _) rest),List.length_append,Nat.add_assoc]

/-- The workers for all stripes of an input. An empty last meta-block follows the last one. -/
theorem stripes_join (C : Choices n mode) {mark : Bytes → Nat → Bytes}
    (short : ∀ h k, (mark h k).length ≤ 16777216) (some_ : gs ≠ [])
    (size : ∀ ss ∈ gs, ∀ s ∈ ss, Write.fits s) (q : Partial) (h : Bytes) (bit : Nat)
    {fill : Bits} (zero : fill.length < 8 ∧ fill = List.replicate fill.length false) :
    join equal h ((jobs bit q (Segments.serialAt List.flatten (stripe C mark) h bit gs ++
      (stop ++ fill)) (marks C mark h bit gs)).map (Job.run (environment ctx src (normal n)))) =
        some (h++gs.flatten.flatten) := by
  induction gs generalizing q h bit with
  | nil => contradiction
  | cons ss gs ih =>
    obtain ⟨here,size⟩ := List.forall_mem_cons.mp size
    cases gs with
    | nil =>
      obtain ⟨q',done⟩ := stripe_read (ctx := ctx) (src := src) C short here (.of h) q h bit
        (stop ++ fill)
      have ending (bit : Nat) (w : Own) : read (environment ctx src (normal n)) (.of h) bit w
          (stop ++ fill) = some (true,w,fill) := by
        have last : block (environment ctx src (normal n)) (.of h) bit w (stop ++ fill) =
            some (true,w,fill) := by
          unfold block
          rw [Grammar.run_append _ stop_ok fill]
          rfl
        rw [read,ite_eq_right (by simp [stop])]
        split
        next none_ => rw [last] at none_; contradiction
        next again => rw [last] at again; cases again; rfl
        next again => rw [last] at again; cases again
      rw [marks,marks,jobs,List.map_cons,List.map_nil,Job.run]
      dsimp only
      rw [Segments.serialAt,Segments.serialAt,List.append_nil,done,ending,join,
        ite_eq_left (equal_self _),ite_eq_left rfl,ite_eq_left ⟨rfl,zero⟩]
      simp
    | cons ss' gs =>
      obtain ⟨q',done⟩ := stripe_read (ctx := ctx) (src := src) C short here (.of h) q h bit []
      rw [List.append_nil,read_end] at done
      have later := ih (by simp) size {} (h++ss.flatten) (bit+(stripe C mark h ss bit).length)
      rw [Segments.serialAt,marks,List.append_assoc]
      rw [show marks C mark (h++ss.flatten) (bit+(stripe C mark h ss bit).length) (ss'::gs) =
        ⟨.of (h++ss.flatten),(stripe C mark (h++ss.flatten) ss'
          (bit+(stripe C mark h ss bit).length)).length⟩ ::
            marks C mark (h++ss.flatten++ss'.flatten)
              (bit+(stripe C mark h ss bit).length+(stripe C mark (h++ss.flatten) ss'
                (bit+(stripe C mark h ss bit).length)).length) gs from rfl] at later ⊢
      rw [jobs,List.map_cons,Job.run]
      dsimp only
      rw [List.take_left,List.drop_left,done,join,ite_eq_left (equal_self _),
        ite_eq_right (by decide),later]
      simp [List.append_assoc]

/-- The stream of an input that is divided into stripes, and each of these into segments. -/
def written (C : Choices n mode) (mark : Bytes → Nat → Bytes) (gs : List (List Bytes)) : Bytes :=
  pack ((normal n).wire ++
    (Segments.serialAt List.flatten (stripe C mark) [] (normal n).wire.length gs ++ stop))

/-- **The stripes of an encoder are read at the same time.** Every stripe is written as if the
    input started there, and the claims are true. Then all workers are accepted, and their
    joined output is the input. -/
theorem stripes_parallel (width : legal n) (C : Choices n mode) {mark : Bytes → Nat → Bytes}
    (short : ∀ h k, (mark h k).length ≤ 16777216) (some_ : gs ≠ [])
    (size : ∀ ss ∈ gs, ∀ s ∈ ss, Write.fits s) (le : gs.flatten.flatten.length ≤ limit) :
    fast equal ctx src false limit (marks C mark [] (normal n).wire.length gs)
      (written C mark gs) = some gs.flatten.flatten := by
  let place := (normal n).wire.length
  let bits := (normal n).wire ++
    (Segments.serialAt List.flatten (stripe C mark) [] place gs ++ stop)
  let fill := List.replicate (padding bits.length) false
  have whole : unpack (written C mark gs) = (normal n).wire ++
      (Segments.serialAt List.flatten (stripe C mark) [] place gs ++ (stop ++ fill)) := by
    rw [written,unpack_pack,align]
    change bits ++ fill = _
    simp only [bits,List.append_assoc]
  have total := congrArg List.length whole
  rw [unpack_length,List.length_append] at total
  have zero : fill.length < 8 ∧ fill = List.replicate fill.length false := by
    refine ⟨?_,by simp [fill]⟩
    unfold fill
    rw [List.length_replicate]
    exact Nat.mod_lt _ (by decide)
  have joined := stripes_join (ctx := ctx) (src := src) C short some_ size (.known {}) [] place
    zero
  unfold fast
  rw [whole,show (window false).run _ = some (normal n,_) from
    window_read (shared := false) (w := normal n) ⟨width.1,width.2⟩ _]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [show 8*(written C mark gs).length-(Segments.serialAt List.flatten (stripe C mark) [] place
    gs ++ (stop ++ fill)).length = place by omega,joined,Option.bind_some,List.nil_append,
    ite_eq_left le]

/-- The formal decoder returns the input as well. -/
theorem stripes_decode (width : legal n) (C : Choices n mode) {mark : Bytes → Nat → Bytes}
    (short : ∀ h k, (mark h k).length ≤ 16777216) (some_ : gs ≠ [])
    (size : ∀ ss ∈ gs, ∀ s ∈ ss, Write.fits s) (plain : ∀ w, (environment ctx src w).Plain)
    (le : gs.flatten.flatten.length ≤ limit) :
    decode ctx src false limit (written C mark gs) = some gs.flatten.flatten :=
  fast_sound plain equal_strict (stripes_parallel width C short some_ size le)

end RCompress.Brotli.Stripe
