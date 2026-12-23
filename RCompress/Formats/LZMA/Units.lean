import RCompress.Core.PlaceBytes

/-!
Units of an LZMA2 stream.

A chunk says in its first byte what it resets. A chunk that resets the dictionary also
drops the properties, the probabilities and the state, so it needs nothing in front of
it. The chunks from one such reset to the next form a unit. Units decode on their own.
Their results are the parts of the serial result, and the serial decoder fails exactly
when a unit fails. The headers carry the sizes, so the place of every unit is known
before anything is decoded.

The decoder of a chunk body is a parameter. It may read the whole dictionary since the
last reset. The module makes no claim about speed.
-/
namespace RCompress.LZMA.Units
open Wire

/-- What a chunk resets. The four levels of a coded chunk are nothing, the state, the state
    with new properties, and all of this with the dictionary. -/
inductive Kind where
  | raw (dictionary : Bool)
  | coded (level : Fin 4)
  deriving Repr, DecidableEq

structure Chunk where
  kind : Kind
  /-- Number of output bytes from the header. -/
  size : Nat
  properties : UInt8
  body : Bytes
  deriving Repr, DecidableEq

/-- The chunk starts a unit. -/
def Chunk.opens (c : Chunk) : Bool := match c.kind with
  | .raw dictionary => dictionary
  | .coded level => level = 3

/-- The decoder of chunk bodies. `M` holds properties, probabilities, the token state and
    the last distances. -/
structure Codec (M : Type) where
  fresh : UInt8 → Option M
  reset : M → M
  /-- Model, dictionary, body and output size give the output and the next model. -/
  decode : M → Bytes → Bytes → Nat → Option (Bytes × M)

/-- The bytes since the last dictionary reset, and the model. Before the first reset there
    is no dictionary. Behind a dictionary reset without properties there is no model. -/
structure State (M : Type) where
  dictionary : Option Bytes
  model : Option M

variable {M : Type} {k : Codec M} {s s' : State M} {c : Chunk} {cs : List Chunk}
  {us : List (List Chunk)}

def start : State M := ⟨none,none⟩

/-- Decode a body and check the size. -/
def Codec.body (k : Codec M) (m : M) (d : Bytes) (c : Chunk) : Option (Bytes × State M) := do
  let (out,m) ← k.decode m d c.body c.size
  if out.length = c.size then some (out,⟨some (d++out),some m⟩) else none

/-- One chunk. -/
def Codec.step (k : Codec M) (s : State M) (c : Chunk) : Option (Bytes × State M) :=
  match c.kind with
  | .raw true => if c.body.length = c.size then some (c.body,⟨some c.body,none⟩) else none
  | .raw false => do
    let d ← s.dictionary
    if c.body.length = c.size then some (c.body,⟨some (d++c.body),s.model⟩) else none
  | .coded 0 => do k.body (← s.model) (← s.dictionary) c
  | .coded 1 => do k.body (k.reset (← s.model)) (← s.dictionary) c
  | .coded 2 => do k.body (← k.fresh c.properties) (← s.dictionary) c
  | .coded 3 => do k.body (← k.fresh c.properties) [] c

/-- The serial decoder. -/
def Codec.run (k : Codec M) (s : State M) : List Chunk → Option (Bytes × State M)
  | [] => some ([],s)
  | c::cs => do
    let (a,s) ← k.step s c
    let (b,s) ← k.run s cs
    return (a++b,s)

/-- The output of a list of chunks behind a given state. -/
def Codec.output (k : Codec M) (s : State M) (cs : List Chunk) : Option Bytes :=
  (k.run s cs).map Prod.fst

/-! ## A reset forgets everything -/

/-- **A chunk that resets the dictionary needs nothing in front of it.** -/
theorem step_opens (opens : c.opens = true) (s s' : State M) : k.step s c = k.step s' c := by
  obtain ⟨kind,size,properties,body⟩ := c
  cases kind with
  | raw dictionary =>
    simp only [Chunk.opens] at opens
    subst opens
    rfl
  | coded level =>
    simp only [Chunk.opens,decide_eq_true_eq] at opens
    subst opens
    rfl

theorem run_opens (opens : ∀ c ∈ cs.head?, c.opens = true) (some_ : cs ≠ [])
    (s s' : State M) : k.run s cs = k.run s' cs := by
  cases cs with
  | nil => exact absurd rfl some_
  | cons c cs => rw [Codec.run,Codec.run,step_opens (opens c rfl) s s']

theorem run_append (as bs : List Chunk) : k.run s (as++bs) = do
    let (a,s) ← k.run s as
    let (b,s) ← k.run s bs
    return (a++b,s) := by
  induction as generalizing s with
  | nil =>
    simp only [List.nil_append,Codec.run,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases k.run s bs <;> rfl
  | cons c as ih =>
    simp only [List.cons_append,Codec.run,ih,Option.bind_eq_bind,Option.pure_def]
    cases k.step s c with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases k.run x.2 as with
      | none => rfl
      | some y =>
        simp only [Option.bind_some]
        cases k.run y.2 bs with
        | none => rfl
        | some z => simp

/-! ## Units -/

/-- Cut in front of every chunk that starts a unit. -/
def units : List Chunk → List (List Chunk)
  | [] => []
  | c::cs => match units cs with
    | [] => [[c]]
    | u::us => if (cs.head?.map Chunk.opens).getD false then [c]::u::us else (c::u)::us

/-- Every unit but the first one starts with a reset. -/
def Cut : List (List Chunk) → Prop
  | [] => True
  | _::us => ∀ u ∈ us, u ≠ [] ∧ ∀ c ∈ u.head?, c.opens = true

theorem units_flatten (cs : List Chunk) : (units cs).flatten = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [units]
    split
    next none => rw [none] at ih;simp at ih;simp [← ih]
    next u us eq =>
      rw [eq] at ih
      split
      · rw [List.flatten_cons,ih];rfl
      · rw [List.flatten_cons,List.cons_append,← List.flatten_cons,ih]

theorem units_head (cs : List Chunk) : ∀ u ∈ (units cs).head?, u ≠ [] ∧ u.head? = cs.head? := by
  cases cs with
  | nil => intro u mem;contradiction
  | cons c cs =>
    intro u mem
    rw [units] at mem
    split at mem
    · cases mem;simp
    · split at mem <;> cases mem <;> simp

theorem units_cut (cs : List Chunk) : Cut (units cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    have head := units_head cs
    rw [units]
    split
    · intro u mem;contradiction
    next u us eq =>
      rw [eq] at ih head
      have first := head u rfl
      split
      next opens =>
        intro v mem
        rcases List.mem_cons.mp mem with rfl | later
        · refine ⟨first.1,fun c mem => ?_⟩
          rw [first.2] at mem
          rw [Option.mem_def.mp mem] at opens
          simpa using opens
        · exact ih v later
      · exact ih

/-- **Units decode on their own.** The serial output is the concatenation of the outputs of
    the units, each from the start state. The serial decoder fails exactly when a unit
    fails. -/
theorem output_units (cut : Cut us) : k.output start us.flatten =
    (us.mapM (k.output start)).map List.flatten := by
  have general (us : List (List Chunk)) (s : State M)
      (cut : ∀ u ∈ us, u ≠ [] ∧ ∀ c ∈ u.head?, c.opens = true) :
      k.output s us.flatten = (us.mapM (k.output start)).map List.flatten := by
    induction us generalizing s with
    | nil => rfl
    | cons u us ih =>
      have own := cut u List.mem_cons_self
      rw [List.flatten_cons,Codec.output,run_append,run_opens own.2 own.1 s start,List.mapM_cons]
      simp only [Option.bind_eq_bind,Option.pure_def]
      rw [show k.output start u = (k.run start u).map Prod.fst from rfl]
      cases k.run start u with
      | none => rfl
      | some x =>
        have rest := ih x.2 fun v mem => cut v (List.mem_cons_of_mem _ mem)
        simp only [Option.bind_some,Option.map_some]
        rw [Codec.output] at rest
        cases more : k.run x.2 us.flatten with
        | none =>
          rw [more] at rest
          cases all : us.mapM (k.output start) with
          | none => rfl
          | some _ => rw [all] at rest;contradiction
        | some y =>
          rw [more] at rest
          cases all : us.mapM (k.output start) with
          | none => rw [all] at rest;contradiction
          | some ys =>
            rw [all] at rest
            simp only [Option.map_some,Option.some.injEq] at rest
            simp [rest]
  cases us with
  | nil => rfl
  | cons u us =>
    rw [List.flatten_cons,Codec.output,run_append,List.mapM_cons]
    simp only [Option.bind_eq_bind,Option.pure_def]
    rw [show k.output start u = (k.run start u).map Prod.fst from rfl]
    cases k.run start u with
    | none => rfl
    | some x =>
      have rest := general us x.2 cut
      simp only [Option.bind_some,Option.map_some]
      rw [Codec.output] at rest
      cases more : k.run x.2 us.flatten with
      | none =>
        rw [more] at rest
        cases all : us.mapM (k.output start) with
        | none => rfl
        | some _ => rw [all] at rest;contradiction
      | some y =>
        rw [more] at rest
        cases all : us.mapM (k.output start) with
        | none => rw [all] at rest;contradiction
        | some ys =>
          rw [all] at rest
          simp only [Option.map_some,Option.some.injEq] at rest
          simp [rest]

/-- The parallel decoder is the serial decoder. -/
theorem decode_units (cs : List Chunk) : k.output start cs =
    ((units cs).mapM (k.output start)).map List.flatten := by
  rw [← output_units (units_cut cs),units_flatten]

theorem output_none (cs : List Chunk) : k.output start cs = none ↔
    ∃ u ∈ units cs, k.output start u = none := by
  rw [decode_units,Option.map_eq_none_iff]
  induction units cs with
  | nil => simp
  | cons u us ih =>
    rw [List.mapM_cons]
    cases one : k.output start u with
    | none => simp [one]
    | some a =>
      cases all : us.mapM (k.output start) with
      | none =>
        obtain ⟨v,mem,none⟩ := ih.mp all
        simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_none,true_iff]
        exact ⟨v,List.mem_cons_of_mem _ mem,none⟩
      | some bs =>
        have no : ¬∃ u ∈ us, k.output start u = none := fun h => by
          rw [ih.mpr h] at all
          contradiction
        simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,reduceCtorEq,
          List.mem_cons,false_iff]
        rintro ⟨v,rfl | mem,none⟩
        · rw [one] at none
          contradiction
        · exact no ⟨v,mem,none⟩

/-! ## Sizes from the headers -/

def total (cs : List Chunk) : Nat := (cs.map Chunk.size).sum

theorem body_size {m : M} {d : Bytes} {x : Bytes × State M} (ok : k.body m d c = some x) :
    x.1.length = c.size := by
  simp only [Codec.body,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨y,_,ok⟩ := ok
  split at ok
  next eq => cases ok;exact eq
  next => contradiction

theorem step_size {x : Bytes × State M} (ok : k.step s c = some x) : x.1.length = c.size := by
  unfold Codec.step at ok
  split at ok
  · split at ok
    next eq => cases ok;exact eq
    next => contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨d,_,ok⟩ := ok
    split at ok
    next eq => cases ok;exact eq
    next => contradiction
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  · obtain ⟨_,_,_,_,ok⟩ := ok
    exact body_size ok
  · obtain ⟨_,_,_,_,ok⟩ := ok
    exact body_size ok
  · obtain ⟨_,_,_,_,ok⟩ := ok
    exact body_size ok
  · obtain ⟨_,_,ok⟩ := ok
    exact body_size ok

/-- The headers of a unit announce the size of its output. -/
theorem output_size {out : Bytes} (ok : k.output s cs = some out) : out.length = total cs := by
  rw [Codec.output,Option.map_eq_some_iff] at ok
  obtain ⟨x,run,rfl⟩ := ok
  induction cs generalizing s x with
  | nil => cases run;rfl
  | cons c cs ih =>
    simp only [Codec.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at run
    obtain ⟨a,one,b,more,rfl⟩ := run
    rw [List.length_append,step_size one,ih _ more]
    simp [total]

/-- Offsets of the units from the headers alone. -/
def offsets : Nat → List (List Chunk) → List Nat
  | _, [] => []
  | o, u::us => o :: offsets (o+total u) us

/-- **Every unit has its place before anything is decoded.** The units may be written in
    any order into a buffer of the announced size. It ends as the serial output. -/
theorem units_placed {outs : List Bytes} (ok : (units cs).mapM (k.output start) = some outs)
    {jobs : List (Nat × Bytes)} (perm : jobs.Perm ((offsets 0 (units cs)).zip outs))
    {buf : Bytes} (room : buf.length = total cs) :
    k.output start cs = some (placeAll buf jobs) := by
  have lengths : ∀ (us : List (List Chunk)) (outs : List Bytes) (o : Nat),
      us.mapM (k.output start) = some outs →
        (offsets o us).zip outs = starts o outs ∧ outs.flatten.length = total us.flatten := by
    intro us
    induction us with
    | nil => intro outs o ok;cases ok;exact ⟨rfl,rfl⟩
    | cons u us ih =>
      intro outs o ok
      rw [List.mapM_cons] at ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨a,one,bs,more,rfl⟩ := ok
      have size := output_size one
      obtain ⟨zip,sum⟩ := ih bs (o+total u) more
      refine ⟨?_,?_⟩
      · rw [offsets,List.zip_cons_cons,starts,size,zip]
      · rw [List.flatten_cons,List.length_append,sum,size]
        simp [total]
  obtain ⟨zip,sum⟩ := lengths _ _ 0 ok
  rw [units_flatten] at sum
  rw [zip] at perm
  rw [decode_units,ok,place_exact perm (by omega)]
  rfl

/-! ## Headers in the byte stream -/

/-- Read a chunk with its body from an LZMA2 stream. The byte 0 ends the stream. -/
def readChunk : Bytes → Option (Option Chunk × Bytes)
  | [] => none
  | control::rest =>
    let c := control.toNat
    let take (kind : Kind) (size n : Nat) (properties : UInt8) (rest : Bytes) :=
      if rest.length < n then none
      else some (some ⟨kind,size,properties,rest.take n⟩,rest.drop n)
    if c = 0 then some (none,rest)
    else if c < 3 then match rest with
      | n1::n0::rest =>
        let n := n1.toNat*256+n0.toNat+1
        take (.raw (c = 1)) n n 0 rest
      | _ => none
    else if c < 128 then none
    else match rest with
      | s1::s0::n1::n0::rest =>
        let size := c%32*65536+s1.toNat*256+s0.toNat+1
        let n := n1.toNat*256+n0.toNat+1
        if c < 192 then take (.coded (Fin.ofNat 4 (c/32))) size n 0 rest
        else match rest with
          | p::rest => take (.coded (Fin.ofNat 4 (c/32))) size n p rest
          | [] => none
      | _ => none

/-- The serial decoder reads a header, decodes the chunk and goes on. `fuel` bounds the
    number of chunks. The result has the bytes behind the end marker. -/
def Codec.stream (k : Codec M) : Nat → State M → Bytes → Option (Bytes × Bytes)
  | 0, _, _ => none
  | fuel+1, s, bs => do
    let (c,rest) ← readChunk bs
    match c with
    | none => some ([],rest)
    | some c =>
      let (a,s) ← k.step s c
      let (b,rest) ← k.stream fuel s rest
      return (a++b,rest)

/-- A walk over the headers that decodes nothing. -/
def walk : Nat → Bytes → Option (List Chunk × Bytes)
  | 0, _ => none
  | fuel+1, bs => do
    let (c,rest) ← readChunk bs
    match c with
    | none => some ([],rest)
    | some c =>
      let (cs,rest) ← walk fuel rest
      return (c::cs,rest)

theorem stream_walk (fuel : Nat) (s : State M) (bs : Bytes) : k.stream fuel s bs = do
    let (cs,rest) ← walk fuel bs
    let out ← k.output s cs
    return (out,rest) := by
  induction fuel generalizing s bs with
  | zero => rfl
  | succ fuel ih =>
    simp only [Codec.stream,walk,Option.bind_eq_bind,Option.pure_def]
    cases readChunk bs with
    | none => rfl
    | some x =>
      obtain ⟨c,rest⟩ := x
      cases c with
      | none => rfl
      | some c =>
        simp only [Option.bind_some,ih,Option.bind_eq_bind,Option.pure_def]
        cases walk fuel rest with
        | none =>
          simp only [Option.bind_none]
          cases k.step s c <;> rfl
        | some y =>
          simp only [Option.bind_some,Codec.output,Codec.run,Option.bind_eq_bind,
            Option.pure_def]
          cases k.step s c with
          | none => rfl
          | some z =>
            simp only [Option.bind_some]
            cases k.run z.2 y.1 <;> rfl

/-- **The parallel LZMA2 decoder.** Walk over the headers, cut at the dictionary resets,
    decode every unit from the start state and concatenate. The result is that of the serial
    decoder for every input, failures and trailing bytes included. -/
theorem stream_units (fuel : Nat) (bs : Bytes) : k.stream fuel start bs = do
    let (cs,rest) ← walk fuel bs
    let outs ← (units cs).mapM (k.output start)
    return (outs.flatten,rest) := by
  rw [stream_walk]
  simp only [Option.bind_eq_bind,Option.pure_def]
  cases walk fuel bs with
  | none => rfl
  | some x =>
    simp only [Option.bind_some,decode_units]
    cases (units x.1).mapM (k.output start) <;> rfl

end RCompress.LZMA.Units
