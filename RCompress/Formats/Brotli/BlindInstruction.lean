import RCompress.Formats.Brotli.Instruction
import RCompress.Formats.Brotli.UnknownRing

/-!
One instruction read without the earlier output.

The formal reader needs two things from its history to read an instruction: the
last two bytes, which select the tree of the next literal, and the ring of the
last four distances. If all contexts of a block type have the same literal tree,
then the two bytes have no influence on the bits. If the distance code refers to a
known entry, then the unknown entries have none either.

A worker therefore reads with zero bytes and with the initial ring in place of the
unknown entries. The statements compare this reading with the reading behind any
real history. Both use the same grammar, `instruction`. A reading that fails here
fails behind every history, also if the ring is unknown.

The context of a dictionary reference may differ. It has no meaning unless the
dictionary depends on contexts, which the ordinary format does not have.
-/
namespace RCompress.Brotli
open Wire

/-- On every block type all contexts have the literal tree of the first context. -/
def Coding.Flat (c : Coding) : Prop :=
  ∀ kind ctx, ctx < 64 → c.litMap[64*kind+ctx]? = c.litMap[64*kind]?

/-- The same as a finite test. -/
def Coding.flat (c : Coding) : Bool :=
  (List.range (c.litMap.size/64+1)).all fun kind =>
    (List.range 64).all fun ctx => c.litMap[64*kind+ctx]? == c.litMap[64*kind]?

theorem Coding.flat_iff {c : Coding} : c.flat = true ↔ c.Flat := by
  simp only [flat,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro ok kind ctx small
    by_cases inside : kind < c.litMap.size/64+1
    · exact ok kind inside ctx small
    · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  · exact fun ok kind _ ctx small => ok kind ctx small

instance (c : Coding) : Decidable c.Flat := decidable_of_iff _ Coding.flat_iff

theorem Coding.Flat.literal {c : Coding} (flat : c.Flat) (kind : Nat) {i j : Nat}
    (hi : i < 64) (hj : j < 64) : c.literal kind i = c.literal kind j := by
  unfold Coding.literal
  rw [flat kind i hi,flat kind j hj]

variable {t : ContextTables} {c : Coding} {s d : Category} {q : Partial} {r : Recent}
  {p : Distances}

/-! ## Literals -/

/-- The last two bytes have no influence on the symbols, the bits and the block
    types of a run of literals. -/
theorem literals_flat (flat : c.Flat) (x y x' y' : UInt8) (rev : Bytes) (n : Nat) (bs : Bits) :
    match (literals t c s x y rev n).run bs with
    | none => (literals t c s x' y' rev n).run bs = none
    | some (ins,rest) => ∃ ins', (literals t c s x' y' rev n).run bs = some (ins',rest) ∧
        ins'.category = ins.category ∧ ins'.bytes = ins.bytes := by
  induction n generalizing s x y x' y' rev bs with
  | zero => exact ⟨_,rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [literals,Grammar.run_bind]
    cases s.request.run bs with
    | none => rfl
    | some a =>
      obtain ⟨kind,bs⟩ := a
      simp only [Option.bind_some]
      cases (Grammar.requireSome c.modes[kind.current]?).run bs with
      | none => rfl
      | some a =>
        obtain ⟨mode,bs⟩ := a
        simp only [Option.bind_some]
        rw [flat.literal kind.current (context_bound t mode x' y') (context_bound t mode x y)]
        cases (Grammar.requireSome (c.literal kind.current (contextID t mode x y))).run bs with
        | none => rfl
        | some a =>
          obtain ⟨book,bs⟩ := a
          simp only [Option.bind_some]
          cases book.symbol.run bs with
          | none => rfl
          | some a =>
            obtain ⟨b,bs⟩ := a
            by_cases byte : b < 256
            · simp only [Option.bind_some,byte,↓reduceIte]
              exact ih _ x _ x' _ bs
            · simp only [Option.bind_some,byte,↓reduceIte]
              rfl

/-! ## Distances -/

/-- With the initial ring in place of unknown entries, a code that refers to one of
    them has some distance. -/
theorem blind_positive {code extra : Nat} (blind : q.sees code = false) :
    0 < p.resolve (q.fill {}) code extra := by
  obtain ⟨a,b,c,d⟩ := q
  unfold Partial.sees at blind
  have small : code < 16 := by split at blind <;> grind
  simp only [Distances.resolve,small,↓reduceIte,Recent.short,Partial.fill]
  split at blind
  · cases a <;> simp_all
  · cases b <;> simp_all
  · cases c <;> simp_all
  · cases d <;> simp_all
  · split at blind
    next near =>
      cases a with
      | some => contradiction
      | none => simp only [near,↓reduceIte,Option.getD_none]; grind
    next far =>
      cases b with
      | some => contradiction
      | none => simp only [far,↓reduceIte,Option.getD_none]; grind

/-- The bits of a distance do not depend on the ring. Its value is right if the code
    refers to a known entry. -/
theorem distance_blind (agree : q.Agrees r) (code : Nat) (bs : Bits) :
    match (p.distance (q.fill {}) code).run bs with
    | none => (p.distance r code).run bs = none
    | some (n,rest) => q.sees code → (p.distance r code).run bs = some (n,rest) := by
  unfold Distances.distance
  by_cases legal : p.allowed code
  · simp only [legal,↓reduceIte,Grammar.run_bind,Grammar.run_field]
    cases readLow (p.bits code) bs with
    | none => rfl
    | some a =>
      obtain ⟨extra,bs⟩ := a
      simp only [Option.bind_some]
      cases sees : q.sees code with
      | true =>
        rw [Partial.short_fill agree sees {}]
        split <;> rename_i eq <;> rw [eq]
        exact fun _ => rfl
      | false =>
        have pos := blind_positive (p := p) (extra := extra) sees
        simp only [pos,↓reduceIte,Grammar.run_pure]
        exact fun no => absurd no (by decide)
  · simp only [legal,↓reduceIte]
    rfl

/-! ## The whole instruction -/

/-- A reference without its context. -/
def Reference.plain (v : Reference) : Reference := {v with context := 0}

def Instruction.plain (op : Instruction) : Instruction :=
  {op with reference := op.reference.map Reference.plain}

/-- The code of a distance is implicit or comes from the book of its block type. -/
def distanceCode (c : Coding) (d : Category) (m : Command) : Grammar (Nat × Category) :=
  if m.implicitDistance then pure (0,d) else do
    let kind ← d.request
    let book ← Grammar.requireSome (c.distance kind.current m.copy)
    let tag ← book.symbol
    pure (tag,kind)

theorem reference_run (m : Command) (ins : Inserted) (bs : Bits) :
    (reference t c d r m ins).run bs = ((distanceCode c d m).run bs).bind fun ((tag,kind),bs) =>
      ((c.params.distance r tag).run bs).bind fun (n,bs) =>
        ((Grammar.requireSome c.modes[ins.category.current]?).run bs).map fun (mode,bs) =>
          ((⟨tag,n,m.copy,contextID t mode ins.newest ins.older⟩,kind),bs) := by
  unfold reference distanceCode
  have last {α β : Type} (x : Option α) (f : α → β) :
      x.map f = x.bind fun a => some (f a) := by cases x <;> rfl
  cases m.implicitDistance <;>
    simp only [Bool.false_eq_true,↓reduceIte,Grammar.run_bind,Grammar.run_pure,
      Option.bind_assoc,Option.bind_some,last]

theorem reference_blind (agree : q.Agrees r) (m : Command) {ins ins' : Inserted}
    (same : ins'.category = ins.category) (bs : Bits) :
    match (reference t c d (q.fill {}) m ins).run bs with
    | none => (reference t c d r m ins').run bs = none
    | some ((v,next),rest) => q.sees v.tag → ∃ v',
        (reference t c d r m ins').run bs = some ((v',next),rest) ∧ v'.plain = v.plain := by
  rw [reference_run,reference_run,same]
  cases (distanceCode c d m).run bs with
  | none => rfl
  | some a =>
    obtain ⟨⟨tag,kind⟩,bs⟩ := a
    simp only [Option.bind_some]
    have value := distance_blind (p := c.params) agree tag bs
    generalize (c.params.distance (q.fill {}) tag).run bs = blind at value ⊢
    generalize (c.params.distance r tag).run bs = real at value ⊢
    cases blind with
    | none => rw [show real = none from value];rfl
    | some a =>
      obtain ⟨n,bs⟩ := a
      cases c.modes[ins.category.current]? with
      | none => cases real <;> rfl
      | some mode =>
        intro sees
        rw [show real = some (n,bs) from value sees]
        exact ⟨_,rfl,rfl⟩

/-- **An instruction without the earlier output.** With flat literal contexts the
    reading behind any history has the same literals, reference, block types and rest,
    provided that the distance code refers to a known entry. If the reading fails
    here, then it fails behind every history. -/
theorem instruction_blind (flat : c.Flat) (agree : q.Agrees r) {s : Categories}
    (x y : UInt8) (k : Nat) (bs : Bits) :
    match (instruction t c s (q.fill {}) 0 0 k).run bs with
    | none => (instruction t c s r x y k).run bs = none
    | some (op,rest) => (∀ v, op.reference = some v → q.sees v.tag) → ∃ op',
        (instruction t c s r x y k).run bs = some (op',rest) ∧ op'.plain = op.plain := by
  unfold instruction
  simp only [Grammar.run_bind]
  cases (command c s.commands).run bs with
  | none => rfl
  | some a =>
    obtain ⟨⟨m,i⟩,bs⟩ := a
    simp only [Option.bind_some]
    by_cases many : m.insert > k
    · simp only [many,↓reduceIte]
      rfl
    · simp only [many,↓reduceIte,Grammar.run_bind]
      have text := literals_flat (t := t) (s := s.literals) flat 0 0 x y [] m.insert bs
      generalize (literals t c s.literals 0 0 [] m.insert).run bs = blind at text ⊢
      generalize (literals t c s.literals x y [] m.insert).run bs = real at text ⊢
      cases blind with
      | none => rw [show real = none from text];rfl
      | some a =>
        obtain ⟨ins,bs⟩ := a
        obtain ⟨ins',rfl,category,bytes⟩ := text
        by_cases full : m.insert = k
        · simp only [Option.bind_some,full,↓reduceIte,Grammar.run_pure]
          exact fun _ => ⟨_,rfl,by rw [bytes,category]⟩
        · simp only [Option.bind_some,full,↓reduceIte,Grammar.run_bind]
          have ref := reference_blind (t := t) (c := c) (d := s.distances) agree m category bs
          generalize (reference t c s.distances (q.fill {}) m ins).run bs = blind at ref ⊢
          generalize (reference t c s.distances r m ins').run bs = real at ref ⊢
          cases blind with
          | none => rw [show real = none from ref];rfl
          | some a =>
            obtain ⟨⟨v,next⟩,bs⟩ := a
            intro sees
            obtain ⟨v',rfl,plain⟩ := ref (sees v rfl)
            exact ⟨_,rfl,by simp only [Instruction.plain,Option.map_some,plain,bytes,category]⟩

end RCompress.Brotli
