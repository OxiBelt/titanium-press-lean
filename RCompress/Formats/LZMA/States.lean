import Init

/-!
What the tokens of an LZMA segment need to know about the tokens in front of it.

The contexts of LZMA depend on a state with twelve values and on the last four
distances. The state forgets its start after a few tokens. The byte at the last
distance matters for a literal behind a match only. If no token of a segment repeats
a distance from before the segment, only the first token can depend on those
distances. The module makes no claim about speed.
-/
namespace RCompress.LZMA

/-- The four kinds of tokens that the state distinguishes. A short repeat copies one byte
    from the last distance. -/
inductive Kind where
  | literal | copy | repeated | short
  deriving Repr, DecidableEq

/-- The state behind a token. -/
def next (s : Fin 12) : Kind → Fin 12
  | .literal => if s < 4 then 0 else if s < 10 then s-3 else s-6
  | .copy => if s < 7 then 7 else 10
  | .repeated => if s < 7 then 8 else 11
  | .short => if s < 7 then 9 else 11

def walk (s : Fin 12) (ks : List Kind) : Fin 12 := ks.foldl next s

theorem all_kinds {P : Kind → Prop} : (∀ k, P k) ↔
    P .literal ∧ P .copy ∧ P .repeated ∧ P .short :=
  ⟨fun all => ⟨all _,all _,all _,all _⟩,fun ⟨a,b,c,d⟩ k => by cases k <;> assumption⟩

instance (P : Kind → Prop) [DecidablePred P] : Decidable (∀ k, P k) :=
  decidable_of_iff' _ all_kinds

/-- **Three tokens hide the start** unless the first one is a short repeat. -/
theorem sync_three : ∀ first, first ≠ .short → ∀ k l s t,
    walk s [first,k,l] = walk t [first,k,l] := by
  decide +kernel

/-- **Four tokens always hide the start.** -/
theorem sync_four : ∀ first k l m s t, walk s [first,k,l,m] = walk t [first,k,l,m] := by
  decide +kernel

/-- Two tokens are enough unless both are literals or the first one is a short repeat in
    front of a literal. -/
theorem sync_two : ∀ first k, (first = .literal → k ≠ .literal) →
    (first = .short → k ≠ .literal) → ∀ s t, walk s [first,k] = walk t [first,k] := by
  decide +kernel

/-- Two literals are not enough, and three tokens are not enough behind a short repeat. -/
theorem sync_sharp : walk 0 [.literal,.literal] ≠ walk 9 [.literal,.literal] ∧
    walk 0 [.short,.literal,.literal] ≠ walk 7 [.short,.literal,.literal] := by
  decide +kernel

/-- The state behind a segment does not depend on the state in front of it. -/
theorem walk_sync {ks : List Kind} (enough : 4 ≤ ks.length ∨
    3 ≤ ks.length ∧ ks.head? ≠ some .short) (s t : Fin 12) : walk s ks = walk t ks := by
  rcases enough with four | ⟨three,first⟩
  · obtain ⟨a,b,c,d,rest,rfl⟩ : ∃ a b c d rest, ks = a::b::c::d::rest := by
      match ks with
      | a::b::c::d::rest => exact ⟨a,b,c,d,rest,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] => simp at four
    have same := sync_four a b c d s t
    simp only [walk,List.foldl_cons,List.foldl_nil] at same ⊢
    rw [same]
  · obtain ⟨a,b,c,rest,rfl⟩ : ∃ a b c rest, ks = a::b::c::rest := by
      match ks with
      | a::b::c::rest => exact ⟨a,b,c,rest,rfl⟩
      | [] | [_] | [_,_] => simp at three
    have same := sync_three a (fun eq => first (by rw [eq];rfl)) b c s t
    simp only [walk,List.foldl_cons,List.foldl_nil] at same ⊢
    rw [same]

/-- A literal reads the byte at the last distance in the states from 7 on. Those are the
    states behind a copy of any kind. -/
theorem matched_iff : ∀ s k, 7 ≤ next s k ↔ k ≠ .literal := by
  decide +kernel

/-! ## The last four distances -/

/-- A token without its literal byte and its length. -/
inductive Move where
  | literal
  | copy (distance : Nat)
  | repeated (slot : Fin 4)
  | short
  deriving Repr, DecidableEq

def Move.kind : Move → Kind
  | .literal => .literal
  | .copy _ => .copy
  | .repeated _ => .repeated
  | .short => .short

variable {α β : Type}

/-- The last four distances, the most recent one first. -/
structure Recent (α : Type) where
  r0 : α
  r1 : α
  r2 : α
  r3 : α
  deriving Repr, DecidableEq

namespace Recent

def get (r : Recent α) : Fin 4 → α
  | 0 => r.r0
  | 1 => r.r1
  | 2 => r.r2
  | 3 => r.r3

def map (f : α → β) (r : Recent α) : Recent β := ⟨f r.r0,f r.r1,f r.r2,f r.r3⟩

/-- A new distance goes to the front, a repeated one moves there. `lit` says how a new
    distance appears in the alphabet. -/
def push (lit : Nat → α) (r : Recent α) : Move → Recent α
  | .copy d => ⟨lit d,r.r0,r.r1,r.r2⟩
  | .repeated 1 => ⟨r.r1,r.r0,r.r2,r.r3⟩
  | .repeated 2 => ⟨r.r2,r.r0,r.r1,r.r3⟩
  | .repeated 3 => ⟨r.r3,r.r0,r.r1,r.r2⟩
  | .literal | .repeated 0 | .short => r

/-- The distance that a token repeats. -/
def reuse (r : Recent α) : Move → Option α
  | .repeated i => some (r.get i)
  | .short => some r.r0
  | .literal | .copy _ => none

/-- The distance whose byte is part of the context of a token. -/
def peek (s : Fin 12) (r : Recent α) : Move → Option α
  | .literal => if 7 ≤ s then some r.r0 else none
  | _ => none

end Recent

/-- Every token with the distance that it repeats and the one that its context reads. -/
def reads (lit : Nat → α) (s : Fin 12) (r : Recent α) :
    List Move → List (Option α × Option α)
  | [] => []
  | m::ms => (r.reuse m,r.peek s m) :: reads lit (next s m.kind) (r.push lit m) ms

/-- Distances from before the segment stand for themselves. -/
inductive Origin where
  | old (slot : Fin 4)
  | new (distance : Nat)
  deriving Repr, DecidableEq

def Origin.value (r : Recent Nat) : Origin → Nat
  | .old i => r.get i
  | .new d => d

/-- The four distances in front of a segment that nobody knows yet. -/
def unknown : Recent Origin := ⟨.old 0,.old 1,.old 2,.old 3⟩

theorem get_map (f : α → β) (r : Recent α) (i : Fin 4) : (r.map f).get i = f (r.get i) := by
  match i with
  | 0 | 1 | 2 | 3 => rfl

theorem push_map (f : α → β) (lit : Nat → α) (r : Recent α) (m : Move) :
    (r.map f).push (f ∘ lit) m = (r.push lit m).map f := by
  match m with
  | .literal | .copy _ | .short => rfl
  | .repeated 0 | .repeated 1 | .repeated 2 | .repeated 3 => rfl

/-- **Distances can be traced without knowing them.** What the tokens read from the true
    distances is the symbolic result with every old slot replaced by its distance. -/
theorem reads_trace (r : Recent Nat) (s : Fin 12) (ms : List Move) :
    reads id s r ms = (reads .new s unknown ms).map fun x =>
      (x.1.map (Origin.value r),x.2.map (Origin.value r)) := by
  have start : r = unknown.map (Origin.value r) := rfl
  conv => lhs;rw [start]
  generalize unknown = u
  induction ms generalizing s u with
  | nil => rfl
  | cons m ms ih =>
    have lit : (id : Nat → Nat) = Origin.value r ∘ Origin.new := rfl
    rw [reads,reads,List.map_cons]
    conv => lhs;arg 2;rw [lit,push_map,← lit]
    rw [ih]
    congr 1
    refine Prod.ext ?_ ?_
    · cases m with
      | literal | copy | short => rfl
      | repeated i => exact congrArg some (get_map ..)
    · cases m with
      | literal =>
        simp only [Recent.peek]
        split <;> rfl
      | copy | short | repeated => rfl

def Origin.isOld : Origin → Bool
  | .old _ => true
  | .new _ => false

/-- **Only the first token can depend on earlier distances.** Let no token of a segment
    repeat a distance from before the segment. Then every token behind the first one reads
    distances that were set inside the segment. -/
theorem first_only (s : Fin 12) (ms : List Move)
    (own : ∀ x ∈ reads .new s unknown ms, ∀ o, x.1 = some o → o.isOld = false) :
    ∀ x ∈ (reads .new s unknown ms).tail, ∀ o, x.2 = some o → o.isOld = false := by
  have later : ∀ (ms : List Move) (s : Fin 12) (r : Recent Origin),
      (7 ≤ s → r.r0.isOld = false) →
      (∀ x ∈ reads .new s r ms, ∀ o, x.1 = some o → o.isOld = false) →
      ∀ x ∈ reads .new s r ms, ∀ o, x.2 = some o → o.isOld = false := by
    intro ms
    induction ms with
    | nil => intro s r _ _ x mem;contradiction
    | cons m ms ih =>
      intro s r front own x mem o eq
      rw [reads] at own mem
      rcases List.mem_cons.mp mem with rfl | rest
      · cases m with
        | literal =>
          simp only [Recent.peek] at eq
          split at eq
          next ge => cases eq;exact front ge
          next => contradiction
        | copy | short | repeated => contradiction
      · refine ih (next s m.kind) (r.push .new m) (fun ge => ?_)
          (fun x mem => own x (List.mem_cons_of_mem _ mem)) x rest o eq
        have reuse := own _ List.mem_cons_self
        cases m with
        | literal => exact absurd rfl ((matched_iff s .literal).mp ge)
        | copy => rfl
        | short => exact reuse _ rfl
        | repeated i =>
          have := reuse _ rfl
          match i with
          | 0 | 1 | 2 | 3 => exact this
  cases ms with
  | nil => intro x mem;contradiction
  | cons m ms =>
    rw [reads,List.tail_cons]
    rw [reads] at own
    refine later ms _ _ (fun ge => ?_) fun x mem => own x (List.mem_cons_of_mem _ mem)
    have reuse := own _ List.mem_cons_self
    cases m with
    | literal => exact absurd rfl ((matched_iff s .literal).mp ge)
    | copy => rfl
    | short => exact reuse _ rfl
    | repeated i =>
      have := reuse _ rfl
      match i with
      | 0 | 1 | 2 | 3 => exact this

/-- The same statement about true distances: two histories give the same reads behind the
    first token. -/
theorem rest_same (s : Fin 12) (ms : List Move) (r r' : Recent Nat)
    (own : ∀ x ∈ reads .new s unknown ms, ∀ o, x.1 = some o → o.isOld = false) :
    (reads id s r ms).tail = (reads id s r' ms).tail := by
  have fresh := first_only s ms own
  rw [reads_trace r,reads_trace r',← List.map_tail,← List.map_tail]
  refine List.map_congr_left fun x mem => ?_
  have same (o : Option Origin) (new : ∀ y, o = some y → y.isOld = false) :
      o.map (Origin.value r) = o.map (Origin.value r') := by
    cases o with
    | none => rfl
    | some y =>
      cases y with
      | old => exact absurd (new _ rfl) (by simp [Origin.isOld])
      | new => rfl
  exact Prod.ext (same _ (own x (List.mem_of_mem_tail mem))) (same _ (fresh x mem))

end RCompress.LZMA
