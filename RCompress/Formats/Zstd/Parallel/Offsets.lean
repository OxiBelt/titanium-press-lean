import RCompress.Core.TreeScan
import RCompress.Formats.Zstd.Repeat

/-!
Repeat offsets behind an unknown start.

RFC 8878 §3.1.1.5 keeps three recent offsets. A worker that starts in the middle of a
frame does not know them. Every offset that it meets is a constant or one of the three
unknown offsets minus a constant. Three such expressions and three lower bounds say
what a whole group does to the offsets, and for which offsets it fails.

This form is canonical: two groups with the same behaviour have the same data. The
combination of neighbouring groups is therefore associative, and any prefix scan finds
the offsets in front of every group.
-/
namespace RCompress.Zstd.Parallel

/-- An offset of a group: a constant, or an offset in front of the group minus a constant. -/
inductive Origin where
  | known (offset : Nat)
  | first (less : Nat)
  | second (less : Nat)
  | third (less : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Origin

/-- The offset when the three offsets in front of the group are r. -/
def value (r : Repeats) : Origin → Nat
  | known d => d
  | first m => r.first-m
  | second m => r.second-m
  | third m => r.third-m

/-- The expression minus m. -/
def less (m : Nat) : Origin → Origin
  | known d => known (d-m)
  | first k => first (k+m)
  | second k => second (k+m)
  | third k => third (k+m)

theorem value_less (r : Repeats) (m : Nat) (x : Origin) :
    (x.less m).value r = x.value r-m := by
  cases x <;> simp only [less,value] <;> omega

@[simp] theorem less_zero (x : Origin) : x.less 0 = x := by cases x <;> rfl

end Origin

/-- What a group does to the three offsets. It fails for offsets below `least`. A bound
    of zero asks for nothing. -/
structure Effect where
  first : Origin
  second : Origin
  third : Origin
  least : Repeats
  deriving Repr, DecidableEq, Inhabited

/-- Componentwise order. -/
def Covers (r least : Repeats) : Prop :=
  least.first ≤ r.first ∧ least.second ≤ r.second ∧ least.third ≤ r.third

instance (r least : Repeats) : Decidable (Covers r least) := by
  unfold Covers
  infer_instance

def nothing : Repeats := ⟨0,0,0⟩

@[simp] theorem covers_nothing (r : Repeats) : Covers r nothing := by simp [Covers,nothing]

namespace Effect

variable {r s : Repeats} {a b c : Effect}

/-- The offsets behind the group, or nothing when the group fails. -/
def apply (e : Effect) (r : Repeats) : Option Repeats :=
  if Covers r e.least then some ⟨e.first.value r,e.second.value r,e.third.value r⟩ else none

theorem apply_iff : a.apply r = some s ↔
    Covers r a.least ∧ s = ⟨a.first.value r,a.second.value r,a.third.value r⟩ := by
  unfold apply
  split <;> simp_all [eq_comm]

/-- The group without sequences. -/
def unit : Effect := ⟨.first 0,.second 0,.third 0,nothing⟩

@[simp] theorem apply_unit (r : Repeats) : unit.apply r = some r := by
  simp [apply,unit,Origin.value]

/-- An offset of the second group in terms of the offsets in front of the first one. -/
def through (a : Effect) : Origin → Origin
  | .known d => .known d
  | .first m => a.first.less m
  | .second m => a.second.less m
  | .third m => a.third.less m

theorem value_through (a : Effect) (r : Repeats) (x : Origin) :
    (a.through x).value r = x.value ⟨a.first.value r,a.second.value r,a.third.value r⟩ := by
  cases x <;> simp only [through,Origin.value_less] <;> rfl

/-- Bounds on the offsets in front of the group that make an offset at least n. A constant
    is large enough, or the group fails for all offsets. -/
def demand (n : Nat) : Origin → Option Repeats
  | .known d => if n ≤ d then some nothing else none
  | .first m => some ⟨if n = 0 then 0 else n+m,0,0⟩
  | .second m => some ⟨0,if n = 0 then 0 else n+m,0⟩
  | .third m => some ⟨0,0,if n = 0 then 0 else n+m⟩

@[simp] theorem demand_zero (x : Origin) : demand 0 x = some nothing := by
  cases x <;> simp [demand,nothing]

/-- Two bounds at once. -/
def both (a b : Repeats) : Repeats :=
  ⟨max a.first b.first,max a.second b.second,max a.third b.third⟩

@[simp] theorem covers_both {a b : Repeats} : Covers r (both a b) ↔ Covers r a ∧ Covers r b := by
  simp only [Covers,both]
  omega

theorem demand_iff {n : Nat} {x : Origin} :
    n ≤ x.value r ↔ ∃ l, demand n x = some l ∧ Covers r l := by
  cases x with
  | known d =>
    simp only [demand,Origin.value]
    split <;> simp_all
  | _ m =>
    simp only [demand,Origin.value,Option.some.injEq,exists_eq_left',Covers]
    split <;> simp_all <;> omega

/-- First a, then b. The result fails for all offsets when it is `none`. -/
def compose (a b : Effect) : Option Effect := do
  let x ← demand b.least.first a.first
  let y ← demand b.least.second a.second
  let z ← demand b.least.third a.third
  return ⟨a.through b.first,a.through b.second,a.through b.third,
    both a.least (both x (both y z))⟩

/-- **The form is closed under composition.** The combined group does what the two groups
    do in turn, failures included. -/
theorem compose_apply (a b : Effect) (r : Repeats) :
    (a.compose b).bind (·.apply r) = (a.apply r).bind b.apply := by
  apply Option.ext
  intro s
  simp only [Option.bind_eq_some_iff,apply_iff]
  constructor
  · rintro ⟨e,made,ok,rfl⟩
    obtain ⟨x,hx,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨y,hy,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨z,hz,made⟩ := Option.bind_eq_some_iff.mp made
    cases made
    simp only [covers_both] at ok
    refine ⟨_,⟨ok.1,rfl⟩,⟨demand_iff.mpr ⟨_,hx,ok.2.1⟩,demand_iff.mpr ⟨_,hy,ok.2.2.1⟩,
      demand_iff.mpr ⟨_,hz,ok.2.2.2⟩⟩,?_⟩
    simp only [value_through]
  · rintro ⟨_,⟨ok,rfl⟩,⟨one,two,three⟩,rfl⟩
    obtain ⟨x,hx,cx⟩ := demand_iff.mp one
    obtain ⟨y,hy,cy⟩ := demand_iff.mp two
    obtain ⟨z,hz,cz⟩ := demand_iff.mp three
    refine ⟨_,by rw [compose,hx,hy,hz];rfl,?_,?_⟩
    · simp only [covers_both]
      exact ⟨ok,cx,cy,cz⟩
    · simp only [value_through]

end Effect

/-! ## The form is canonical -/

/-- A group, or a group that fails whatever the offsets in front of it are. -/
abbrev Fate := Option Effect

namespace Fate

/-- The offsets behind a group. `none` marks a failure at this place or before it. -/
def act (m : Fate) (x : Option Repeats) : Option Repeats := m.bind fun e => x.bind e.apply

@[simp] theorem act_none (m : Fate) : m.act none = none := by cases m <;> rfl

theorem act_some (m : Fate) (r : Repeats) : m.act (some r) = m.bind (·.apply r) := rfl

def mul (a b : Fate) : Fate := a.bind fun x => b.bind fun y => x.compose y

/-- The action law of a scan. -/
theorem act_mul (a b : Fate) (x : Option Repeats) : (mul a b).act x = b.act (a.act x) := by
  cases x with
  | none => simp
  | some r =>
    cases a with
    | none => simp [mul,act]
    | some a =>
      cases b with
      | none => rfl
      | some b => exact Effect.compose_apply a b r

/-- The constant of an expression. -/
private def weight : Origin → Nat
  | .known d => d
  | .first d => d
  | .second d => d
  | .third d => d

private theorem origin_ext {x y : Origin} {big : Nat} (hx : 2*weight x < big)
    (hy : 2*weight y < big) (same : x.value ⟨big,2*big,3*big⟩ = y.value ⟨big,2*big,3*big⟩) :
    x = y := by
  cases x <;> cases y <;>
    simp only [Origin.value,weight,Origin.known.injEq,Origin.first.injEq,Origin.second.injEq,
      Origin.third.injEq,reduceCtorEq] at * <;> omega

/-- **The form is canonical.** Groups with the same behaviour have the same data. -/
theorem ext {m k : Fate} (same : ∀ r, m.act (some r) = k.act (some r)) : m = k := by
  have large (e : Effect) (r : Repeats) (ok : Covers r e.least) : act (some e) (some r) =
      some ⟨e.first.value r,e.second.value r,e.third.value r⟩ := Effect.apply_iff.mpr ⟨ok,rfl⟩
  cases m with
  | none =>
    cases k with
    | none => rfl
    | some e => simpa [act] using (same e.least).trans (large e e.least (by simp [Covers]))
  | some e =>
    cases k with
    | none => simpa [act] using (large e e.least (by simp [Covers])).symm.trans (same e.least)
    | some f =>
      have domain (r : Repeats) : Covers r e.least ↔ Covers r f.least := by
        have eq := same r
        simp only [act_some,Option.bind_some,Effect.apply] at eq
        split at eq <;> split at eq <;> simp_all
      have least : e.least = f.least := by
        have a := (domain e.least).mp (by simp [Covers])
        have b := (domain f.least).mpr (by simp [Covers])
        obtain ⟨x,y,z,⟨p,q,s⟩⟩ := e
        obtain ⟨x',y',z',⟨p',q',s'⟩⟩ := f
        simp only [Covers,Repeats.mk.injEq] at a b ⊢
        omega
      let big := 2*(weight e.first+weight e.second+weight e.third+weight f.first+
        weight f.second+weight f.third+e.least.first+e.least.second+e.least.third)+1
      have ok : Covers ⟨big,2*big,3*big⟩ e.least := by
        simp only [Covers,big]
        omega
      have value := same ⟨big,2*big,3*big⟩
      rw [large e _ ok,large f _ ((domain _).mp ok),Option.some.injEq,Repeats.mk.injEq] at value
      have one : e.first = f.first :=
        origin_ext (by simp only [big];omega) (by simp only [big];omega) value.1
      have two : e.second = f.second :=
        origin_ext (by simp only [big];omega) (by simp only [big];omega) value.2.1
      have three : e.third = f.third :=
        origin_ext (by simp only [big];omega) (by simp only [big];omega) value.2.2
      obtain ⟨x,y,z,l⟩ := e
      obtain ⟨x',y',z',l'⟩ := f
      simp_all

/-- **Composition is associative.** -/
theorem mul_assoc (a b c : Fate) : mul (mul a b) c = mul a (mul b c) :=
  ext fun r => by simp only [act_mul]

@[simp] theorem unit_mul (a : Fate) : mul (some .unit) a = a :=
  ext fun r => by
    rw [act_mul]
    exact congrArg a.act (Effect.apply_unit r)

@[simp] theorem mul_unit (a : Fate) : mul a (some .unit) = a :=
  ext fun r => by
    rw [act_mul]
    cases a.act (some r) <;> simp [act]

/-! ## One sequence -/

/-- The effect of one sequence with its literal length and offset value. -/
def single (literals value : Nat) : Fate :=
  if value = 0 then none
  else if 3 < value then some ⟨.known (value-3),.first 0,.second 0,nothing⟩
  else
    let slot := if literals = 0 then value+1 else value
    if slot = 1 then some .unit
    else if slot = 2 then some ⟨.second 0,.first 0,.third 0,nothing⟩
    else if slot = 3 then some ⟨.third 0,.first 0,.second 0,nothing⟩
    else some ⟨.first 1,.first 0,.second 0,⟨2,0,0⟩⟩

/-- One sequence does what the RFC says, for all offsets in front of it. -/
theorem single_resolve (r : Repeats) (literals value : Nat) :
    (single literals value).act (some r) = resolve r literals value := by
  unfold single resolve
  split
  · rfl
  split
  · simp [act,Effect.apply,Origin.value]
  dsimp only
  generalize (if literals = 0 then value+1 else value) = slot
  split
  · simp [act]
  split
  · simp [act,Effect.apply,Origin.value]
  split
  · simp [act,Effect.apply,Origin.value]
  · simp only [act_some,Option.bind_some,Effect.apply,Covers,Origin.value]
    by_cases ok : r.first > 1
    · rw [ite_eq_left ok,ite_eq_left (by simp;omega)]
      rfl
    · rw [ite_eq_right ok,ite_eq_right (by simp;omega)]

/-- The step that a worker takes: the sequence behind an effect that it already has. -/
def step (e : Effect) (literals value : Nat) : Fate :=
  if value = 0 then none
  else if 3 < value then some {e with
    first := .known (value-3), second := e.first, third := e.second}
  else
    let slot := if literals = 0 then value+1 else value
    if slot = 1 then some e
    else if slot = 2 then some {e with first := e.second, second := e.first}
    else if slot = 3 then some {e with first := e.third, second := e.first, third := e.second}
    else (Effect.demand 2 e.first).map fun l =>
      ⟨e.first.less 1,e.first,e.second,Effect.both e.least l⟩

/-- The step is the composition with one sequence. -/
theorem step_mul (e : Effect) (literals value : Nat) :
    step e literals value = mul (some e) (single literals value) := by
  have keep (x y z : Origin) : e.compose ⟨x,y,z,nothing⟩ =
      some ⟨e.through x,e.through y,e.through z,e.least⟩ := by
    simp [Effect.compose,nothing,Effect.both]
  unfold step single mul
  by_cases zero : value = 0
  · simp [zero]
  by_cases far : 3 < value
  · simp [zero,far,keep,Effect.through]
  simp only [zero,far,↓reduceIte]
  generalize (if literals = 0 then value+1 else value) = slot
  by_cases one : slot = 1
  · simp [one,Effect.unit,keep,Effect.through]
  by_cases two : slot = 2
  · simp [two,keep,Effect.through]
  by_cases three : slot = 3
  · simp [three,keep,Effect.through]
  simp only [one,two,three,↓reduceIte,Option.bind_some,Effect.compose,Effect.demand_zero]
  cases Effect.demand 2 e.first <;> simp [Effect.through,Effect.both,nothing]

/-- The step acts like the sequence behind the effect. -/
theorem step_act (e : Effect) (literals value : Nat) (r : Repeats) :
    act (step e literals value) (some r) =
      (e.apply r).bind fun s => resolve s literals value := by
  rw [step_mul,act_mul,act_some,Option.bind_some]
  cases e.apply r with
  | none => simp
  | some s => exact single_resolve s literals value

/-- What an expression subtracts from an offset in front of the group. -/
def drop : Origin → Nat
  | .known _ => 0
  | .first m => m
  | .second m => m
  | .third m => m

theorem drop_known (d : Nat) : drop (.known d) = 0 := rfl

theorem drop_less (x : Origin) (m : Nat) : drop (x.less m) ≤ drop x+m := by
  cases x <;> simp [drop,Origin.less]

theorem demand_small {n : Nat} {x : Origin} {l : Repeats} (got : Effect.demand n x = some l) :
    l.first ≤ n+drop x ∧ l.second ≤ n+drop x ∧ l.third ≤ n+drop x := by
  cases x with
  | known d =>
    rw [Effect.demand] at got
    split at got
    · cases got
      simp [nothing]
    · contradiction
  | _ m =>
    cases got
    simp only [drop]
    split <;> omega

/-- No number beside a constant offset is larger than n+1. -/
def Small (n : Nat) (e : Effect) : Prop :=
  (drop e.first ≤ n ∧ drop e.second ≤ n ∧ drop e.third ≤ n) ∧
    e.least.first ≤ n+1 ∧ e.least.second ≤ n+1 ∧ e.least.third ≤ n+1

instance (n : Nat) (e : Effect) : Decidable (Small n e) := by
  unfold Small
  infer_instance

theorem small_unit : Small 0 .unit := by simp [Small,drop,Effect.unit,nothing]

/-- **Small numbers.** Behind n sequences no expression subtracts more than n, and no bound
    exceeds n+1. The effect of a group fits in a few machine words. -/
theorem step_small {e f : Effect} {n l v : Nat} (small : Small n e)
    (got : step e l v = some f) : Small (n+1) f := by
  obtain ⟨⟨a,b,d⟩,x,y,z⟩ := small
  unfold step at got
  split at got
  · contradiction
  split at got
  · cases got
    simp only [Small,drop_known]
    omega
  dsimp only at got
  generalize (if l = 0 then v+1 else v) = slot at got
  split at got
  · cases got
    simp only [Small]
    omega
  split at got
  · cases got
    simp only [Small]
    omega
  split at got
  · cases got
    simp only [Small]
    omega
  obtain ⟨need,ok,rfl⟩ := Option.map_eq_some_iff.mp got
  have fresh := demand_small ok
  have less := drop_less e.first 1
  simp only [Small,Effect.both]
  omega

end Fate

/-! ## All groups -/

open TreeScan in
/-- **Any scan gives the serial offsets.** `t` is a bracketing of the groups. The offsets in
    front of every group are those of the serial run. -/
theorem scan_offsets (t : Bracket Fate) (r : Repeats) :
    t.scan Fate.mul Fate.act (some r) = states Fate.act (some r) t.leaves :=
  scan_states Fate.act_mul t (some r)

open TreeScan in
/-- The effect of all groups together does not depend on the bracketing. -/
theorem fold_offsets (t : Bracket Fate) :
    t.fold Fate.mul = t.leaves.foldl Fate.mul (some .unit) :=
  fold_leaves Fate.mul_assoc Fate.unit_mul t

end RCompress.Zstd.Parallel
