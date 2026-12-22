import Init

/-!
Prefix scans over any binary bracketing.

Consecutive steps act on a state. `mul` combines two neighbouring steps into one
before the state is known. The up sweep combines the steps of every subtree. The
down sweep hands every step the state in front of it. For any tree the result is
the list of states that a serial run visits. Only the action law is needed for
that. Associativity and the unit make the combined step itself independent of
the tree. The module counts levels and nothing else.
-/
namespace RCompress.TreeScan

/-- Consecutive steps and the order in which they are combined. -/
inductive Bracket (M : Type) where
  | leaf (step : M)
  | node (left right : Bracket M)
  deriving Repr

namespace Bracket

variable {M X : Type}

def leaves : Bracket M → List M
  | leaf a => [a]
  | node l r => l.leaves ++ r.leaves

/-- Longest chain of dependent combinations. -/
def depth : Bracket M → Nat
  | leaf _ => 0
  | node l r => max l.depth r.depth + 1

/-- Up sweep. -/
def fold (mul : M → M → M) : Bracket M → M
  | leaf a => a
  | node l r => mul (l.fold mul) (r.fold mul)

/-- Down sweep. The two subtrees of a node do not wait for each other. -/
def scan (mul : M → M → M) (run : M → X → X) (x : X) : Bracket M → List X
  | leaf _ => [x]
  | node l r => l.scan mul run x ++ r.scan mul run (run (l.fold mul) x)

end Bracket

variable {M X : Type} {mul : M → M → M} {run : M → X → X} {one : M}

/-- The state in front of every step of a serial run. -/
def states (run : M → X → X) (x : X) : List M → List X
  | [] => []
  | a::as => x :: states run (run a x) as

/-- The state after a serial run. -/
def final (run : M → X → X) (x : X) (as : List M) : X := as.foldl (fun x a => run a x) x

@[simp] theorem states_length (x : X) (as : List M) : (states run x as).length = as.length := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => simp [states,ih]

theorem states_append (x : X) (as bs : List M) :
    states run x (as++bs) = states run x as ++ states run (final run x as) bs := by
  induction as generalizing x with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,states,ih];rfl

/-- The combined step of any tree is the serial run of its leaves. -/
theorem run_fold (law : ∀ a b x, run (mul a b) x = run b (run a x)) (t : Bracket M) (x : X) :
    run (t.fold mul) x = final run x t.leaves := by
  induction t generalizing x with
  | leaf => rfl
  | node l r lh rh =>
    rw [Bracket.fold,law,lh,rh,Bracket.leaves]
    exact (List.foldl_append ..).symm

/-- **Every tree yields the serial states.** -/
theorem scan_states (law : ∀ a b x, run (mul a b) x = run b (run a x)) (t : Bracket M) (x : X) :
    t.scan mul run x = states run x t.leaves := by
  induction t generalizing x with
  | leaf => rfl
  | node l r lh rh => rw [Bracket.scan,lh,rh,run_fold law,Bracket.leaves,states_append]

/-- With a unit and associativity every tree has the value of the serial fold. -/
theorem fold_leaves (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (unit : ∀ a, mul one a = a) (t : Bracket M) : t.fold mul = t.leaves.foldl mul one := by
  have pull (as : List M) (a b : M) : as.foldl mul (mul a b) = mul a (as.foldl mul b) := by
    induction as generalizing b with
    | nil => rfl
    | cons c as ih => rw [List.foldl_cons,List.foldl_cons,assoc,ih]
  have start (t : Bracket M) (a : M) : t.leaves.foldl mul a = mul a (t.fold mul) := by
    induction t generalizing a with
    | leaf => rfl
    | node l r lh rh =>
      rw [Bracket.leaves,List.foldl_append,lh,rh,assoc,Bracket.fold]
  rw [start,unit]

/-! ## A tree of logarithmic depth -/

/-- The least d with k ≤ 2 ^ d. -/
def levels (k : Nat) : Nat := if k ≤ 1 then 0 else (k-1).log2+1

theorem levels_le {k d : Nat} : levels k ≤ d ↔ k ≤ 2^d := by
  unfold levels
  split
  next small =>
    have : 0 < 2^d := Nat.two_pow_pos d
    omega
  next large =>
    rw [Nat.succ_le_iff,Nat.log2_lt (by omega)]
    omega

/-- Split the steps in halves. -/
def balance (a : M) (as : List M) : Bracket M :=
  match as with
  | [] => .leaf a
  | b::bs =>
    let half := (bs.length+2)/2
    match h : (a::b::bs).drop half with
    | [] => .leaf a
    | c::cs => .node (balance a ((b::bs).take (half-1))) (balance c cs)
termination_by as.length
decreasing_by
  · simp only [List.length_take,List.length_cons];omega
  · have := congrArg List.length h
    simp only [List.length_drop,List.length_cons] at this ⊢
    omega

theorem balance_leaves (a : M) (as : List M) : (balance a as).leaves = a::as := by
  fun_induction balance a as with
  | case1 => rfl
  | case2 a b bs half h =>
    have := congrArg List.length h
    simp only [half,List.length_drop,List.length_cons,List.length_nil] at this
    omega
  | case3 a b bs half c cs h ih1 ih2 =>
    rw [Bracket.leaves,ih1,ih2,← h]
    obtain ⟨m,eq⟩ : ∃ m, half = m+1 := ⟨half-1,by simp only [half];omega⟩
    rw [eq]
    simp

/-- No tree has fewer levels than the logarithm of its leaf count. -/
theorem depth_low (t : Bracket M) : levels t.leaves.length ≤ t.depth := by
  rw [levels_le]
  induction t with
  | leaf => simp [Bracket.leaves,Bracket.depth]
  | node l r lh rh =>
    rw [Bracket.leaves,Bracket.depth,List.length_append,Nat.pow_succ]
    have a := Nat.pow_le_pow_right (show 0 < 2 by omega) (Nat.le_max_left l.depth r.depth)
    have b := Nat.pow_le_pow_right (show 0 < 2 by omega) (Nat.le_max_right l.depth r.depth)
    omega

theorem balance_within (a : M) (as : List M) {d : Nat} (le : as.length+1 ≤ 2^d) :
    (balance a as).depth ≤ d := by
  fun_induction balance a as generalizing d with
  | case1 => exact Nat.zero_le _
  | case2 a b bs half h =>
    have := congrArg List.length h
    simp only [half,List.length_drop,List.length_cons,List.length_nil] at this
    omega
  | case3 a b bs half c cs h ih1 ih2 =>
    have right := congrArg List.length h
    simp only [half,List.length_drop,List.length_cons] at right le
    cases d with
    | zero => simp at le
    | succ d =>
      rw [Nat.pow_succ] at le
      have l := ih1 (d := d) (by
        simp only [half,List.length_take,List.length_cons];omega)
      have r := ih2 (d := d) (by omega)
      rw [Bracket.depth]
      omega

/-- The balanced tree attains that bound. -/
theorem balance_depth (a : M) (as : List M) :
    (balance a as).depth = levels (as.length+1) := by
  apply Nat.le_antisymm
  · exact balance_within a as (levels_le.mp (Nat.le_refl _))
  · have := depth_low (balance a as)
    rwa [balance_leaves,List.length_cons] at this

end RCompress.TreeScan
