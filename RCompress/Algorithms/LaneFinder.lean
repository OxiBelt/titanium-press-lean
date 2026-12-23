import RCompress.Algorithms.TreeFinder
import RCompress.Algorithms.ClassSplit

/-!
One tree per class of positions, and finders that start in several places.

The positions of the input fall into classes, for example by a hash of the next four
bytes. Every class has its own tree. Workers may divide the classes among each other,
and lanes may divide the input. A lane starts with empty trees one window in front of
its first position and drops the reports of the positions before that. All positions
get the matches of the one serial finder.
-/
namespace RCompress.TreeFinder
open ClassSplit

variable {C G : Type} [DecidableEq C] [DecidableEq G] {F : Finder} {kind : Nat → C}
  {D s a p n N : Nat} {sched : List Nat} {o : List (Nat × Nat)}

/-- The trees of all classes under a window of D bytes. -/
def forest (F : Finder) (kind : Nat → C) (D : Nat) :
    Machine Nat C Tree (List (Nat × Nat)) where
  kind := kind
  start := .nil
  step t p := F.insert (p-D) p t
  report t p := F.matchesIn (p-D) p t

/-- The positions in front of p that share its class. -/
def before (kind : Nat → C) (p : Nat) : List Nat :=
  (List.range p).filter fun q => decide (kind q = kind p)

/-- The matches that the serial finder reports at position p. -/
def answer (F : Finder) (kind : Nat → C) (D p : Nat) : List (Nat × Nat) :=
  F.found D 0 p (before kind p)

theorem before_up (kind : Nat → C) (p : Nat) :
    (before kind p).Pairwise (· < ·) ∧ ∀ q ∈ before kind p, q < p :=
  ⟨List.pairwise_lt_range.filter _,fun _ mem => List.mem_range.mp (List.mem_filter.mp mem).1⟩

/-- Increasing lists with the same members are equal. -/
theorem same_members {xs ys : List Nat} (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (same : ∀ q, q ∈ xs ↔ q ∈ ys) : xs = ys := by
  have nx : xs.Nodup := hx.imp Nat.ne_of_lt
  have ny : ys.Nodup := hy.imp Nat.ne_of_lt
  exact ((List.perm_ext_iff_of_nodup nx ny).mpr same).eq_of_pairwise
    (le := (· < ·)) (fun a b _ _ ab ba => absurd ab (Nat.lt_asymm ba)) hx hy

/-- **Reports of a finder that starts at s.** It processes the positions s, …, s+n-1 in any
    order that keeps the order inside every class. -/
theorem forest_log (same : ∀ c, (forest F kind D).part c sched =
      (forest F kind D).part c (List.range' s n)) :
    (forest F kind D).log (fun _ => .nil) sched =
      sched.map fun p => (p,F.found D s p (before kind p)) := by
  have each : ∀ x ∈ (forest F kind D).log (fun _ => .nil) sched,
      x = (x.1,F.found D s x.1 (before kind x.1)) := by
    intro x mem
    obtain ⟨front,rest,eq,out⟩ := log_split same mem
    refine Prod.ext rfl ?_
    rw [out]
    have up : (front++x.1::rest).Pairwise (· < ·) := by
      rw [← eq]
      exact (List.pairwise_lt_range' (step := 1)).filter _
    have whole : ∀ q, q ∈ front++x.1::rest ↔
        (s ≤ q ∧ q < s+n) ∧ kind q = kind x.1 := fun q => by
      rw [← eq,Machine.part,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
      rfl
    rw [List.pairwise_append,List.pairwise_cons] at up
    have here := (whole x.1).mp (List.mem_append_right _ List.mem_cons_self)
    have list : front = (before kind x.1).filter fun q => decide (s ≤ q) := by
      refine same_members up.1 ((before_up kind x.1).1.filter _) fun q => ?_
      rw [List.mem_filter,before,List.mem_filter,List.mem_range,decide_eq_true_eq,
        decide_eq_true_eq]
      constructor
      · intro mem
        have := (whole q).mp (List.mem_append_left _ mem)
        exact ⟨⟨up.2.2 q mem x.1 List.mem_cons_self,this.2⟩,this.1.1⟩
      · rintro ⟨⟨lt,own⟩,ge⟩
        have mem := (whole q).mpr ⟨⟨ge,by omega⟩,own⟩
        rcases List.mem_append.mp mem with m | m
        · exact m
        · rcases List.mem_cons.mp m with rfl | m
          · omega
          · have := up.2.1.1 q m
            omega
    rw [list]
    rfl
  have items := log_items (M := forest F kind D) (st := fun _ => .nil) (ps := sched)
  conv => rhs;rw [← items]
  rw [List.map_map]
  exact (List.map_id _).symm.trans (List.map_congr_left each)

/-- The serial finder over the whole input reports `answer` at every position. -/
theorem serial_log : (forest F kind D).log (fun _ => .nil) (List.range N) =
    (List.range N).map fun p => (p,answer F kind D p) :=
  forest_log (s := 0) (n := N) fun c => by rw [List.range_eq_range']

/-- **Lanes and workers together.** A lane starts with empty trees at s and is responsible
    for the positions from a on, at least one window later. Its workers may divide the
    classes in any way. Every position of the lane gets the matches of the serial
    finder. -/
theorem lane_log (worker : C → G) (start : s ≤ a-D)
    (same : ∀ g, sched.filter (fun p => decide (worker (kind p) = g)) =
      (List.range' s n).filter fun p => decide (worker (kind p) = g))
    (mem : p ∈ sched) (own : a ≤ p) :
    (p,o) ∈ (forest F kind D).log (fun _ => .nil) sched ↔ o = answer F kind D p := by
  have inner (c : C) (qs : List Nat) : (forest F kind D).part c qs =
      (forest F kind D).part c (qs.filter fun p => decide (worker (kind p) = worker c)) := by
    rw [Machine.part,Machine.part,List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    by_cases own : (forest F kind D).kind p = c
    · subst own
      simp [forest]
    · simp [own]
  rw [forest_log (s := s) (n := n) fun c => by rw [inner c sched,same,← inner c],List.mem_map]
  have eq : F.found D s p (before kind p) = answer F kind D p :=
    lane_start (before_up kind p).1 (before_up kind p).2 (by omega)
  constructor
  · rintro ⟨q,_,pair⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact eq
  · rintro rfl
    exact ⟨p,mem,by rw [eq]⟩

/-- **Units chosen after the search.** A finder that starts with empty trees at u reports at
    p what is left of the serial matches when the distances that reach before u go. -/
theorem unit_answer {u : Nat} (le : u ≤ p) : F.found D u p (before kind p) =
    (answer F kind D p).takeWhile fun x => decide (x.2 ≤ p-u) := by
  have up := before_up kind p
  rw [late_cut (s := 0) up.1 up.2 (Nat.le_refl D) (Nat.zero_le u) le,answer]
  have inside : ∀ x ∈ F.found D 0 p (before kind p), x.2 ≤ D := by
    rw [found_prefix up.1 up.2 (Nat.zero_le p)]
    intro x mem
    have := List.all_eq_true.mp List.all_takeWhile x mem
    simp only [decide_eq_true_eq] at this
    omega
  revert inside
  generalize F.found D 0 p (before kind p) = xs
  intro inside
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have near := inside x List.mem_cons_self
    have same : decide (x.2 ≤ min D (p-u)) = decide (x.2 ≤ p-u) := by
      rw [decide_eq_decide]
      omega
    rw [List.takeWhile_cons,List.takeWhile_cons,same,
      ih fun y mem => inside y (List.mem_cons_of_mem _ mem)]

end RCompress.TreeFinder
