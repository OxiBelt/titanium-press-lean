import Init

/-!
Dependent jobs on p equal workers.

A plan is a finite list of jobs with integer costs. A job may need the results
of other jobs. A schedule gives every job a start time. It is greedy when a
worker is idle only while every job that has not started waits for an unfinished
one. The order in which ready jobs are taken is free, so the bounds hold for
every queue discipline.

This is a cost model. Workers are equally fast, a started job runs to its end,
and handing out a job is free. Memory traffic and caches are not part of it.
-/
namespace RCompress.Workers

variable {J : Type} {p t since : Nat} {s : J → Nat}

/-- Jobs, their costs and the jobs whose results they need. -/
structure Plan (J : Type) where
  jobs : List J
  cost : J → Nat
  needs : J → List J
  /-- Needs point backwards in some numbering. -/
  rank : J → Nat
  closed : ∀ j ∈ jobs, ∀ i ∈ needs j, i ∈ jobs ∧ rank i < rank j

namespace Plan

variable (P : Plan J)

def work : Nat := (P.jobs.map P.cost).sum

/-- The first time at which the job no longer runs. -/
def finish (s : J → Nat) (j : J) : Nat := s j+P.cost j

/-- The number of jobs that run at time t. -/
def running (s : J → Nat) (t : Nat) : Nat :=
  P.jobs.countP fun j => decide (s j ≤ t ∧ t < P.finish s j)

/-- The time at which the last job ends. -/
def makespan (s : J → Nat) : Nat := (P.jobs.map (P.finish s)).foldr max 0

/-- Needs come first and at most p jobs run at a time. -/
structure Valid (p : Nat) (s : J → Nat) : Prop where
  order : ∀ j ∈ P.jobs, ∀ i ∈ P.needs j, P.finish s i ≤ s j
  room : ∀ t, P.running s t ≤ p

/-- While a worker is idle, every job that has not started waits for another one. -/
def Greedy (p : Nat) (s : J → Nat) : Prop :=
  ∀ j ∈ P.jobs, ∀ t < s j, P.running s t < p → ∃ i ∈ P.needs j, t < P.finish s i

/-- `level j` is at least the cost of every chain of needs that ends with j. Only
    jobs that are unfinished at time `since` count. -/
def Level (s : J → Nat) (since : Nat) (level : J → Nat) : Prop :=
  ∀ j ∈ P.jobs, since < P.finish s j → P.cost j ≤ level j ∧
    ∀ i ∈ P.needs j, since < P.finish s i → level i+P.cost j ≤ level j

/-- The part of the work that is left at time `since`. -/
def left (s : J → Nat) (since : Nat) : Nat :=
  (P.jobs.map fun j => min (P.cost j) (P.finish s j-since)).sum

/-! ## Counting time steps -/

/-- Job steps in the d time steps that follow `since`. -/
def spent (s : J → Nat) (since : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => spent s since d+P.running s (since+d)

/-- Time steps with an idle worker among the d steps that follow `since`. -/
def idle (p : Nat) (s : J → Nat) (since : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => idle p s since d+if P.running s (since+d) < p then 1 else 0

theorem idle_mono {d e : Nat} (le : d ≤ e) : P.idle p s since d ≤ P.idle p s since e := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [idle];omega

theorem idle_add (d e : Nat) : P.idle p s since (d+e) ≤ P.idle p s since d+e := by
  induction e with
  | zero => exact Nat.le_refl _
  | succ e ih =>
    rw [← Nat.add_assoc,idle]
    split <;> omega

/-- The last idle step carries the whole count. -/
theorem idle_last (d : Nat) : P.idle p s since d = 0 ∨
    ∃ k < d, P.running s (since+k) < p ∧ P.idle p s since d = P.idle p s since (k+1) := by
  induction d with
  | zero => exact .inl rfl
  | succ d ih =>
    by_cases now : P.running s (since+d) < p
    · exact .inr ⟨d,by omega,now,rfl⟩
    · have same : P.idle p s since (d+1) = P.idle p s since d := by
        rw [idle,ite_eq_right now,Nat.add_zero]
      rw [same]
      rcases ih with none | ⟨k,lt,free,eq⟩
      · exact .inl none
      · exact .inr ⟨k,by omega,free,eq⟩

/-- Every idle step before the end of a job is paid for by a chain of needs. -/
theorem idle_level {level : J → Nat} (greedy : P.Greedy p s) (lev : P.Level s since level)
    (j : J) (mem : j ∈ P.jobs) : P.idle p s since (P.finish s j-since) ≤ level j := by
  by_cases over : P.finish s j ≤ since
  · rw [Nat.sub_eq_zero_of_le over]
    exact Nat.zero_le _
  · obtain ⟨own,chain⟩ := lev j mem (by omega)
    have cut : P.finish s j-since ≤ (s j-since)+P.cost j := by unfold finish;omega
    have whole := Nat.le_trans (P.idle_mono (p := p) (s := s) (since := since) cut)
      (P.idle_add (p := p) (s := s) (since := since) _ _)
    rcases P.idle_last (p := p) (s := s) (since := since) (s j-since) with none | ⟨k,lt,free,eq⟩
    · omega
    · obtain ⟨i,need,open_⟩ := greedy j mem (since+k) (by omega) free
      obtain ⟨inside,_⟩ := P.closed j mem i need
      have before := idle_level greedy lev i inside
      have reach := P.idle_mono (p := p) (s := s) (since := since)
        (show k+1 ≤ P.finish s i-since by omega)
      have := chain i need (by omega)
      omega
termination_by P.rank j
decreasing_by exact (P.closed j mem i need).2

/-- A greedy schedule never pauses before its last job ends. -/
theorem alive (pos : 0 < p) (greedy : P.Greedy p s) (j : J) (mem : j ∈ P.jobs)
    (lt : t < P.finish s j) : 0 < P.running s t := by
  by_cases started : s j ≤ t
  · exact List.countP_pos_iff.mpr ⟨j,mem,by simpa using ⟨started,lt⟩⟩
  · by_cases full : p ≤ P.running s t
    · omega
    · obtain ⟨i,need,open_⟩ := greedy j mem t (by omega) (by omega)
      exact alive pos greedy i (P.closed j mem i need).1 open_
termination_by P.rank j
decreasing_by exact (P.closed j mem i need).2

/-- Every step has p busy workers, or at least one and an idle one. -/
theorem steps {d : Nat} (live : ∀ k < d, 0 < P.running s (since+k)) :
    p*d ≤ P.spent s since d+(p-1)*P.idle p s since d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have before := ih fun k lt => live k (by omega)
    have now := live d (by omega)
    rw [spent,idle,Nat.mul_succ]
    split
    · rw [Nat.mul_add,Nat.mul_one];omega
    · rw [Nat.add_zero];omega

/-- The steps that one job spends in an interval. -/
theorem spent_one (j : J) (d : Nat) :
    (List.range d).countP (fun k => decide (s j ≤ since+k ∧ since+k < P.finish s j)) =
      min (P.finish s j) (since+d)-max (s j) since := by
  induction d with
  | zero => simp;omega
  | succ d ih =>
    rw [List.range_succ,List.countP_append,List.countP_singleton,ih]
    unfold finish
    split
    next now => simp only [decide_eq_true_eq] at now;omega
    next no => simp only [decide_eq_true_eq] at no;omega

/-- One more time step adds the jobs that run in it. -/
theorem count_step (q : Nat → J → Bool) (d : Nat) (js : List J) :
    (js.map fun j => (List.range (d+1)).countP (q · j)).sum =
      (js.map fun j => (List.range d).countP (q · j)).sum+js.countP (q d) := by
  have one (j : J) : (List.range (d+1)).countP (q · j) =
      (List.range d).countP (q · j)+if q d j then 1 else 0 := by
    rw [List.range_succ,List.countP_append,List.countP_singleton]
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.countP_cons,one]
    omega

/-- Exchange the order of summation. -/
theorem spent_eq (since d : Nat) : P.spent s since d =
    (P.jobs.map fun j => min (P.finish s j) (since+d)-max (s j) since).sum := by
  simp only [← spent_one]
  induction d with
  | zero =>
    simp only [spent,List.range_zero,List.countP_nil]
    induction P.jobs with
    | nil => rfl
    | cons j js ih => rw [List.map_cons,List.sum_cons,← ih]
  | succ d ih =>
    rw [spent,ih,count_step (fun k j => decide (s j ≤ since+k ∧ since+k < P.finish s j))]
    rfl

theorem sum_le {f g : J → Nat} {js : List J} (le : ∀ j ∈ js, f j ≤ g j) :
    (js.map f).sum ≤ (js.map g).sum := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (le j List.mem_cons_self)
      (ih fun i mem => le i (List.mem_cons_of_mem _ mem))

/-! ## Bounds -/

/-- **Greedy bound.** From any time on, p workers need at most the work that is left
    plus p-1 times the longest chain of unfinished jobs. -/
theorem greedy_from {level : J → Nat} (pos : 0 < p) (greedy : P.Greedy p s)
    (lev : P.Level s since level) (j : J) (mem : j ∈ P.jobs) :
    p*(P.finish s j-since) ≤ P.left s since+(p-1)*level j := by
  have pay := P.steps (p := p) (s := s) (since := since) (d := P.finish s j-since)
    fun k lt => P.alive pos greedy j mem (by omega)
  have chain := Nat.mul_le_mul_left (p-1) (P.idle_level greedy lev j mem)
  have most : P.spent s since (P.finish s j-since) ≤ P.left s since := by
    rw [spent_eq]
    exact sum_le fun i _ => by unfold finish;omega
  omega

theorem makespan_le {b : Nat} : P.makespan s ≤ b ↔ ∀ j ∈ P.jobs, P.finish s j ≤ b := by
  unfold makespan
  induction P.jobs with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.foldr_cons,Nat.max_le,ih,List.forall_mem_cons]

theorem makespan_or : P.makespan s = 0 ∨ ∃ j ∈ P.jobs, P.makespan s = P.finish s j := by
  unfold makespan
  induction P.jobs with
  | nil => exact .inl rfl
  | cons j js ih =>
    rw [List.map_cons,List.foldr_cons]
    rcases Nat.le_total ((js.map (P.finish s)).foldr max 0) (P.finish s j) with le | le
    · exact .inr ⟨j,List.mem_cons_self,Nat.max_eq_left le⟩
    · rw [Nat.max_eq_right le]
      rcases ih with zero | ⟨i,mem,eq⟩
      · exact .inl zero
      · exact .inr ⟨i,List.mem_cons_of_mem _ mem,eq⟩

theorem left_work (since : Nat) : P.left s since ≤ P.work :=
  sum_le fun _ _ => Nat.min_le_left ..

/-- **Greedy list scheduling of dependent jobs.** `level` bounds every chain of
    unfinished needs and `top` bounds the levels. With `since` = 0 this is the
    time of the whole plan. -/
theorem greedy_makespan {level : J → Nat} {top : Nat} (pos : 0 < p) (greedy : P.Greedy p s)
    (lev : P.Level s since level) (most : ∀ j ∈ P.jobs, level j ≤ top) :
    p*(P.makespan s-since) ≤ P.left s since+(p-1)*top := by
  rcases P.makespan_or (s := s) with zero | ⟨j,mem,eq⟩
  · rw [zero,Nat.zero_sub]
    exact Nat.zero_le _
  · have bound := P.greedy_from pos greedy lev j mem
    have chain := Nat.mul_le_mul_left (p-1) (most j mem)
    rw [eq]
    omega

/-- No schedule beats the average load. -/
theorem work_law (ok : P.Valid p s) : P.work ≤ p*P.makespan s := by
  have most (d : Nat) : P.spent s 0 d ≤ p*d := by
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      have := ok.room (0+d)
      rw [spent,Nat.mul_succ]
      omega
  refine Nat.le_trans ?_ (most (P.makespan s))
  rw [spent_eq]
  refine sum_le fun j mem => ?_
  have := (P.makespan_le (s := s)).mp (Nat.le_refl _) j mem
  unfold finish at *
  omega

/-- No schedule beats a chain of needs, whatever the number of workers is. -/
theorem span_law {low : J → Nat} (ok : P.Valid p s)
    (chain : ∀ j ∈ P.jobs, low j ≤ P.cost j ∨ ∃ i ∈ P.needs j, low j ≤ low i+P.cost j)
    (j : J) (mem : j ∈ P.jobs) : low j ≤ P.finish s j := by
  rcases chain j mem with own | ⟨i,need,le⟩
  · unfold finish
    omega
  · have before := span_law ok chain i (P.closed j mem i need).1
    have := ok.order j mem i need
    unfold finish at *
    omega
termination_by P.rank j
decreasing_by exact (P.closed j mem i need).2

/-- Every job of the list needs the one in front of it. -/
def Linked : List J → Prop
  | [] => True
  | [_] => True
  | i::j::rest => i ∈ P.needs j ∧ Linked (j::rest)

/-- The jobs of a chain run one after another in every valid schedule. -/
theorem chain_law (ok : P.Valid p s) {path : List J} (inside : ∀ j ∈ path, j ∈ P.jobs)
    (linked : P.Linked path) : (path.map P.cost).sum ≤ P.makespan s := by
  have from_ (j : J) (rest : List J) (inside : ∀ i ∈ j::rest, i ∈ P.jobs)
      (linked : P.Linked (j::rest)) : s j+((j::rest).map P.cost).sum ≤ P.makespan s := by
    induction rest generalizing j with
    | nil =>
      have := (P.makespan_le (s := s)).mp (Nat.le_refl _) j (inside j (by simp))
      simpa [finish] using this
    | cons k rest ih =>
      have later := ih k (fun i mem => inside i (List.mem_cons_of_mem _ mem)) linked.2
      have := ok.order k (inside k (by simp)) j linked.1
      rw [List.map_cons,List.sum_cons]
      unfold finish at this
      omega
  cases path with
  | nil => exact Nat.zero_le _
  | cons j rest => exact Nat.le_trans (Nat.le_add_left ..) (from_ j rest inside linked)

/-- Some job with a positive cost takes time. -/
theorem makespan_pos (busy : 0 < P.work) : 0 < P.makespan s := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  have each := (P.makespan_le (s := s)).mp (Nat.le_of_eq zero)
  have none : P.work ≤ (P.jobs.map fun _ => 0).sum :=
    sum_le fun j mem => by have := each j mem;unfold finish at this;omega
  have nil : (P.jobs.map fun _ => 0).sum = 0 := by
    induction P.jobs with
    | nil => rfl
    | cons j js ih => rw [List.map_cons,List.sum_cons,ih]
  omega

end Plan
end RCompress.Workers
