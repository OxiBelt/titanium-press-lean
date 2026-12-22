import RCompress.Cost.GreedySchedule

/-!
Every plan has a greedy schedule.

The schedule is built one time step after another. Jobs that have not started
wait at the next step. While a worker is free and a waiting job has all its
needs, that job starts. Otherwise time moves on. A step without any running job
cannot occur before the last job has started, so the construction ends.
-/
namespace RCompress.Workers.Plan

variable {J : Type} {p T : Nat} {s : J → Nat} (P : Plan J)

/-- Start times that are settled up to time T. Jobs that wait start at T+1. -/
structure Settled (p : Nat) (s : J → Nat) (T : Nat) : Prop where
  order : ∀ j ∈ P.jobs, s j ≤ T → ∀ i ∈ P.needs j, P.finish s i ≤ s j
  room : ∀ t ≤ T, P.running s t ≤ p
  busy : ∀ j ∈ P.jobs, ∀ t < s j, t < T → P.running s t < p → ∃ i ∈ P.needs j, t < P.finish s i
  waits : ∀ j ∈ P.jobs, s j ≤ T+1

/-- No worker is idle without need up to and including time T. -/
def Full (p : Nat) (s : J → Nat) (T : Nat) : Prop :=
  ∀ j ∈ P.jobs, ∀ t < s j, t ≤ T → P.running s t < p → ∃ i ∈ P.needs j, t < P.finish s i

theorem running_congr {r : J → Nat} {t : Nat} (same : ∀ k ∈ P.jobs,
    (r k ≤ t ∧ t < P.finish r k) ↔ (s k ≤ t ∧ t < P.finish s k)) :
    P.running r t = P.running s t :=
  List.countP_congr fun k mem => by
    rw [decide_eq_true_iff,decide_eq_true_iff]
    exact same k mem

theorem count_one {j : J} {js : List J} (once : js.Nodup) {q r : J → Bool}
    (same : ∀ k ∈ js, k ≠ j → q k = r k) : js.countP q ≤ js.countP r+1 := by
  induction js with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨out,once⟩ := List.nodup_cons.mp once
    rw [List.countP_cons,List.countP_cons]
    by_cases eq : k = j
    · have rest : ks.countP q = ks.countP r := List.countP_congr fun i mem => by
        rw [same i (List.mem_cons_of_mem _ mem) fun hit => out (by rwa [eq,← hit])]
      split <;> omega
    · rw [same k List.mem_cons_self eq]
      have := ih once fun i mem => same i (List.mem_cons_of_mem _ mem)
      omega

theorem count_less {j : J} {js : List J} (mem : j ∈ js) {q r : J → Bool}
    (sub : ∀ k ∈ js, q k = true → r k = true) (on : r j = true) (off : q j = false) :
    js.countP q < js.countP r := by
  induction js with
  | nil => contradiction
  | cons k ks ih =>
    have rest := List.countP_mono_left (l := ks) fun i mem => sub i (List.mem_cons_of_mem _ mem)
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp mem with rfl | inside
    · rw [on,off]
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    · have := ih inside fun i mem => sub i (List.mem_cons_of_mem _ mem)
      have first := sub k List.mem_cons_self
      by_cases here : q k = true
      · rw [here,first here]
        omega
      · rw [ite_eq_right here]
        omega

/-- Start one more waiting job, or no worker is idle without need. -/
theorem fill {s : J → Nat} (once : P.jobs.Nodup) (now : P.Settled p s T) :
    ∃ s', P.Settled p s' T ∧ P.Full p s' T := by
  by_cases full : P.Full p s T
  · exact ⟨s,now,full⟩
  · simp only [Full,Classical.not_forall] at full
    obtain ⟨j,mem,t,lt,le,free,ready⟩ := full
    have at_ : T = t := by
      by_cases early : t < T
      · exact absurd (now.busy j mem t lt early free) ready
      · omega
    subst at_
    have needs (i : J) (need : i ∈ P.needs j) : P.finish s i ≤ T :=
      Nat.le_of_not_lt fun late => ready ⟨i,need,late⟩
    have open_ := now.waits j mem
    classical
    let s' : J → Nat := fun k => if k = j then T else s k
    have own : s' j = T := ite_eq_left rfl
    have other (k : J) (ne : k ≠ j) : s' k = s k := ite_eq_right ne
    have less : P.jobs.countP (fun k => decide (T < s' k)) <
        P.jobs.countP (fun k => decide (T < s k)) := by
      refine count_less mem (fun k _ on => ?_) (by simpa using lt) (by simp [own])
      by_cases eq : k = j
      · rw [eq]
        simpa using lt
      · rwa [other k eq] at on
    have earlier (u : Nat) (before : u < T) : P.running s' u = P.running s u := by
      refine P.running_congr fun k _ => ?_
      unfold finish
      by_cases eq : k = j
      · rw [eq,own]
        omega
      · rw [other k eq]
    have here : P.running s' T ≤ P.running s T+1 :=
      count_one (j := j) once fun k _ ne => by
        rw [decide_eq_decide,finish,finish,other k ne]
    have same (k : J) (ne : k ≠ j) : P.finish s' k = P.finish s k := by
      rw [finish,other k ne,finish]
    have next : P.Settled p s' T := by
      constructor
      · intro k inside settled i need
        by_cases eq : k = j
        · subst eq
          have ne : i ≠ k := fun hit => by
            have := (P.closed k mem i need).2
            rw [hit] at this
            omega
          rw [same i ne,own]
          exact needs i need
        · rw [other k eq] at settled ⊢
          have old := now.order k inside settled i need
          have ne : i ≠ j := fun hit => by
            rw [hit,finish] at old
            omega
          rwa [same i ne]
      · intro u le
        by_cases before : u < T
        · rw [earlier u before]
          exact now.room u le
        · rw [show u = T by omega]
          omega
      · intro k inside u start early spare
        rw [earlier u early] at spare
        have wait : u < s k := by
          by_cases eq : k = j
          · rw [eq]
            omega
          · rwa [other k eq] at start
        obtain ⟨i,need,late⟩ := now.busy k inside u wait early spare
        refine ⟨i,need,?_⟩
        by_cases eq : i = j
        · rw [eq,finish,own]
          omega
        · rwa [same i eq]
      · intro k inside
        by_cases eq : k = j
        · rw [eq,own]
          omega
        · rw [other k eq]
          exact now.waits k inside
    exact fill once next
termination_by P.jobs.countP fun k => decide (T < s k)

/-- Time moves on by one step. -/
theorem advance (now : P.Settled p s T) (full : P.Full p s T) :
    P.Settled p (fun k => if T < s k then T+2 else s k) (T+1) := by
  let s' : J → Nat := fun k => if T < s k then T+2 else s k
  have late {k : J} (lt : T < s k) : s' k = T+2 := ite_eq_left lt
  have done {k : J} (le : s k ≤ T) : s' k = s k := ite_eq_right (by omega)
  have earlier (u : Nat) (before : u ≤ T) : P.running s' u = P.running s u := by
    refine P.running_congr fun k _ => ?_
    unfold finish
    by_cases lt : T < s k
    · rw [late lt]
      omega
    · rw [done (Nat.le_of_not_lt lt)]
  have grows {k : J} (mem : k ∈ P.jobs) : s k ≤ s' k := by
    have := now.waits k mem
    by_cases lt : T < s k
    · rw [late lt]
      omega
    · rw [done (Nat.le_of_not_lt lt)]
      exact Nat.le_refl _
  change P.Settled p s' (T+1)
  constructor
  · intro j mem settled i need
    by_cases lt : T < s j
    · rw [late lt] at settled
      omega
    · have le := Nat.le_of_not_lt lt
      rw [done le]
      have old := now.order j mem le i need
      rw [finish] at old
      rw [finish,done (by omega)]
      exact old
  · intro u le
    by_cases before : u ≤ T
    · rw [earlier u before]
      exact now.room u before
    · refine Nat.le_trans (List.countP_mono_left fun k _ on => ?_) (now.room T (Nat.le_refl _))
      simp only [decide_eq_true_eq] at on ⊢
      by_cases lt : T < s k
      · rw [late lt] at on
        omega
      · rw [finish,done (Nat.le_of_not_lt lt)] at on
        rw [finish]
        omega
  · intro j mem u start early spare
    rw [earlier u (by omega)] at spare
    have wait : u < s j := by
      by_cases lt : T < s j
      · omega
      · rwa [done (Nat.le_of_not_lt lt)] at start
    obtain ⟨i,need,open_⟩ := full j mem u wait (by omega) spare
    refine ⟨i,need,?_⟩
    have := grows (P.closed j mem i need).1
    unfold finish at open_ ⊢
    omega
  · intro j mem
    by_cases lt : T < s j
    · rw [late lt]
      exact Nat.le_refl _
    · rw [done (Nat.le_of_not_lt lt)]
      omega

theorem settle (once : P.jobs.Nodup) (p T : Nat) : ∃ s, P.Settled p s T ∧ P.Full p s T := by
  induction T with
  | zero =>
    refine P.fill once (s := fun _ => 1) ⟨?_,?_,?_,?_⟩
    · intro j _ le
      omega
    · intro t le
      have none : P.running (fun _ => 1) t = 0 := by
        refine List.countP_eq_zero.mpr fun k _ on => ?_
        simp only [decide_eq_true_eq] at on
        omega
      rw [none]
      exact Nat.zero_le _
    · intro j _ t _ early
      omega
    · intro _ _
      exact Nat.le_refl _
  | succ T ih =>
    obtain ⟨s,now,full⟩ := ih
    exact P.fill once (P.advance now full)

/-- While a job waits, some job runs. -/
theorem awake (pos : 0 < p) (full : P.Full p s T) (j : J) (mem : j ∈ P.jobs) {t : Nat}
    (le : t ≤ T) (lt : t < P.finish s j) : 0 < P.running s t := by
  by_cases started : s j ≤ t
  · exact List.countP_pos_iff.mpr ⟨j,mem,by simpa using ⟨started,lt⟩⟩
  · by_cases enough : p ≤ P.running s t
    · omega
    · obtain ⟨i,need,open_⟩ := full j mem t (by omega) le (by omega)
      exact awake pos full i (P.closed j mem i need).1 le open_
termination_by P.rank j
decreasing_by exact (P.closed j mem i need).2

theorem spent_least {d : Nat} (live : ∀ k < d, 0 < P.running s k) : d ≤ P.spent s 0 d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have before := ih fun k lt => live k (by omega)
    have now := live d (by omega)
    rw [spent,Nat.zero_add]
    omega

theorem spent_most (d : Nat) : P.spent s 0 d ≤ P.work := by
  rw [spent_eq]
  exact sum_le fun i _ => by unfold finish;omega

/-- **Every plan has a valid greedy schedule**, on any positive number of workers. The
    bounds for greedy schedules are therefore bounds that some schedule attains. -/
theorem exists_greedy (pos : 0 < p) (once : P.jobs.Nodup) :
    ∃ s, P.Valid p s ∧ P.Greedy p s := by
  obtain ⟨s,now,full⟩ := P.settle once p P.work
  have started (j : J) (mem : j ∈ P.jobs) : s j ≤ P.work := by
    refine Nat.le_of_not_lt fun late => ?_
    have most := P.spent_most (s := s) (P.work+1)
    have least := P.spent_least (s := s) (d := P.work+1) fun k lt =>
      P.awake pos full j mem (Nat.le_of_lt_succ lt) (by unfold finish;omega)
    omega
  refine ⟨s,⟨fun j mem => now.order j mem (started j mem),fun t => ?_⟩,
    fun j mem t lt => full j mem t lt (by have := started j mem;omega)⟩
  by_cases le : t ≤ P.work
  · exact now.room t le
  · refine Nat.le_trans (List.countP_mono_left fun k mem on => ?_)
      (now.room P.work (Nat.le_refl _))
    have := started k mem
    simp only [decide_eq_true_eq] at on ⊢
    omega

end RCompress.Workers.Plan
