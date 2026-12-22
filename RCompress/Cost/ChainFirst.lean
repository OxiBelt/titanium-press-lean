import RCompress.Cost.ParallelScan

/-!
Extra jobs that cost no time.

A parallel decoder starts work at positions that may turn out to be wrong. Such
jobs take workers, and an input can hold any number of them. Whether a start is
right is known when the accepted run in front of it ends. The module gives a
rule that makes wrong starts harmless. A job that is known to belong to the
chain and has all its needs is taken before any other job. The chain then ends
no later than on one worker, whatever the other jobs are.
-/
namespace RCompress.Workers
namespace Plan

variable {J : Type} {p t : Nat} {s : J → Nat} (P : Plan J) {path : List J}
  {after : J → List J} {order : J → Nat}

/-- While some job of `path` is running at every moment, the elapsed time is at most the
    total cost of `path`, whatever else has been started. -/
theorem busy_time {T : Nat} (busy : ∀ t < T, ∃ j ∈ path, s j ≤ t ∧ t < P.finish s j) :
    T ≤ (path.map P.cost).sum := by
  have steps : T ≤ (path.map fun j =>
      (List.range T).countP fun t => decide (s j ≤ t ∧ t < P.finish s j)).sum := by
    induction T with
    | zero => exact Nat.zero_le _
    | succ T ih =>
      rw [count_step fun t j => decide (s j ≤ t ∧ t < P.finish s j)]
      obtain ⟨j,mem,on⟩ := busy T (Nat.lt_succ_self T)
      have now : 0 < path.countP fun j => decide (s j ≤ T ∧ T < P.finish s j) :=
        List.countP_pos_iff.mpr ⟨j,mem,by simpa using on⟩
      have := ih fun t lt => busy t (by omega)
      omega
  refine Nat.le_trans steps (sum_le fun j _ => ?_)
  have one := P.spent_one (s := s) (since := 0) j T
  simp only [Nat.zero_add] at one
  rw [one]
  unfold finish
  omega

/-- Among the unfinished jobs of a chain the first one waits for nothing. -/
theorem first_open (own : ∀ j ∈ path, ∀ i ∈ after j, i ∈ path ∧ order i < order j)
    (j : J) (mem : j ∈ path) (late : t < P.finish s j) :
    ∃ i ∈ path, t < P.finish s i ∧ ∀ k ∈ after i, P.finish s k ≤ t := by
  by_cases all : ∀ k ∈ after j, P.finish s k ≤ t
  · exact ⟨j,mem,late,all⟩
  · simp only [Classical.not_forall,Nat.not_le] at all
    obtain ⟨k,need,open_⟩ := all
    exact first_open own k (own j mem k need).1 open_
termination_by order j
decreasing_by exact (own j mem k need).2

/-- **The chain first.** `after j` holds the needs of j and all jobs that have to end before
    a worker knows that j belongs to `path`. A job outside `path` starts only while every
    job of `path` that has not started waits for one of these. Then `path` ends within
    its total cost, and the other jobs cost no time. -/
theorem chain_first (pos : 0 < p) (ok : P.Valid p s) (greedy : P.Greedy p s)
    (inside : ∀ j ∈ path, j ∈ P.jobs) (needed : ∀ j ∈ path, ∀ i ∈ P.needs j, i ∈ after j)
    (own : ∀ j ∈ path, ∀ i ∈ after j, i ∈ path ∧ order i < order j)
    (rule : ∀ i ∈ P.jobs, i ∉ path → ∀ j ∈ path, s i < s j →
      ∃ k ∈ after j, s i < P.finish s k) (e : J) (mem : e ∈ path) :
    P.finish s e ≤ (path.map P.cost).sum := by
  have early (t : Nat) (late : t < P.finish s e)
      (none : ¬∃ j ∈ path, s j ≤ t ∧ t < P.finish s j) :
      p ≤ P.running s t ∧ ∀ i ∈ P.jobs, s i ≤ t → t < P.finish s i → s i < t := by
    obtain ⟨j,on,open_,done⟩ := P.first_open own e mem late
    have wait : t < s j := Nat.lt_of_not_le fun begun => none ⟨j,on,begun,open_⟩
    constructor
    · refine Nat.le_of_not_lt fun free => ?_
      obtain ⟨k,need,more⟩ := greedy j (inside j on) t wait free
      exact absurd (done k (needed j on k need)) (Nat.not_le_of_lt more)
    · intro i here begun live
      have out : i ∉ path := fun hit => none ⟨i,hit,begun,live⟩
      obtain ⟨k,need,more⟩ := rule i here out j on (by omega)
      exact Nat.lt_of_lt_of_le more (done k need)
  refine P.busy_time (s := s) fun t late => ?_
  induction t with
  | zero =>
    refine Classical.byContradiction fun none => ?_
    obtain ⟨full,before⟩ := early 0 late none
    obtain ⟨i,here,on⟩ := List.countP_pos_iff.mp (show 0 < P.running s 0 by omega)
    simp only [decide_eq_true_eq] at on
    exact Nat.not_lt_zero _ (before i here on.1 on.2)
  | succ t ih =>
    refine Classical.byContradiction fun none => ?_
    obtain ⟨full,before⟩ := early (t+1) late none
    obtain ⟨c,on,begun,live⟩ := ih (by omega)
    have less : P.running s (t+1) < P.running s t := by
      refine count_less (inside c on) (fun i here run => ?_) (by simpa using ⟨begun,live⟩)
        (by simpa using fun a => Nat.le_of_not_lt fun b => none ⟨c,on,a,b⟩)
      simp only [decide_eq_true_eq] at run ⊢
      have := before i here run.1 run.2
      omega
    have := ok.room t
    omega

end Plan

/-! ## Wrong starts of a parallel decode -/

variable {p K extra : Nat} {w d r : Nat → Nat} {s : Step → Nat}

/-- The chain plan with more decoding jobs, which start at wrong positions. -/
def noisyPlan (K extra : Nat) (w d r : Nat → Nat) : Plan Step where
  jobs := (chainPlan K w d r).jobs ++ (List.range extra).map fun k => .decode (K+k)
  cost := (chainPlan K w d r).cost
  needs := (chainPlan K w d r).needs
  rank := (chainPlan K w d r).rank
  closed j mem i need := by
    rcases List.mem_append.mp mem with old | new
    · have := (chainPlan K w d r).closed j old i need
      exact ⟨List.mem_append_left _ this.1,this.2⟩
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp new
      contradiction

/-- What has to end before a job of the chain is known and ready. The start of chunk k+1
    is known when chunk k is decoded. -/
def after : Step → List Step
  | .decode 0 => []
  | .decode (k+1) => [.decode k]
  | .window k | .resolve k => .decode k :: front k

/-- **Wrong starts cost no time.** If none of them is taken while a known job of the chain
    is ready, the output is complete within the time that one worker needs for the
    accepted chunks alone. -/
theorem wrong_starts (pos : 0 < p) (ok : (noisyPlan K extra w d r).Valid p s)
    (greedy : (noisyPlan K extra w d r).Greedy p s)
    (rule : ∀ i < extra, ∀ j ∈ (chainPlan K w d r).jobs, s (.decode (K+i)) < s j →
      ∃ k ∈ after j, s (.decode (K+i)) < (noisyPlan K extra w d r).finish s k) :
    ∀ j ∈ (chainPlan K w d r).jobs,
      (noisyPlan K extra w d r).finish s j ≤ total d K+total r K+total w K := by
  intro e mem
  let order : Step → Nat
    | .decode k => k
    | .window k | .resolve k => K+1+k
  have bound := (noisyPlan K extra w d r).chain_first (path := (chainPlan K w d r).jobs)
    (after := after) (order := order) pos ok greedy (fun j on => List.mem_append_left _ on)
    (fun j on i need => ?_) (fun j on i need => ?_) (fun i here out => ?_) e mem
  · have work := chain_work K w d r
    change _ ≤ (chainPlan K w d r).work at bound
    omega
  · cases j with
    | decode k => contradiction
    | window k => exact need
    | resolve k => exact need
  · obtain ⟨k,lt,rfl | rfl | rfl⟩ := chain_mem.mp on
    · cases k with
      | zero => contradiction
      | succ k =>
        rw [List.mem_singleton.mp need]
        exact ⟨chain_mem.mpr ⟨k,by omega,by simp⟩,Nat.lt_succ_self k⟩
    all_goals
      rcases List.mem_cons.mp need with rfl | before
      · exact ⟨chain_mem.mpr ⟨k,lt,by simp⟩,by simp only [order];omega⟩
      · obtain ⟨m,rfl,rfl⟩ := mem_front.mp before
        exact ⟨chain_mem.mpr ⟨m,by omega,by simp⟩,by simp only [order];omega⟩
  · rcases List.mem_append.mp here with old | new
    · exact absurd old out
    · obtain ⟨k,lt,rfl⟩ := List.mem_map.mp new
      exact rule k (List.mem_range.mp lt)

end RCompress.Workers
