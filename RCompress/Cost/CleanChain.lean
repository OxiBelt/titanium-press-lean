import RCompress.Cost.ParallelScan

/-!
Cost of a parallel decode whose chain of windows is cut by clean chunks.

The window behind a clean chunk needs the symbols of that chunk and nothing in
front of it. The jobs and their costs are those of the serial chain. When one of
any g neighbouring chunks is clean, the longest path holds g window steps for
any number of chunks. Chunks of a fixed size are then enough for any number of
workers, at one window step per chunk.
-/
namespace RCompress.Workers

variable {p K tau dm rm W g : Nat} {w d r : Nat → Nat} {clean : Nat → Bool}

/-- The chain plan without the needs that clean chunks do not have. -/
def cutPlan (clean : Nat → Bool) (K : Nat) (w d r : Nat → Nat) : Plan Step where
  jobs := (chainPlan K w d r).jobs
  cost := (chainPlan K w d r).cost
  needs
    | .decode _ => []
    | .window k => .decode k :: if clean k then [] else front k
    | .resolve k => .decode k :: front k
  rank := (chainPlan K w d r).rank
  closed j mem i need := (chainPlan K w d r).closed j mem i (by
    cases j with
    | decode k => exact need
    | resolve k => exact need
    | window k =>
      rcases List.mem_cons.mp need with rfl | more
      · exact List.mem_cons_self
      · split at more
        · contradiction
        · exact List.mem_cons_of_mem _ more)

/-- The cost of the window steps that wait for each other up to chunk k. -/
def chained (clean : Nat → Bool) (w : Nat → Nat) : Nat → Nat
  | 0 => w 0
  | k+1 => (if clean (k+1) then 0 else chained clean w k)+w (k+1)

theorem chained_own (clean : Nat → Bool) (w : Nat → Nat) (k : Nat) : w k ≤ chained clean w k := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => rw [chained];omega

/-- One clean chunk among any g neighbours keeps the chain short. -/
theorem chained_le (often : ∀ k < K, ∃ i ≤ k, k < i+g ∧ (i = 0 ∨ clean i = true)) {k : Nat}
    (lt : k < K) : chained clean (fun _ => tau) k ≤ g*tau := by
  have since (i m : Nat) (start : i = 0 ∨ clean i = true) :
      chained clean (fun _ => tau) (i+m) ≤ (m+1)*tau := by
    induction m with
    | zero =>
      rcases start with rfl | at_
      · simp [chained]
      · cases i with
        | zero => simp [chained]
        | succ i => simp [chained,at_]
    | succ m ih =>
      rw [← Nat.add_assoc,chained,Nat.succ_mul (m+1)]
      split <;> omega
  obtain ⟨i,le,near,start⟩ := often k lt
  have bound := since i (k-i) start
  rw [show i+(k-i) = k by omega] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_right tau (by omega))

/-- The cut chain has a valid greedy schedule on any number of workers. -/
theorem cut_greedy (pos : 0 < p) (clean : Nat → Bool) (K : Nat) (w d r : Nat → Nat) :
    ∃ s, (cutPlan clean K w d r).Valid p s ∧ (cutPlan clean K w d r).Greedy p s :=
  (cutPlan clean K w d r).exists_greedy pos (chain_once K w d r)

/-- **Time with clean chunks.** Only the longest uncut part of the chain is on the longest
    path. -/
theorem cut_time {s : Step → Nat} (pos : 0 < p) (greedy : (cutPlan clean K w d r).Greedy p s)
    (hd : ∀ k < K, d k ≤ dm) (hr : ∀ k < K, r k ≤ rm) (hw : ∀ k < K, chained clean w k ≤ W) :
    p*(cutPlan clean K w d r).makespan s ≤
      total d K+total r K+total w K+(p-1)*(dm+W+rm) := by
  let level : Step → Nat
    | .decode _ => dm
    | .window k => dm+chained clean w k
    | .resolve _ => dm+W+rm
  have lev : (cutPlan clean K w d r).Level s 0 level := by
    intro j mem _
    obtain ⟨k,lt,rfl | rfl | rfl⟩ := (chain_mem (w := w) (d := d) (r := r)).mp mem
    · exact ⟨hd k lt,fun i none => absurd none List.not_mem_nil⟩
    · have own := chained_own clean w k
      refine ⟨by simp only [cutPlan,chainPlan,level];omega,fun i need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | before
      · simp only [cutPlan,chainPlan,level];omega
      · split at before
        · contradiction
        next dirty =>
          obtain ⟨m,rfl,rfl⟩ := mem_front.mp before
          simp only [cutPlan,chainPlan,level,chained,dirty]
          simp
          omega
    · have := hr k lt
      refine ⟨by simp only [cutPlan,chainPlan,level];omega,fun i need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | before
      · simp only [cutPlan,chainPlan,level];omega
      · obtain ⟨m,rfl,rfl⟩ := mem_front.mp before
        have := hw m (by omega)
        simp only [cutPlan,chainPlan,level];omega
  have most : ∀ j ∈ (cutPlan clean K w d r).jobs, level j ≤ dm+W+rm := by
    intro j mem
    obtain ⟨k,lt,rfl | rfl | rfl⟩ := (chain_mem (w := w) (d := d) (r := r)).mp mem
    · simp only [level];omega
    · have := hw k lt
      simp only [level];omega
    · exact Nat.le_refl _
  have bound := (cutPlan clean K w d r).greedy_makespan pos greedy lev most
  have all := (cutPlan clean K w d r).left_work (s := s) 0
  rw [show (cutPlan clean K w d r).work = _ from chain_work K w d r] at all
  rw [Nat.sub_zero] at bound
  omega

/-- **No ceiling at a fixed chunk size.** One clean chunk among any g neighbours is enough.
    A window then costs tau / S per byte, a quarter of the bound for a tree. -/
theorem cut_scales {a dc rc S : Nat} (g tau : Nat) (pos : 0 < p) (cost : 0 < dc+rc)
    (full : 0 < S) {ε : Rat} (gap : 0 < ε) :
    ∃ N, ∀ K ≥ N, ∀ clean : Nat → Bool,
      (∀ k < K, ∃ i ≤ k, k < i+g ∧ (i = 0 ∨ clean i = true)) → ∀ s,
        (cutPlan clean K (fun _ => tau) (fun _ => dc*S) fun _ => rc*S).Greedy p s →
          (1-ε)*((p*a*S : Nat) : Rat)/(((dc+rc)*S+tau : Nat) : Rat) ≤ speedup (a*(K*S))
            ((cutPlan clean K (fun _ => tau) (fun _ => dc*S) fun _ => rc*S).makespan s) := by
  refine ⟨ε.den*p*((dc+rc)*S+g*tau)+1,fun K large clean often s greedy => ?_⟩
  have time := cut_time (W := g*tau) pos greedy (fun _ _ => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _) fun k lt => chained_le often lt
  have unit := Nat.mul_pos cost full
  have live : 0 < (cutPlan clean K (fun _ => tau) (fun _ => dc*S) fun _ => rc*S).makespan s := by
    apply Plan.makespan_pos
    rw [show (cutPlan clean K (fun _ => tau) (fun _ => dc*S) fun _ => rc*S).work = _ from
      chain_work K _ _ _,total_const,total_const,total_const]
    have := Nat.mul_pos (show 0 < K by omega) unit
    rw [Nat.add_mul,Nat.mul_add] at this
    omega
  refine speedup_near gap (by omega) live ?_
  rw [total_const,total_const,total_const] at time
  generalize (cutPlan clean K (fun _ => tau) (fun _ => dc*S) fun _ => rc*S).makespan s = T at *
  have one : p*T ≤ K*((dc+rc)*S+tau)+p*((dc+rc)*S+g*tau) := by
    have : (p-1)*(dc*S+g*tau+rc*S) ≤ p*(dc*S+g*tau+rc*S) :=
      Nat.mul_le_mul_right _ (Nat.sub_le ..)
    grind
  have two : ε.den*(p*((dc+rc)*S+g*tau)) ≤ K*((dc+rc)*S+tau) := by
    refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right K (show 0 < (dc+rc)*S+tau by omega))
    rw [← Nat.mul_assoc]
    omega
  have three := Nat.mul_le_mul_left (a*S) (Nat.mul_le_mul_left ε.den one)
  have four := Nat.mul_le_mul_left (a*S) two
  grind

end RCompress.Workers
