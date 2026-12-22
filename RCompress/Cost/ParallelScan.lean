import RCompress.Cost.GreedyExists
import RCompress.Core.TreeScan

/-!
Cost of a parallel decode as a model of integer job costs.

Chunk k is decoded without its history at cost `d k`. The window behind it needs
its symbols and the window in front of it, at cost `w k`. Its bytes are resolved
at cost `r k` once the window in front of it exists. There is no barrier between
the phases. Upper bounds hold for every greedy schedule on p workers, lower
bounds for every valid one.

The costs are parameters. Nothing here is a measurement, and memory bandwidth is
not part of the model.
-/
namespace RCompress.Workers

variable {p K tau dm rm t : Nat} {w d r : Nat → Nat}

/-- Sum of the first K terms. -/
def total (f : Nat → Nat) (K : Nat) : Nat := ((List.range K).map f).sum

@[simp] theorem total_zero (f : Nat → Nat) : total f 0 = 0 := rfl

@[simp] theorem total_succ (f : Nat → Nat) (K : Nat) : total f (K+1) = total f K+f K := by
  simp [total,List.range_succ]

theorem total_le {f g : Nat → Nat} (le : ∀ k < K, f k ≤ g k) : total f K ≤ total g K := by
  induction K with
  | zero => exact Nat.le_refl _
  | succ K ih =>
    rw [total_succ,total_succ]
    exact Nat.add_le_add (ih fun k lt => le k (by omega)) (le K (by omega))

@[simp] theorem total_const (c K : Nat) : total (fun _ => c) K = K*c := by
  induction K with
  | zero => simp
  | succ K ih => rw [total_succ,ih,Nat.succ_mul]

theorem total_mul (c : Nat) (f : Nat → Nat) (K : Nat) :
    total (fun k => c*f k) K = c*total f K := by
  induction K with
  | zero => rfl
  | succ K ih => rw [total_succ,total_succ,ih,Nat.mul_add]

/-! ## Independent jobs -/

/-- Jobs without needs. -/
def loose (costs : List Nat) : Plan Nat where
  jobs := List.range costs.length
  cost k := costs[k]?.getD 0
  needs _ := []
  rank _ := 0
  closed _ _ _ none := absurd none List.not_mem_nil

theorem loose_work (costs : List Nat) : (loose costs).work = costs.sum := by
  have same : (List.range costs.length).map (fun k => costs[k]?.getD 0) = costs := by
    apply List.ext_getElem (by simp)
    intro i h _
    simp only [List.length_map,List.length_range] at h
    simp [h]
  change ((List.range costs.length).map fun k => costs[k]?.getD 0).sum = _
  rw [same]

/-- **List scheduling.** Handing independent jobs to idle workers costs at most the
    average load plus (p-1)/p of the longest job. -/
theorem list_scheduling {costs : List Nat} {s : Nat → Nat} (pos : 0 < p)
    (greedy : (loose costs).Greedy p s) {longest : Nat} (most : ∀ c ∈ costs, c ≤ longest) :
    p*(loose costs).makespan s ≤ costs.sum+(p-1)*longest := by
  have bound := (loose costs).greedy_makespan (since := 0) (level := (loose costs).cost)
    (top := longest) pos greedy
    (fun j _ _ => ⟨Nat.le_refl _,fun i none => absurd none List.not_mem_nil⟩) fun j mem => by
      have lt : j < costs.length := List.mem_range.mp mem
      simpa [loose,lt] using most _ (List.getElem_mem lt)
  have := (loose costs).left_work (s := s) 0
  rw [loose_work] at this
  rw [Nat.sub_zero] at bound
  omega

/-! ## A serial chain of windows -/

/-- Jobs of a parallel decode of the chunks 0 .. K-1. -/
inductive Step where
  /-- Decode chunk k without its history. -/
  | decode (k : Nat)
  /-- Compute the window behind chunk k. -/
  | window (k : Nat)
  /-- Write the bytes of chunk k. -/
  | resolve (k : Nat)
  deriving DecidableEq, Repr

/-- The window in front of chunk k is the one behind chunk k-1. -/
def front : Nat → List Step
  | 0 => []
  | k+1 => [.window k]

theorem mem_front {k : Nat} {j : Step} : j ∈ front k ↔ ∃ i, k = i+1 ∧ j = .window i := by
  cases k <;> simp [front]

def chainPlan (K : Nat) (w d r : Nat → Nat) : Plan Step where
  jobs := (List.range K).map .decode ++ ((List.range K).map .window ++ (List.range K).map .resolve)
  cost
    | .decode k => d k
    | .window k => w k
    | .resolve k => r k
  needs
    | .decode _ => []
    | .window k | .resolve k => .decode k :: front k
  rank
    | .decode _ => 0
    | .window k => k+1
    | .resolve k => k+1
  closed j mem i need := by
    simp only [List.mem_append,List.mem_map,List.mem_range] at mem ⊢
    rcases mem with ⟨k,lt,rfl⟩ | ⟨k,lt,rfl⟩ | ⟨k,lt,rfl⟩
    · contradiction
    all_goals
      rcases List.mem_cons.mp need with rfl | before
      · exact ⟨.inl ⟨k,lt,rfl⟩,by simp⟩
      · obtain ⟨m,rfl,rfl⟩ := mem_front.mp before
        exact ⟨.inr (.inl ⟨m,by omega,rfl⟩),by simp⟩

theorem chain_mem {j : Step} : j ∈ (chainPlan K w d r).jobs ↔
    ∃ k < K, j = .decode k ∨ j = .window k ∨ j = .resolve k := by
  simp only [chainPlan,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨k,lt,rfl⟩ | ⟨k,lt,rfl⟩ | ⟨k,lt,rfl⟩) <;> exact ⟨k,lt,by simp⟩
  · rintro ⟨k,lt,rfl | rfl | rfl⟩ <;> simp [lt]

theorem map_once {A B : Type} {f : A → B} (inj : ∀ a b, f a = f b → a = b) {xs : List A}
    (once : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (once.imp fun ne eq => ne (inj _ _ eq))

theorem chain_once (K : Nat) (w d r : Nat → Nat) : (chainPlan K w d r).jobs.Nodup := by
  simp only [chainPlan,List.nodup_append,List.mem_append,List.mem_map]
  refine ⟨map_once (by simp) List.nodup_range,
    ⟨map_once (by simp) List.nodup_range,map_once (by simp) List.nodup_range,?_⟩,?_⟩
  · rintro _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩ eq
    contradiction
  · rintro _ ⟨_,_,rfl⟩ _ (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) eq <;> contradiction

/-- The chain has a valid greedy schedule on any number of workers. -/
theorem chain_greedy (pos : 0 < p) (K : Nat) (w d r : Nat → Nat) :
    ∃ s, (chainPlan K w d r).Valid p s ∧ (chainPlan K w d r).Greedy p s :=
  (chainPlan K w d r).exists_greedy pos (chain_once K w d r)

theorem chain_work (K : Nat) (w d r : Nat → Nat) :
    (chainPlan K w d r).work = total d K+(total w K+total r K) := by
  simp only [Plan.work,chainPlan,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    total]

theorem total_mono (f : Nat → Nat) {j k : Nat} (le : j ≤ k) : total f j ≤ total f k := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total_succ];omega

/-- Longest chains when `base` is the time from which all needs are counted. -/
theorem chain_level {s : Step → Nat} {since : Nat} (dm : Nat)
    (hd : ∀ k < K, since < (chainPlan K w d r).finish s (.decode k) → d k ≤ dm)
    (hr : ∀ k < K, r k ≤ rm) :
    let level : Step → Nat
      | .decode _ => dm
      | .window k => dm+total w (k+1)
      | .resolve k => dm+total w k+rm
    (chainPlan K w d r).Level s since level ∧
      ∀ j ∈ (chainPlan K w d r).jobs, level j ≤ dm+total w K+rm := by
  intro level
  constructor
  · intro j mem unfinished
    obtain ⟨k,lt,rfl | rfl | rfl⟩ := chain_mem.mp mem
    · exact ⟨hd k lt unfinished,fun i none => absurd none List.not_mem_nil⟩
    · have grow := total_succ w k
      refine ⟨by simp only [chainPlan,level];omega,fun i need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | before
      · simp only [chainPlan,level];omega
      · obtain ⟨m,rfl,rfl⟩ := mem_front.mp before
        simp only [chainPlan,level];omega
    · have := hr k lt
      refine ⟨by simp only [chainPlan,level];omega,fun i need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | before
      · simp only [chainPlan,level];omega
      · obtain ⟨m,rfl,rfl⟩ := mem_front.mp before
        simp only [chainPlan,level];omega
  · intro j mem
    obtain ⟨k,lt,rfl | rfl | rfl⟩ := chain_mem.mp mem
    · simp only [level];omega
    · have := total_mono w (show k+1 ≤ K by omega)
      simp only [level];omega
    · have := total_mono w (show k ≤ K by omega)
      simp only [level];omega

/-- **Time with a serial chain.** Decoding and resolving are divided among the
    workers. The chain is on the longest path as a whole. -/
theorem chain_time {s : Step → Nat} (pos : 0 < p) (greedy : (chainPlan K w d r).Greedy p s)
    (hd : ∀ k < K, d k ≤ dm) (hr : ∀ k < K, r k ≤ rm) :
    p*(chainPlan K w d r).makespan s ≤
      total d K+total r K+total w K+(p-1)*(dm+total w K+rm) := by
  obtain ⟨lev,most⟩ := chain_level (w := w) (s := s) (since := 0) dm (fun k lt _ => hd k lt) hr
  have bound := (chainPlan K w d r).greedy_makespan pos greedy lev most
  have all := (chainPlan K w d r).left_work (s := s) 0
  rw [chain_work] at all
  rw [Nat.sub_zero] at bound
  omega

/-- **Merge latency.** From any time t at which all chunks are decoded, the output is
    complete after the chain and the remaining resolution. -/
theorem merge_latency {s : Step → Nat} (pos : 0 < p) (greedy : (chainPlan K w d r).Greedy p s)
    (decoded : ∀ k < K, (chainPlan K w d r).finish s (.decode k) ≤ t)
    (hr : ∀ k < K, r k ≤ rm) :
    p*((chainPlan K w d r).makespan s-t) ≤
      total w K+total r K+(p-1)*(total w K+rm) := by
  obtain ⟨lev,most⟩ := chain_level (w := w) (s := s) (since := t) (d := d) 0
    (fun k lt open_ => absurd (decoded k lt) (Nat.not_le_of_lt open_)) hr
  have bound := (chainPlan K w d r).greedy_makespan pos greedy lev most
  have rest : (chainPlan K w d r).left s t ≤ total w K+total r K := by
    have none : ((List.range K).map fun k =>
        min (d k) ((chainPlan K w d r).finish s (.decode k)-t)).sum = 0 := by
      have := total_le (K := K) (f := fun k =>
        min (d k) ((chainPlan K w d r).finish s (.decode k)-t)) (g := fun _ => 0)
        fun k lt => by have := decoded k lt;omega
      rw [total_const] at this
      exact Nat.le_zero.mp this
    have wins : ((List.range K).map fun k =>
        min (w k) ((chainPlan K w d r).finish s (.window k)-t)).sum ≤ total w K :=
      total_le (g := w) fun _ _ => Nat.min_le_left ..
    have outs : ((List.range K).map fun k =>
        min (r k) ((chainPlan K w d r).finish s (.resolve k)-t)).sum ≤ total r K :=
      total_le (g := r) fun _ _ => Nat.min_le_left ..
    simp only [Plan.left,chainPlan,List.map_append,List.sum_append,List.map_map,
      Function.comp_def] at *
    omega
  rw [Nat.zero_add] at bound
  omega

/-- The chain runs one window after another in every valid schedule. -/
theorem chain_floor {s : Step → Nat} (ok : (chainPlan K w d r).Valid p s) :
    total w K ≤ (chainPlan K w d r).makespan s := by
  cases K with
  | zero => exact Nat.zero_le _
  | succ K =>
    let low : Step → Nat
      | .window k => total w (k+1)
      | _ => 0
    have law := (chainPlan (K+1) w d r).span_law (low := low) ok (fun j mem => ?_)
      (.window K) (chain_mem.mpr ⟨K,by omega,by simp⟩)
    · exact Nat.le_trans law (((chainPlan (K+1) w d r).makespan_le).mp (Nat.le_refl _) _
        (chain_mem.mpr ⟨K,by omega,by simp⟩))
    · obtain ⟨k,lt,rfl | rfl | rfl⟩ := chain_mem.mp mem
      · exact .inl (Nat.zero_le _)
      · cases k with
        | zero => exact .inl (by simp [low,chainPlan])
        | succ k =>
          exact .inr ⟨.window k,by simp [chainPlan,front],by simp [low,chainPlan]⟩
      · exact .inl (Nat.zero_le _)

/-! ## Speedup -/

theorem le_div {a b c : Rat} (pos : 0 < c) : a ≤ b/c ↔ a*c ≤ b := by
  rw [← Rat.not_lt,← Rat.not_lt,Rat.div_lt_iff pos]

theorem div_le {a b c : Rat} (pos : 0 < b) : a/b ≤ c ↔ a ≤ c*b := by
  rw [← Rat.not_lt,← Rat.not_lt,Rat.lt_div_iff pos]

/-- Serial time over parallel time. -/
def speedup (serial parallel : Nat) : Rat := (serial : Rat)/parallel

theorem speedup_least {x y n t : Nat} (ypos : 0 < y) (tpos : 0 < t) (time : x*t ≤ y*n) :
    (x : Rat)/y ≤ speedup n t := by
  have y' : (0 : Rat) < y := by exact_mod_cast ypos
  have t' : (0 : Rat) < t := by exact_mod_cast tpos
  have time' : (x*t : Rat) ≤ y*n := by exact_mod_cast time
  rw [speedup,le_div t']
  have : (x : Rat)*t/y ≤ n := by
    rw [div_le y']
    grind
  grind

theorem speedup_most {x y n t : Nat} (ypos : 0 < y) (time : y*n ≤ x*t) :
    speedup n t ≤ (x : Rat)/y := by
  have y' : (0 : Rat) < y := by exact_mod_cast ypos
  rw [speedup,le_div y']
  by_cases zero : t = 0
  · subst zero
    have none : (n : Rat)/((0 : Nat) : Rat)*y = 0 := by
      rw [show ((0 : Nat) : Rat) = 0 from rfl,Rat.div_def,Rat.inv_zero,Rat.mul_zero,Rat.zero_mul]
    rw [none]
    exact_mod_cast Nat.zero_le x
  · have t' : (0 : Rat) < t := by exact_mod_cast Nat.pos_of_ne_zero zero
    have time' : (y*n : Rat) ≤ x*t := by exact_mod_cast time
    have : (n : Rat)*y/t ≤ x := by
      rw [div_le t']
      grind
    grind

theorem mul_den (x : Rat) : x*x.den = x.num := by
  have den : (x.den : Rat) ≠ 0 := by exact_mod_cast x.den_nz
  have eq : x = (x.num : Rat)/((x.den : Int) : Rat) := by
    rw [← Rat.divInt_eq_div,Rat.num_divInt_den]
  conv => lhs;arg 1;rw [eq]
  exact Rat.div_mul_cancel den

/-- A natural number m with 1 - ε ≤ m / (m+1). -/
theorem shave {ε : Rat} (pos : 0 < ε) : 1-ε ≤ (ε.den : Rat)/((ε.den+1 : Nat) : Rat) := by
  have den : (0 : Rat) < ((ε.den+1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos _
  have num : (1 : Rat) ≤ ε.num := by
    have : 0 < ε.num := by simpa using (Rat.lt_iff 0 ε).mp pos
    exact_mod_cast this
  have eq := mul_den ε
  rw [le_div den,Rat.natCast_add]
  grind

/-- Losing one part in m+1 with m = ε.den is losing less than ε. -/
theorem speedup_near {x y n t : Nat} {ε : Rat} (gap : 0 < ε) (ypos : 0 < y) (tpos : 0 < t)
    (time : ε.den*x*t ≤ (ε.den+1)*y*n) : (1-ε)*(x : Rat)/(y : Rat) ≤ speedup n t := by
  refine Rat.le_trans ?_ (speedup_least (Nat.mul_pos (Nat.succ_pos _) ypos) tpos time)
  have y' : (0 : Rat) < y := by exact_mod_cast ypos
  have m' : (0 : Rat) < ((ε.den+1 : Nat) : Rat) := by exact_mod_cast Nat.succ_pos _
  have x' : (0 : Rat) ≤ x := by exact_mod_cast Nat.zero_le _
  rw [div_le y']
  have same : (((ε.den*x : Nat) : Rat)/(((ε.den+1)*y : Nat) : Rat))*(y : Rat) =
      (ε.den : Rat)/((ε.den+1 : Nat) : Rat)*(x : Rat) := by
    simp only [Rat.natCast_mul]
    grind
  rw [same]
  exact Rat.mul_le_mul_of_nonneg_right (shave gap) x'

/-- Work that is done in rounds, one after another, keeps the speedup of the slowest round. -/
theorem speedup_rounds {R : Nat} {x : Rat} {n t : Nat → Nat} (some : 0 < R)
    (live : ∀ i < R, 0 < t i) (each : ∀ i < R, x ≤ speedup (n i) (t i)) :
    x ≤ speedup (total n R) (total t R) := by
  have sum (k : Nat) (le : k ≤ R) : x*(total t k : Rat) ≤ (total n k : Rat) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have pos : (0 : Rat) < t k := by exact_mod_cast live k (by omega)
      have one := (le_div pos).mp (each k (by omega))
      have before := ih (by omega)
      rw [total_succ,total_succ,Rat.natCast_add,Rat.natCast_add]
      grind
  have first : 0 < total t R := by
    have := total_mono t (show 1 ≤ R from some)
    have := live 0 some
    simp at *
    omega
  exact (le_div (by exact_mod_cast first)).mpr (sum R (Nat.le_refl R))

/-! ## No ceiling, and two ceilings -/

/-- Costs per output byte: `dc` to decode without history and `rc` to resolve. One
    window costs `tau`. Chunk k has `size k` bytes. -/
def bytePlan (K tau dc rc : Nat) (size : Nat → Nat) : Plan Step :=
  chainPlan K (fun _ => tau) (fun k => dc*size k) (fun k => rc*size k)

variable {a dc rc S N : Nat} {size : Nat → Nat}

theorem byte_time {s : Step → Nat} (pos : 0 < p) (greedy : (bytePlan K tau dc rc size).Greedy p s)
    (most : ∀ k < K, size k ≤ S) :
    p*(bytePlan K tau dc rc size).makespan s ≤
      (dc+rc)*total size K+K*tau+(p-1)*((dc+rc)*S+K*tau) := by
  have bound := chain_time (dm := dc*S) (rm := rc*S) pos greedy
    (fun k lt => Nat.mul_le_mul_left dc (most k lt)) fun k lt => Nat.mul_le_mul_left rc (most k lt)
  rw [total_mul,total_mul,total_const] at bound
  rw [Nat.add_mul,Nat.add_mul,bytePlan]
  rw [show dc*S+rc*S+K*tau = dc*S+K*tau+rc*S by omega]
  exact bound

/-- A stream that is long for its number of chunks loses at most one part in m+1. -/
theorem long_stream {m : Nat} {s : Step → Nat} (pos : 0 < p)
    (cost : 0 < dc+rc) (chunks : K = 2*m*p) (long : 2*m*(p*(dc+rc+K*tau)) ≤ total size K)
    (even : ∀ k < K, size k ≤ total size K/K+1)
    (greedy : (bytePlan K tau dc rc size).Greedy p s) :
    m*p*(bytePlan K tau dc rc size).makespan s ≤ (m+1)*(dc+rc)*total size K := by
  have bound := byte_time pos greedy even
  generalize (bytePlan K tau dc rc size).makespan s = T at bound ⊢
  generalize total size K = N at *
  generalize dc+rc = c at *
  have share : K*(N/K) ≤ N := Nat.mul_div_le N K
  generalize N/K = q at *
  have one : p*T ≤ c*N+p*(c*q)+p*(c+K*tau) := by
    have split : K*tau+(p-1)*(c*(q+1)+K*tau) ≤ p*(c*(q+1)+K*tau) := by
      obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
      rw [Nat.add_sub_cancel,Nat.succ_mul]
      omega
    have : p*(c*(q+1)+K*tau) = p*(c*q)+p*(c+K*tau) := by grind
    omega
  have two : 2*m*(p*(c*q)) ≤ c*N := by
    have := Nat.mul_le_mul_left c share
    rw [chunks] at this
    grind
  have three : 2*m*(p*(c+K*tau)) ≤ c*N :=
    Nat.le_trans long (Nat.le_mul_of_pos_left N cost)
  have four := Nat.mul_le_mul_left (2*m) one
  rw [Nat.mul_add,Nat.mul_add] at four
  have five : 2*(m*p*T) ≤ 2*((m+1)*c*N) := by grind
  omega

/-- **No ceiling.** For every number of workers and every ε there are a number of
    chunks and a stream length from which any greedy schedule reaches the speedup
    (1 - ε) p a / c, where a and c are the serial and the parallel cost per byte. -/
theorem no_ceiling (tau : Nat) (pos : 0 < p) (cost : 0 < dc+rc) {ε : Rat} (gap : 0 < ε) :
    ∃ K N, ∀ size : Nat → Nat, N ≤ total size K → (∀ k < K, size k ≤ total size K/K+1) →
      ∀ s, (bytePlan K tau dc rc size).Greedy p s →
        (1-ε)*((p*a : Nat) : Rat)/((dc+rc : Nat) : Rat) ≤
          speedup (a*total size K) ((bytePlan K tau dc rc size).makespan s) := by
  have count : 0 < ε.den := ε.den_pos
  refine ⟨2*ε.den*p,2*ε.den*(p*(dc+rc+2*ε.den*p*tau)),fun size long even s greedy => ?_⟩
  have time := long_stream pos cost rfl long even greedy
  have bytes : 0 < total size (2*ε.den*p) := by
    refine Nat.lt_of_lt_of_le ?_ long
    exact Nat.mul_pos (by omega) (Nat.mul_pos pos (by omega))
  have live : 0 < (bytePlan (2*ε.den*p) tau dc rc size).makespan s := by
    apply Plan.makespan_pos
    rw [bytePlan,chain_work,total_mul,total_mul]
    have := Nat.mul_pos cost bytes
    rw [Nat.add_mul] at this
    omega
  refine speedup_near gap cost live ?_
  have := Nat.mul_le_mul_left a time
  grind

/-- p workers are at most p times as fast as one, at the parallel cost per byte. -/
theorem rate_ceiling {s : Step → Nat} (ok : (bytePlan K tau dc rc size).Valid p s)
    (cost : 0 < dc+rc) : speedup (a*total size K) ((bytePlan K tau dc rc size).makespan s) ≤
      ((p*a : Nat) : Rat)/((dc+rc : Nat) : Rat) := by
  refine speedup_most cost ?_
  have law := Plan.work_law _ ok
  generalize (bytePlan K tau dc rc size).makespan s = T at law ⊢
  rw [bytePlan,chain_work,total_mul,total_mul] at law
  have part : (dc+rc)*total size K ≤ p*T := by
    rw [Nat.add_mul]
    omega
  have := Nat.mul_le_mul_left a part
  grind

/-- **Linear scaling.** On long streams some schedule reaches the speedup p a / c up to
    a factor 1 - ε, and none does better. -/
theorem linear_scaling (tau : Nat) (pos : 0 < p) (cost : 0 < dc+rc) {ε : Rat} (gap : 0 < ε) :
    ∃ K N, ∀ size : Nat → Nat, N ≤ total size K → (∀ k < K, size k ≤ total size K/K+1) →
      (∃ s, (bytePlan K tau dc rc size).Valid p s ∧
        (1-ε)*((p*a : Nat) : Rat)/((dc+rc : Nat) : Rat) ≤
          speedup (a*total size K) ((bytePlan K tau dc rc size).makespan s)) ∧
      ∀ s, (bytePlan K tau dc rc size).Valid p s →
        speedup (a*total size K) ((bytePlan K tau dc rc size).makespan s) ≤
          ((p*a : Nat) : Rat)/((dc+rc : Nat) : Rat) := by
  obtain ⟨K,N,fast⟩ := no_ceiling (a := a) tau pos cost gap
  refine ⟨K,N,fun size long even => ⟨?_,fun s ok => rate_ceiling ok cost⟩⟩
  obtain ⟨s,ok,greedy⟩ := chain_greedy pos K (fun _ => tau) (fun k => dc*size k) fun k => rc*size k
  exact ⟨s,ok,fast size long even s greedy⟩

/-- **Ceiling of any serial part.** If the jobs of one chain cost u / v per byte in
    total, no schedule on any number of workers is faster than a v / u. -/
theorem serial_ceiling {J : Type} {P : Plan J} {s : J → Nat} (ok : P.Valid p s) {path : List J}
    (inside : ∀ j ∈ path, j ∈ P.jobs) (linked : P.Linked path) {u v : Nat} (paid : 0 < u)
    (share : u*N ≤ v*(path.map P.cost).sum) :
    speedup (a*N) (P.makespan s) ≤ ((a*v : Nat) : Rat)/(u : Rat) := by
  refine speedup_most paid ?_
  have law := Nat.mul_le_mul_left v (P.chain_law ok inside linked)
  have := Nat.mul_le_mul_left a (Nat.le_trans share law)
  grind

/-- Windows handed from chunk to chunk cap the speedup at a S / tau when no chunk has
    more than S bytes. The bound does not depend on the number of workers. -/
theorem window_ceiling {s : Step → Nat} (ok : (bytePlan K tau dc rc size).Valid p s)
    (small : ∀ k < K, size k ≤ S) (paid : 0 < tau) :
    speedup (a*total size K) ((bytePlan K tau dc rc size).makespan s) ≤
      ((a*S : Nat) : Rat)/(tau : Rat) := by
  refine speedup_most paid ?_
  have floor := chain_floor ok
  rw [total_const] at floor
  have bytes : total size K ≤ K*S := by simpa using total_le small
  have := Nat.mul_le_mul_left (a*S) floor
  have := Nat.mul_le_mul_left (a*tau) bytes
  unfold bytePlan
  grind

/-- A writer that takes the chunks one after another at `wc` per byte caps the speedup
    at a / wc for every number of workers. -/
theorem writer_ceiling {wc : Nat} {s : Step → Nat}
    (ok : (chainPlan K (fun k => wc*size k) d r).Valid p s) (paid : 0 < wc) :
    speedup (a*total size K) ((chainPlan K (fun k => wc*size k) d r).makespan s) ≤
      (a : Rat)/(wc : Rat) := by
  refine speedup_most paid ?_
  have floor := chain_floor ok
  rw [total_mul] at floor
  have := Nat.mul_le_mul_left a floor
  grind

/-! ## Latency per worker -/

/-- One chunk per worker. After the last chunk is decoded the output is complete
    within one window step per worker and twice the longest resolution. -/
theorem group_latency {s : Step → Nat} (pos : 0 < p)
    (greedy : (chainPlan p (fun _ => tau) d r).Greedy p s)
    (decoded : ∀ k < p, (chainPlan p (fun _ => tau) d r).finish s (.decode k) ≤ t)
    (hr : ∀ k < p, r k ≤ rm) :
    (chainPlan p (fun _ => tau) d r).makespan s-t ≤ tau*p+2*rm := by
  have bound := merge_latency pos greedy decoded hr
  rw [total_const] at bound
  have rest : total r p ≤ p*rm := by simpa using total_le hr
  refine Nat.le_of_mul_le_mul_left ?_ pos
  refine Nat.le_trans bound ?_
  obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
  rw [Nat.add_sub_cancel]
  grind

/-- The same bound per worker: when a chunk resolves in at most q window steps, the
    latency is at most (1 + 2 q) tau for every worker. -/
theorem worker_latency {q : Nat} {s : Step → Nat} (pos : 0 < p)
    (greedy : (chainPlan p (fun _ => tau) d r).Greedy p s)
    (decoded : ∀ k < p, (chainPlan p (fun _ => tau) d r).finish s (.decode k) ≤ t)
    (hr : ∀ k < p, r k ≤ q*tau) :
    (chainPlan p (fun _ => tau) d r).makespan s-t ≤ (1+2*q)*tau*p := by
  refine Nat.le_trans (group_latency pos greedy decoded hr) ?_
  have : 2*(q*tau)*1 ≤ 2*(q*tau)*p := Nat.mul_le_mul_left _ pos
  grind

/-- **Rounds.** A long stream is decoded in R rounds, one after another. Every round has
    m p chunks with S bytes each. A chunk size proportional to the number of workers is
    enough for a constant part of the ideal speedup, and the latency behind the last
    decoded chunk of a round is a constant per worker. Neither depends on R. -/
theorem round_tradeoff {m b R : Nat} {s : Nat → Step → Nat} (pos : 0 < p) (count : 0 < m)
    (some : 0 < R) (full : 0 < S) (cost : 0 < dc+rc) (large : m*p*tau ≤ (dc+rc)*S)
    (small : (dc+rc)*S ≤ b*(tau*p))
    (greedy : ∀ i < R, (bytePlan (m*p) tau dc rc fun _ => S).Greedy p (s i)) :
    ((m*p*a : Nat) : Rat)/(((m+2)*(dc+rc) : Nat) : Rat) ≤ speedup (R*(a*(m*p*S)))
        (total (fun i => (bytePlan (m*p) tau dc rc fun _ => S).makespan (s i)) R) ∧
      ∀ i < R, ∀ t,
        (∀ k < m*p, (bytePlan (m*p) tau dc rc fun _ => S).finish (s i) (.decode k) ≤ t) →
          (bytePlan (m*p) tau dc rc fun _ => S).makespan (s i)-t ≤ (m+(m+1)*b)*tau*p := by
  constructor
  · have live (i : Nat) : 0 < (bytePlan (m*p) tau dc rc fun _ => S).makespan (s i) := by
      apply Plan.makespan_pos
      rw [bytePlan,chain_work,total_mul,total_mul,total_const]
      have := Nat.mul_pos cost (Nat.mul_pos (Nat.mul_pos count pos) full)
      rw [Nat.add_mul] at this
      omega
    rw [← total_const (a*(m*p*S)) R]
    refine speedup_rounds some (fun i _ => live i) fun i lt => ?_
    have time := byte_time pos (greedy i lt) (S := S) fun _ _ => Nat.le_refl _
    rw [total_const] at time
    refine speedup_least (Nat.mul_pos (by omega) cost) (live i) ?_
    generalize (bytePlan (m*p) tau dc rc fun _ => S).makespan (s i) = T at time ⊢
    generalize dc+rc = c at *
    have short : T ≤ (m+2)*(c*S) := by
      refine Nat.le_of_mul_le_mul_left ?_ pos
      refine Nat.le_trans time ?_
      obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
      rw [Nat.add_sub_cancel]
      have := Nat.mul_le_mul_left (u+1) large
      grind
    have := Nat.mul_le_mul_left (m*p*a) short
    grind
  · intro i lt t decoded
    have late := merge_latency (rm := rc*S) pos (greedy i lt) decoded fun _ _ => Nat.le_refl _
    rw [total_const,total_const] at late
    refine Nat.le_of_mul_le_mul_left ?_ pos
    refine Nat.le_trans late ?_
    have part : rc*S ≤ b*(tau*p) :=
      Nat.le_trans (Nat.mul_le_mul_right S (Nat.le_add_left ..)) small
    generalize rc*S = one at part
    obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
    rw [Nat.add_sub_cancel]
    have := Nat.mul_le_mul_left (m*(u+1)+(u+1)) part
    grind

end RCompress.Workers
