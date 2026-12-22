import RCompress.Cost.ParallelScan

/-!
Cost of a parallel decode whose windows come from a tree.

There are 2^e chunks, some of which may be empty. Node (l,i) covers the chunks
from i 2^l up to (i+1) 2^l. The up sweep combines the maps of two halves. The
down sweep gives every node the window in front of it: the left half has the
window of its parent, the right half applies the map of the left half to it.
Compared with a serial chain the number of window steps doubles, and the longest
path holds 2 e of them instead of 2^e.
-/
namespace RCompress.Workers

variable {p e tau dm rm : Nat} {d r : Nat → Nat}

/-- Jobs of a parallel decode with a tree of windows. -/
inductive Node where
  | decode (k : Nat)
  /-- The map of node (l+1,i) from the maps of its halves. -/
  | join (l i : Nat)
  /-- The window in front of node (l,i). -/
  | before (l i : Nat)
  | resolve (k : Nat)
  deriving DecidableEq, Repr

/-- The job that yields the map of node (l,i). -/
def mapOf : Nat → Nat → Node
  | 0, k => .decode k
  | l+1, i => .join l i

def treeJobs (e : Nat) : List Node :=
  (List.range (2^e)).map .decode ++
    ((List.range e).flatMap (fun l => (List.range (2^(e-1-l))).map (.join l)) ++
      ((List.range (e+1)).flatMap (fun l => (List.range (2^(e-l))).map (.before l)) ++
        (List.range (2^e)).map .resolve))

theorem tree_mem {j : Node} : j ∈ treeJobs e ↔
    (∃ k < 2^e, j = .decode k) ∨ (∃ l < e, ∃ i < 2^(e-1-l), j = .join l i) ∨
      (∃ l ≤ e, ∃ i < 2^(e-l), j = .before l i) ∨ ∃ k < 2^e, j = .resolve k := by
  simp only [treeJobs,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range,
    Nat.lt_succ_iff,eq_comm (a := j)]

theorem layers_once {f : Nat → Nat → Node} (inj : ∀ l i m j, f l i = f m j → l = m ∧ i = j)
    (width : Nat → Nat) (n : Nat) :
    ((List.range n).flatMap fun l => (List.range (width l)).map (f l)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun l _ => ?_,?_⟩
  · exact map_once (fun i j eq => (inj _ _ _ _ eq).2) List.nodup_range
  · refine List.nodup_range.imp fun {l m} ne x left y right eq => ?_
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp right
    exact ne (inj _ _ _ _ eq).1

theorem tree_once (e : Nat) : (treeJobs e).Nodup := by
  rw [treeJobs,List.nodup_append,List.nodup_append,List.nodup_append]
  refine ⟨map_once (by simp) List.nodup_range,⟨layers_once (by simp) _ _,
    ⟨layers_once (by simp) _ _,map_once (by simp) List.nodup_range,?_⟩,?_⟩,?_⟩
  all_goals
    intro x left y right eq
    simp only [List.mem_append,List.mem_map,List.mem_flatMap] at left right
    grind

theorem half {l : Nat} (lt : l < e) : 2^(e-l) = 2*2^(e-1-l) := by
  rw [show e-l = (e-1-l)+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem map_mem {l i : Nat} (le : l ≤ e) (lt : i < 2^(e-l)) : mapOf l i ∈ treeJobs e := by
  cases l with
  | zero => exact tree_mem.mpr (.inl ⟨i,lt,rfl⟩)
  | succ l =>
    exact tree_mem.mpr (.inr (.inl ⟨l,le,i,by rwa [show e-1-l = e-(l+1) by omega],rfl⟩))

def nodeCost (tau : Nat) (d r : Nat → Nat) : Node → Nat
  | .decode k => d k
  | .join _ _ => tau
  | .before _ i => if i%2 = 1 then tau else 0
  | .resolve k => r k

def nodeNeeds (e : Nat) : Node → List Node
  | .decode _ => []
  | .join l i => [mapOf l (2*i),mapOf l (2*i+1)]
  | .before l i =>
    if l = e then [] else .before (l+1) (i/2) :: if i%2 = 1 then [mapOf l (i-1)] else []
  | .resolve k => [.decode k,.before 0 k]

def nodeRank (e : Nat) : Node → Nat
  | .decode _ => 0
  | .join l _ => l+1
  | .before l _ => 2*e+2-l
  | .resolve _ => 2*e+3

theorem map_rank (e l i : Nat) : nodeRank e (mapOf l i) = l := by cases l <;> rfl

def treePlan (e tau : Nat) (d r : Nat → Nat) : Plan Node where
  jobs := treeJobs e
  cost := nodeCost tau d r
  needs := nodeNeeds e
  rank := nodeRank e
  closed j mem i need := by
    rcases tree_mem.mp mem with ⟨k,_,rfl⟩ | ⟨l,lt,i',small,rfl⟩ | ⟨l,le,i',small,rfl⟩ | ⟨k,lt,rfl⟩
    · contradiction
    · have double := half lt
      simp only [nodeNeeds,List.mem_cons,List.not_mem_nil,or_false] at need
      rcases need with rfl | rfl
      · exact ⟨map_mem (by omega) (by omega),by rw [map_rank];simp [nodeRank]⟩
      · exact ⟨map_mem (by omega) (by omega),by rw [map_rank];simp [nodeRank]⟩
    · simp only [nodeNeeds] at need
      split at need
      · contradiction
      next inner =>
        have double := half (show l < e by omega)
        rcases List.mem_cons.mp need with rfl | more
        · refine ⟨tree_mem.mpr (.inr (.inr (.inl ⟨l+1,by omega,_,?_,rfl⟩))),?_⟩
          · rw [show e-(l+1) = e-1-l by omega]
            omega
          · simp only [nodeRank];omega
        · split at more
          · rw [List.mem_singleton.mp more]
            exact ⟨map_mem le (by omega),by rw [map_rank];simp only [nodeRank];omega⟩
          · contradiction
    · simp only [nodeNeeds,List.mem_cons,List.not_mem_nil,or_false] at need
      rcases need with rfl | rfl
      · exact ⟨tree_mem.mpr (.inl ⟨k,lt,rfl⟩),by simp [nodeRank]⟩
      · exact ⟨tree_mem.mpr (.inr (.inr (.inl ⟨0,by omega,k,lt,rfl⟩))),by simp [nodeRank]⟩

/-- The tree plan has a valid greedy schedule on any number of workers. -/
theorem tree_greedy (pos : 0 < p) (e tau : Nat) (d r : Nat → Nat) :
    ∃ s, (treePlan e tau d r).Valid p s ∧ (treePlan e tau d r).Greedy p s :=
  (treePlan e tau d r).exists_greedy pos (tree_once e)

/-! ## Work -/

theorem sum_flat {J : Type} (f : Nat → List J) (g : J → Nat) (n : Nat) :
    (((List.range n).flatMap f).map g).sum = total (fun l => ((f l).map g).sum) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,ih,total_succ]
    simp

theorem total_shift (f : Nat → Nat) (n : Nat) : total f (n+1) = f 0+total (fun l => f (l+1)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ,ih,total_succ,Nat.add_assoc]

/-- The number of inner nodes. -/
theorem inner_nodes (e : Nat) : total (fun l => 2^(e-1-l)) e+1 = 2^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have same : (fun l => 2^(e+1-1-(l+1))) = fun l => 2^(e-1-l) := by
      funext l
      rw [show e+1-1-(l+1) = e-1-l by omega]
    rw [total_shift,same,Nat.add_assoc,ih,show e+1-1-0 = e by omega,Nat.pow_succ]
    omega

theorem odd_sum (tau n : Nat) : total (fun i => if i%2 = 1 then tau else 0) (2*n) = n*tau := by
  induction n with
  | zero => simp
  | succ n ih =>
    have next := Nat.add_mul n 1 tau
    rw [show 2*(n+1) = 2*n+1+1 by omega,total_succ,total_succ,ih,
      ite_eq_right (by omega),ite_eq_left (by omega)]
    omega

theorem end_sum {f : Nat → Node} {g : Nat → Nat} (same : ∀ k, nodeCost tau d r (f k) = g k) :
    (((List.range (2^e)).map f).map (nodeCost tau d r)).sum = total g (2^e) := by
  rw [List.map_map,total]
  congr 1
  exact List.map_congr_left fun k _ => same k

theorem tree_split (e tau : Nat) (d r : Nat → Nat) : (treePlan e tau d r).work =
    total d (2^e)+((((List.range e).flatMap fun l => (List.range (2^(e-1-l))).map
      (Node.join l)).map (nodeCost tau d r)).sum+((((List.range (e+1)).flatMap fun l =>
        (List.range (2^(e-l))).map (Node.before l)).map (nodeCost tau d r)).sum+
          total r (2^e))) := by
  change ((treeJobs e).map (nodeCost tau d r)).sum = _
  rw [treeJobs,List.map_append,List.sum_append,List.map_append,List.sum_append,List.map_append,
    List.sum_append,end_sum (f := .decode) (g := d) fun _ => rfl,
    end_sum (f := .resolve) (g := r) fun _ => rfl]

/-- The tree has less than two window steps per chunk. -/
theorem tree_work (e tau : Nat) (d r : Nat → Nat) :
    (treePlan e tau d r).work ≤ total d (2^e)+total r (2^e)+2*2^e*tau := by
  have joins : (((List.range e).flatMap fun l => (List.range (2^(e-1-l))).map
      (Node.join l)).map (nodeCost tau d r)).sum ≤ 2^e*tau := by
    rw [sum_flat]
    have one (l : Nat) : (((List.range (2^(e-1-l))).map (Node.join l)).map
        (nodeCost tau d r)).sum = tau*2^(e-1-l) := by
      rw [List.map_map,Nat.mul_comm]
      exact total_const tau _
    simp only [one]
    rw [total_mul,← inner_nodes e,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have downs : (((List.range (e+1)).flatMap fun l => (List.range (2^(e-l))).map
      (Node.before l)).map (nodeCost tau d r)).sum ≤ 2^e*tau := by
    rw [sum_flat]
    have one (l : Nat) : (((List.range (2^(e-l))).map (Node.before l)).map
        (nodeCost tau d r)).sum = total (fun i => if i%2 = 1 then tau else 0) (2^(e-l)) := by
      rw [List.map_map]
      rfl
    simp only [one]
    have top : total (fun i => if i%2 = 1 then tau else 0) (2^(e-e)) = 0 := by simp
    rw [total_succ,top,Nat.add_zero]
    have each : total (fun l => total (fun i => if i%2 = 1 then tau else 0) (2^(e-l))) e ≤
        total (fun l => tau*2^(e-1-l)) e :=
      total_le fun l lt => by rw [half lt,odd_sum,Nat.mul_comm];exact Nat.le_refl _
    refine Nat.le_trans each ?_
    rw [total_mul,← inner_nodes e,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  rw [tree_split,Nat.mul_assoc]
  omega

/-! ## Time -/

/-- **Time with a tree of windows.** The longest path holds two window steps per level
    and no term that grows with the number of chunks. -/
theorem tree_time {s : Node → Nat} (pos : 0 < p) (greedy : (treePlan e tau d r).Greedy p s)
    (hd : ∀ k < 2^e, d k ≤ dm) (hr : ∀ k < 2^e, r k ≤ rm) :
    p*(treePlan e tau d r).makespan s ≤
      total d (2^e)+total r (2^e)+2*2^e*tau+(p-1)*(dm+2*e*tau+rm) := by
  let level : Node → Nat
    | .decode _ => dm
    | .join l _ => dm+(l+1)*tau
    | .before l _ => dm+(2*e-l)*tau
    | .resolve _ => dm+2*e*tau+rm
  have mapLevel (l i : Nat) : level (mapOf l i) ≤ dm+l*tau := by cases l <;> simp [mapOf,level]
  have grow {x y : Nat} (le : x+1 ≤ y) : x*tau+tau ≤ y*tau := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right tau le
  have lev : (treePlan e tau d r).Level s 0 level := by
    intro j mem _
    rcases tree_mem.mp mem with ⟨k,lt,rfl⟩ | ⟨l,lt,i,small,rfl⟩ | ⟨l,le,i,small,rfl⟩ | ⟨k,lt,rfl⟩
    · exact ⟨hd k lt,fun i none => absurd none List.not_mem_nil⟩
    · refine ⟨by simp only [treePlan,nodeCost,level,Nat.succ_mul];omega,fun i' need _ => ?_⟩
      simp only [treePlan,nodeNeeds,List.mem_cons,List.not_mem_nil,or_false] at need
      have a := mapLevel l (2*i)
      have b := mapLevel l (2*i+1)
      have := grow (Nat.le_refl (l+1))
      rcases need with rfl | rfl <;> simp only [treePlan,nodeCost] <;>
        (change _ ≤ dm+(l+1)*tau;omega)
    · have cost : (treePlan e tau d r).cost (.before l i) ≤ tau := by
        simp only [treePlan,nodeCost];split <;> omega
      by_cases top : l = e
      · subst top
        have zero : i = 0 := by simpa using small
        subst zero
        refine ⟨by simp [treePlan,nodeCost],fun i' need _ => ?_⟩
        simp [treePlan,nodeNeeds] at need
      · have := grow (show (2*e-(l+1))+1 ≤ 2*e-l by omega)
        have low := grow (show l+1 ≤ 2*e-l by omega)
        refine ⟨by change _ ≤ dm+(2*e-l)*tau;omega,fun i' need _ => ?_⟩
        simp only [treePlan,nodeNeeds,ite_eq_right top] at need
        rcases List.mem_cons.mp need with rfl | more
        · change dm+(2*e-(l+1))*tau+_ ≤ dm+(2*e-l)*tau
          omega
        · split at more
          · rw [List.mem_singleton.mp more]
            have := mapLevel l (i-1)
            change _ ≤ dm+(2*e-l)*tau
            omega
          · contradiction
    · have := hr k lt
      refine ⟨by simp only [treePlan,nodeCost,level];omega,fun i' need _ => ?_⟩
      simp only [treePlan,nodeNeeds,List.mem_cons,List.not_mem_nil,or_false] at need
      rcases need with rfl | rfl <;> simp only [treePlan,nodeCost,level,Nat.sub_zero] <;> omega
  have most : ∀ j ∈ (treePlan e tau d r).jobs, level j ≤ dm+2*e*tau+rm := by
    intro j mem
    rcases tree_mem.mp mem with ⟨k,lt,rfl⟩ | ⟨l,lt,i,small,rfl⟩ | ⟨l,le,i,small,rfl⟩ | ⟨k,lt,rfl⟩
    · simp only [level];omega
    · have := Nat.mul_le_mul_right tau (show l+1 ≤ 2*e by omega)
      simp only [level];omega
    · have := Nat.mul_le_mul_right tau (show 2*e-l ≤ 2*e by omega)
      simp only [level];omega
    · simp only [level];omega
  have bound := (treePlan e tau d r).greedy_makespan pos greedy lev most
  have all := Nat.le_trans ((treePlan e tau d r).left_work (s := s) 0) (tree_work e tau d r)
  rw [Nat.sub_zero] at bound
  omega

/-! ## Chunks of a fixed size -/

open TreeScan

theorem square_pow (e : Nat) : e*e ≤ 2^(e+1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have small : e+1 ≤ 2^e := Nat.lt_two_pow_self
    have := Nat.pow_succ (m := 2) (n := e)
    have := Nat.pow_succ (m := 2) (n := e+1)
    have : (e+1)*(e+1) = e*e+2*e+1 := by grind
    omega

/-- The least tree is at most twice as wide as the chunk count. -/
theorem levels_wide {k : Nat} (many : 1 ≤ k) : 2^levels (k+1) ≤ 2*k := by
  generalize eq : levels (k+1) = e
  cases e with
  | zero => simp;omega
  | succ e =>
    have : ¬k+1 ≤ 2^e := fun le => by have := levels_le.mpr le;omega
    rw [Nat.pow_succ]
    omega

theorem levels_square (k : Nat) : levels (k+1)*levels (k+1) ≤ 4*(k+1) := by
  cases k with
  | zero => decide
  | succ k =>
    have := square_pow (levels (k+1+1))
    have := levels_wide (show 1 ≤ k+1 by omega)
    rw [Nat.pow_succ] at *
    omega

/-- Levels grow slower than any part of the length. -/
theorem levels_slow {M k n : Nat} (le : k ≤ n) (large : 8*(M*M) ≤ n) (long : 0 < n) :
    M*levels (k+1) ≤ n := by
  have square := Nat.mul_le_mul_left (M*M) (levels_square k)
  have grow : (M*M)*(4*(k+1)) ≤ (M*M)*(4*(2*n)) := Nat.mul_le_mul_left _ (by omega)
  have most := Nat.mul_le_mul_right n large
  refine Nat.mul_self_le_mul_self_iff.mp ?_
  grind

/-- **No ceiling at a fixed chunk size.** With a tree the chunks may keep S bytes. A
    window then costs 4 tau / S per byte, and any number of workers can be used. A
    serial chain at the same chunk size has the ceiling of `window_ceiling`. -/
theorem tree_scales {a dc rc S : Nat} (tau : Nat) (pos : 0 < p) (cost : 0 < dc+rc)
    (full : 0 < S) {ε : Rat} (gap : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ size : Nat → Nat, total size (2^levels (n/S+1)) = n →
      (∀ k < 2^levels (n/S+1), size k ≤ S) →
        ∀ s, (treePlan (levels (n/S+1)) tau (fun k => dc*size k) fun k => rc*size k).Greedy p s →
          (1-ε)*((p*a*S : Nat) : Rat)/(((dc+rc)*S+4*tau : Nat) : Rat) ≤ speedup (a*n)
            ((treePlan (levels (n/S+1)) tau (fun k => dc*size k)
              fun k => rc*size k).makespan s) := by
  let m := ε.den
  let M := 4*(m*S*p*tau)
  let A := m*S*p*((dc+rc)*S)
  refine ⟨S+2*A+8*(M*M)+1,fun n large size bytes most s greedy => ?_⟩
  have chunks : 1 ≤ n/S := (Nat.one_le_div_iff full).mpr (by omega)
  have wide := levels_wide chunks
  have slow : M*levels (n/S+1) ≤ n := levels_slow (Nat.div_le_self n S) (by omega) (by omega)
  have share : S*(n/S) ≤ n := Nat.mul_div_le n S
  generalize levels (n/S+1) = e at *
  have time := tree_time (dm := dc*S) (rm := rc*S) pos greedy
    (fun k lt => Nat.mul_le_mul_left dc (most k lt)) fun k lt => Nat.mul_le_mul_left rc (most k lt)
  have live : 0 < (treePlan e tau (fun k => dc*size k) fun k => rc*size k).makespan s := by
    apply Plan.makespan_pos
    have := Nat.mul_pos cost (show 0 < n by omega)
    rw [Nat.add_mul] at this
    rw [tree_split,total_mul,total_mul,bytes]
    omega
  rw [total_mul,total_mul,bytes] at time
  refine speedup_near gap (by have := Nat.mul_pos cost full;omega) live ?_
  generalize (treePlan e tau (fun k => dc*size k) fun k => rc*size k).makespan s = T at *
  generalize 2^e = w at *
  have one : p*T ≤ (dc+rc)*n+2*w*tau+p*((dc+rc)*S+2*e*tau) := by
    have : (p-1)*(dc*S+2*e*tau+rc*S) ≤ p*(dc*S+2*e*tau+rc*S) :=
      Nat.mul_le_mul_right _ (Nat.sub_le ..)
    grind
  have two : S*w ≤ 2*n := by
    have := Nat.mul_le_mul_left S wide
    grind
  have three : m*(S*(p*T)) ≤ m*(((dc+rc)*S+4*tau)*n)+(A+m*S*p*(2*e*tau)) := by
    have := Nat.mul_le_mul_left (m*S) one
    have := Nat.mul_le_mul_left (2*m*tau) two
    simp only [A]
    grind
  have four : 2*(A+m*S*p*(2*e*tau)) ≤ 2*n := by
    simp only [M] at slow
    have : 4*(m*S*p*tau)*e = 2*(m*S*p*(2*e*tau)) := by grind
    omega
  have five : n ≤ ((dc+rc)*S+4*tau)*n :=
    Nat.le_mul_of_pos_left n (by have := Nat.mul_pos cost full;omega)
  have six : m*(S*(p*T)) ≤ (m+1)*(((dc+rc)*S+4*tau)*n) := by
    rw [Nat.succ_mul]
    omega
  have := Nat.mul_le_mul_left a six
  change m*(p*a*S)*T ≤ (m+1)*((dc+rc)*S+4*tau)*(a*n)
  grind

end RCompress.Workers
