import RCompress.Cost.ChainFirst

/-!
Time of one frame of blocks on p workers.

Independent blocks are jobs without needs. The time is at most the work divided by
p plus one block, and the speedup grows with p as long as the frame grows with p.

A checksum of the whole content is a chain through all blocks. It costs h per byte
next to d per byte for the decoder. No number of workers is then faster than
1 + d / h serial decoders.

Linked blocks need the window of the part in front of them. The chain decodes the
bytes in front of the planes of a part and then computes the last window of the
part. The bytes that it decodes itself are the serial part of the work.

All costs are parameters. Nothing here is a measurement, and memory bandwidth is
not part of the model.
-/
namespace RCompress.Workers

variable {p K S d h tau c dc rc : Nat} {sizes : List Nat} {size head body : Nat → Nat}

/-! ## Independent blocks -/

/-- One job for each block at `d` per byte. -/
def blockPlan (d : Nat) (sizes : List Nat) : Plan Nat := loose (sizes.map (d*·))

theorem block_work (d : Nat) (sizes : List Nat) : (blockPlan d sizes).work = d*sizes.sum := by
  rw [blockPlan,loose_work]
  induction sizes with
  | nil => rfl
  | cons n sizes ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add]

/-- **Independent blocks.** Workers that take the next block when they are idle need the
    work divided by p and at most one block more. -/
theorem block_time {s : Nat → Nat} (pos : 0 < p) (greedy : (blockPlan d sizes).Greedy p s)
    (most : ∀ n ∈ sizes, n ≤ S) :
    p*(blockPlan d sizes).makespan s ≤ d*sizes.sum+(p-1)*(d*S) := by
  have bound := list_scheduling (longest := d*S) pos greedy fun n mem => by
    obtain ⟨m,here,rfl⟩ := List.mem_map.mp mem
    exact Nat.mul_le_mul_left d (most m here)
  have work := block_work d sizes
  rw [blockPlan,loose_work] at work
  rw [work] at bound
  exact bound

/-- The same bound for the time itself. -/
theorem block_share {s : Nat → Nat} (pos : 0 < p) (greedy : (blockPlan d sizes).Greedy p s)
    (most : ∀ n ∈ sizes, n ≤ S) :
    ((blockPlan d sizes).makespan s : Rat) ≤ ((d*sizes.sum : Nat) : Rat)/(p : Rat)+(d*S : Nat) := by
  have p' : (0 : Rat) < p := by exact_mod_cast pos
  have time : (p*(blockPlan d sizes).makespan s : Rat) ≤
      ((d*sizes.sum : Nat) : Rat)+(p : Rat)*((d*S : Nat) : Rat) := by
    exact_mod_cast Nat.le_trans (block_time pos greedy most)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _)
  generalize ((blockPlan d sizes).makespan s : Rat) = T at *
  generalize ((d*sizes.sum : Nat) : Rat) = W at *
  generalize ((d*S : Nat) : Rat) = J at *
  have : T-J ≤ W/p := (le_div p').mpr (by grind)
  grind

theorem over_one (x : Rat) : x/((1 : Nat) : Rat) = x := by
  rw [Rat.div_def,show ((1 : Nat) : Rat)⁻¹ = 1 by decide +kernel,Rat.mul_one]

/-- No schedule on p workers is more than p times as fast as one worker. -/
theorem block_most {s : Nat → Nat} (ok : (blockPlan d sizes).Valid p s) :
    speedup (d*sizes.sum) ((blockPlan d sizes).makespan s) ≤ (p : Rat) := by
  have law := Plan.work_law _ ok
  rw [block_work] at law
  have most := speedup_most (x := p) (y := 1) Nat.one_pos (by simpa using law)
  rwa [over_one] at most

/-- **The speedup grows with p.** A frame with (p-1) S / ε bytes in blocks of at most S
    bytes is enough for the speedup (1 - ε) p. -/
theorem block_scales {s : Nat → Nat} {ε : Rat} (gap : 0 < ε) (pos : 0 < p) (paid : 0 < d)
    (some : 0 < sizes.sum) (most : ∀ n ∈ sizes, n ≤ S) (long : ε.den*((p-1)*S) ≤ sizes.sum)
    (greedy : (blockPlan d sizes).Greedy p s) :
    (1-ε)*(p : Rat) ≤ speedup (d*sizes.sum) ((blockPlan d sizes).makespan s) := by
  have live : 0 < (blockPlan d sizes).makespan s := by
    apply Plan.makespan_pos
    rw [block_work]
    exact Nat.mul_pos paid some
  have near := speedup_near (x := p) (y := 1) gap Nat.one_pos live (n := d*sizes.sum) (by
    have time := Nat.mul_le_mul_left ε.den (block_time pos greedy most)
    have extra := Nat.mul_le_mul_left d long
    grind)
  rwa [over_one] at near

/-- **No upper limit.** For every bound x there are a number of workers and a length from
    which every frame with blocks of at most S bytes is decoded x times as fast. -/
theorem block_unbounded (S x : Nat) (paid : 0 < d) : ∃ p N, ∀ sizes : List Nat,
    N ≤ sizes.sum → (∀ n ∈ sizes, n ≤ S) → ∀ s, (blockPlan d sizes).Greedy p s →
      (x : Rat) ≤ speedup (d*sizes.sum) ((blockPlan d sizes).makespan s) := by
  refine ⟨2*x+2,2*((2*x+1)*S)+1,fun sizes long most s greedy => ?_⟩
  have half : ((1 : Rat)/2).den = 2 := by decide +kernel
  have fast := block_scales (ε := 1/2) (by decide +kernel) (by omega) paid (by omega) most
    (by rw [half]; exact Nat.le_of_succ_le long) greedy
  refine Rat.le_trans ?_ fast
  rw [Rat.natCast_add,Rat.natCast_mul]
  grind

/-! ## A checksum of the whole content -/

/-- Blocks are decoded at `d` per byte in any order. The checksum takes them one after
    another at `h` per byte. -/
def checkedPlan (K d h : Nat) (size : Nat → Nat) : Plan Step :=
  chainPlan K (fun k => h*size k) (fun k => d*size k) fun _ => 0

/-- No schedule on any number of workers ends before the chain. -/
theorem checksum_floor {s : Step → Nat} (ok : (checkedPlan K d h size).Valid p s) :
    h*total size K ≤ (checkedPlan K d h size).makespan s := by
  have floor := chain_floor ok
  rwa [total_mul] at floor

/-- **The checksum is a ceiling.** The serial decoder pays d + h per byte. No number of
    workers is more than 1 + d / h times as fast. -/
theorem checksum_ceiling {s : Step → Nat} (ok : (checkedPlan K d h size).Valid p s)
    (paid : 0 < h) : speedup ((d+h)*total size K) ((checkedPlan K d h size).makespan s) ≤
      1+(d : Rat)/(h : Rat) := by
  have h' : (h : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt paid
  have most := writer_ceiling (a := d+h) ok paid
  refine Rat.le_trans most ?_
  rw [Rat.natCast_add]
  grind

/-- Greedy workers need the chain, their share of the decoding and at most one block. -/
theorem checksum_time {s : Step → Nat} (pos : 0 < p)
    (greedy : (checkedPlan K d h size).Greedy p s) (most : ∀ k < K, size k ≤ S) :
    p*(checkedPlan K d h size).makespan s ≤ (d+p*h)*total size K+(p-1)*(d*S) := by
  have bound := chain_time (dm := d*S) (rm := 0) pos greedy
    (fun k lt => Nat.mul_le_mul_left d (most k lt)) fun _ _ => Nat.le_refl _
  rw [total_mul,total_mul,total_const] at bound
  unfold checkedPlan
  obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
  rw [Nat.add_sub_cancel] at *
  grind

/-- **How many workers are enough.** From d / h workers on the time is at most twice the
    chain plus one block. More workers cannot even halve it. -/
theorem checksum_enough {s : Step → Nat} (pos : 0 < p)
    (greedy : (checkedPlan K d h size).Greedy p s) (most : ∀ k < K, size k ≤ S)
    (many : d ≤ p*h) : (checkedPlan K d h size).makespan s ≤ 2*(h*total size K)+d*S := by
  refine Nat.le_of_mul_le_mul_left ?_ pos
  refine Nat.le_trans (checksum_time pos greedy most) ?_
  have one := Nat.mul_le_mul_right (total size K) many
  have two : (p-1)*(d*S) ≤ p*(d*S) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  grind

/-! ## Linked blocks -/

/-- Linked blocks in K parts. Part k is decoded into planes except for its head, which the
    chain decodes with the window at `c` per byte. The window behind a part has a fixed
    size and costs `tau`. -/
def linkedPlan (K tau c dc rc : Nat) (head body : Nat → Nat) : Plan Step :=
  chainPlan K (fun k => tau+c*head k) (fun k => dc*body k) fun k => rc*body k

/-- Parts whose planes start at the first byte are the known plan. -/
theorem linked_plain (K tau c dc rc : Nat) (size : Nat → Nat) :
    linkedPlan K tau c dc rc (fun _ => 0) size = bytePlan K tau dc rc size := rfl

theorem linked_chain (K tau c : Nat) (head : Nat → Nat) :
    total (fun k => tau+c*head k) K = K*tau+c*total head K := by
  induction K with
  | zero => simp
  | succ K ih => rw [total_succ,total_succ,ih]; grind

/-- **Linked blocks.** The planes are divided among the workers. One window for each part and
    all heads are serial. -/
theorem linked_time {s : Step → Nat} (pos : 0 < p)
    (greedy : (linkedPlan K tau c dc rc head body).Greedy p s) (most : ∀ k < K, body k ≤ S) :
    p*(linkedPlan K tau c dc rc head body).makespan s ≤ (dc+rc)*total body K+
      (K*tau+c*total head K)+(p-1)*((dc+rc)*S+(K*tau+c*total head K)) := by
  have bound := chain_time (dm := dc*S) (rm := rc*S) pos greedy
    (fun k lt => Nat.mul_le_mul_left dc (most k lt)) fun k lt => Nat.mul_le_mul_left rc (most k lt)
  rw [total_mul,total_mul,linked_chain] at bound
  unfold linkedPlan
  rw [Nat.add_mul,Nat.add_mul]
  rw [show dc*S+rc*S+(K*tau+c*total head K) = dc*S+(K*tau+c*total head K)+rc*S by omega]
  exact bound

/-- **What the heads cost.** No number of workers decodes the heads faster than one does. -/
theorem linked_floor {s : Step → Nat} (ok : (linkedPlan K tau c dc rc head body).Valid p s) :
    K*tau+c*total head K ≤ (linkedPlan K tau c dc rc head body).makespan s := by
  have floor := chain_floor ok
  rwa [linked_chain] at floor

/-- **The front first.** All starts are known, so a worker can prefer the first k parts. If no
    job of a later part starts while a job of these parts is ready, their output is complete
    within the time that one worker needs for the same jobs. -/
theorem front_first {k : Nat} {w d r : Nat → Nat} {s : Step → Nat} (pos : 0 < p) (le : k ≤ K)
    (ok : (chainPlan K w d r).Valid p s) (greedy : (chainPlan K w d r).Greedy p s)
    (rule : ∀ i ∈ (chainPlan K w d r).jobs, i ∉ (chainPlan k w d r).jobs →
      ∀ j ∈ (chainPlan k w d r).jobs, s i < s j →
        ∃ m ∈ (chainPlan K w d r).needs j, s i < (chainPlan K w d r).finish s m) :
    ∀ j ∈ (chainPlan k w d r).jobs,
      (chainPlan K w d r).finish s j ≤ total d k+total r k+total w k := by
  intro e mem
  have bound := (chainPlan K w d r).chain_first (path := (chainPlan k w d r).jobs)
    (after := (chainPlan K w d r).needs) (order := (chainPlan K w d r).rank) pos ok greedy
    (fun j on => by
      obtain ⟨m,lt,is⟩ := chain_mem.mp on
      exact chain_mem.mpr ⟨m,by omega,is⟩)
    (fun _ _ _ need => need) (fun j on i need => (chainPlan k w d r).closed j on i need) rule e mem
  have work := chain_work k w d r
  change _ ≤ (chainPlan k w d r).work at bound
  omega

end RCompress.Workers
