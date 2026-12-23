import RCompress.Cost.ParallelScan

/-!
Blocks of bounded size with a serial front.

In bzip2 a block holds at most 900 000 bytes, so the work of one job is bounded. Every
block costs c per byte in total. The front takes the blocks one after another. It
compares positions, adds a length and folds a checksum, at cost tau for every block.

The module gives the condition under which the front does not matter. It is a bound for
the number of workers at a given block size, not for the length of the input.
-/
namespace RCompress.Workers

variable {p K tau dc rc a S m : Nat} {size : Nat → Nat}

/-- **Every worker counts.** Let the input hold at least m full blocks for each worker, and
    let its K blocks be half full on average. While the front needs less for 2 m p blocks
    than one worker for one, every greedy schedule reaches the part m / (m+2) of the
    speedup p a / c. Here a is the serial cost per byte, and c = dc + rc the parallel one. -/
theorem blocks_rate {s : Step → Nat} (pos : 0 < p) (cost : 0 < dc+rc) (full : 0 < S)
    (count : 0 < m) (long : m*p*S ≤ total size K) (filled : K*S ≤ 2*total size K)
    (light : 2*(m*p*tau) ≤ (dc+rc)*S) (most : ∀ k < K, size k ≤ S)
    (greedy : (bytePlan K tau dc rc size).Greedy p s) :
    ((m*p*a : Nat) : Rat)/(((m+2)*(dc+rc) : Nat) : Rat) ≤
      speedup (a*total size K) ((bytePlan K tau dc rc size).makespan s) := by
  have time := byte_time pos greedy most
  have bytes : 0 < total size K :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos count pos) full) long
  have live : 0 < (bytePlan K tau dc rc size).makespan s := by
    apply Plan.makespan_pos
    rw [bytePlan,chain_work,total_mul,total_mul]
    have := Nat.mul_pos cost bytes
    rw [Nat.add_mul] at this
    omega
  refine speedup_least (Nat.mul_pos (by omega) cost) live ?_
  generalize (bytePlan K tau dc rc size).makespan s = T at time ⊢
  generalize total size K = N at *
  generalize dc+rc = c at *
  have one : p*T ≤ c*N+p*(c*S)+p*(K*tau) := by
    obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
    rw [Nat.add_sub_cancel] at time
    grind
  have two : m*(p*(c*S)) ≤ c*N := by
    have := Nat.mul_le_mul_left c long
    grind
  have three : m*(p*(K*tau)) ≤ c*N := by
    have left := Nat.mul_le_mul_left K light
    have right := Nat.mul_le_mul_left c filled
    have : 2*(m*(p*(K*tau))) ≤ 2*(c*N) := by grind
    omega
  have four : m*(p*T) ≤ (m+2)*(c*N) := by
    have := Nat.mul_le_mul_left m one
    grind
  have := Nat.mul_le_mul_left a four
  grind

end RCompress.Workers
