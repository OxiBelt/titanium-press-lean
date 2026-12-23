import RCompress.Cost.TreeWindows

/-!
Cost of a parallel decode whose copies wait for the window.

Segment k has `size k` bytes. A worker reads it and writes its known bytes at cost
`d k` without anything from the other segments. `late k` of its bytes belong to
copies that wait. Running them costs `rc` for each byte.

If one pass runs all waiting copies in order, then this pass is a serial part. Its
share of the bytes caps the speedup for every number of workers. If only a window for
each segment passes through the serial chain, or if the windows come from a tree, then
every segment runs its waiting copies itself. The cost per byte stays the same and the
ceiling is gone.

The costs are parameters of the model of `ParallelScan`. Nothing here is a measurement,
and memory bandwidth is not part of the model.
-/
namespace RCompress.Workers

variable {p K tau a dc rc u v S : Nat} {size late d r : Nat → Nat} {f : Rat}

/-! ## The waiting copies in one serial pass -/

/-- The serial pass runs `late k` bytes of segment k behind those of segment k-1. The
    jobs `resolve` are what the workers may do behind it. They cost nothing if the pass
    runs all waiting copies. -/
def replayPlan (K rc : Nat) (d late r : Nat → Nat) : Plan Step :=
  chainPlan K (fun k => rc*late k) d r

theorem replay_floor {s : Step → Nat} (ok : (replayPlan K rc d late r).Valid p s) :
    rc*total late K ≤ (replayPlan K rc d late r).makespan s := by
  rw [← total_mul]
  exact chain_floor ok

/-- **Ceiling of one serial pass.** Let the pass replay at least the share f of all bytes
    at cost rc per byte, and let the serial decoder cost a per byte. Then no schedule is
    faster than a / (f rc), for any number of workers. In units of the serial decoder,
    a = 1 and rc = r, this is 1 / (f r). -/
theorem replay_ceiling {s : Step → Nat} (ok : (replayPlan K rc d late r).Valid p s)
    (paid : 0 < rc) (some_ : 0 < f) (share : f*(total size K : Rat) ≤ (total late K : Rat)) :
    speedup (a*total size K) ((replayPlan K rc d late r).makespan s) ≤ (a : Rat)/(f*rc) := by
  have floor := replay_floor ok
  generalize (replayPlan K rc d late r).makespan s = T at floor ⊢
  have rc' : (0 : Rat) < rc := by exact_mod_cast paid
  have unit : 0 < f*rc := Rat.mul_pos some_ rc'
  have floor' : (rc : Rat)*(total late K : Rat) ≤ T := by exact_mod_cast floor
  have a' : (0 : Rat) ≤ a := by exact_mod_cast Nat.zero_le a
  rw [le_div unit,speedup,Rat.natCast_mul]
  by_cases zero : T = 0
  · subst zero
    rw [show ((0 : Nat) : Rat) = 0 from rfl,Rat.div_def,Rat.inv_zero,Rat.mul_zero,Rat.zero_mul]
    exact a'
  · have T' : (0 : Rat) < T := by exact_mod_cast Nat.pos_of_ne_zero zero
    have pass : (rc : Rat)*(f*(total size K : Rat)) ≤ T :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left share (Rat.le_of_lt rc')) floor'
    have whole := Rat.mul_le_mul_of_nonneg_left pass a'
    have : (a : Rat)*(total size K : Rat)*(f*rc)/T ≤ a := by
      rw [div_le T']
      grind
    grind

/-- p workers do not beat the sum of all costs either. The two bounds together are the
    smaller one of p a / (dc + f rc) and a / (f rc). -/
theorem replay_work {s : Step → Nat}
    (ok : (replayPlan K rc (fun k => dc*size k) late r).Valid p s) :
    dc*total size K+rc*total late K ≤
      p*(replayPlan K rc (fun k => dc*size k) late r).makespan s := by
  have law := Plan.work_law _ ok
  rw [replayPlan,chain_work,total_mul,total_mul] at law
  rw [replayPlan]
  omega

/-! ## A window for each segment in the serial chain -/

/-- Only a window for each segment passes through the chain, at cost `tau`. Then every
    segment runs its waiting copies itself. The decoding cost includes the map from the
    last window of the segment to the window in front of it. -/
def latePlan (K tau rc : Nat) (d late : Nat → Nat) : Plan Step :=
  chainPlan K (fun _ => tau) d fun k => rc*late k

theorem late_time {s : Step → Nat} (pos : 0 < p)
    (greedy : (latePlan K tau rc (fun k => dc*size k) late).Greedy p s)
    (most : ∀ k < K, size k ≤ S) (part : ∀ k < K, late k ≤ size k) :
    p*(latePlan K tau rc (fun k => dc*size k) late).makespan s ≤
      dc*total size K+rc*total late K+K*tau+(p-1)*((dc+rc)*S+K*tau) := by
  have bound := chain_time (dm := dc*S) (rm := rc*S) pos greedy
    (fun k lt => Nat.mul_le_mul_left dc (most k lt))
    fun k lt => Nat.mul_le_mul_left rc (Nat.le_trans (part k lt) (most k lt))
  rw [total_mul,total_mul,total_const] at bound
  rw [latePlan,Nat.add_mul,show dc*S+rc*S+K*tau = dc*S+K*tau+rc*S by omega]
  exact bound

/-- A share as a fraction of natural numbers. -/
theorem share_fraction (least : 0 ≤ f) : ∃ u v : Nat, 0 < v ∧ f*(v : Rat) = u := by
  refine ⟨f.num.toNat,f.den,f.den_pos,?_⟩
  have num : ((f.num.toNat : Nat) : Int) = f.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr least)
  rw [mul_den]
  exact_mod_cast num.symm

theorem share_scaled {L N : Nat} (ratio : f*(v : Rat) = u) (share : (L : Rat) ≤ f*(N : Rat)) :
    v*L ≤ u*N := by
  have v' : (0 : Rat) ≤ v := by exact_mod_cast Nat.zero_le v
  have := Rat.mul_le_mul_of_nonneg_left share v'
  have : (v : Rat)*L ≤ u*N := by grind
  exact_mod_cast this

/-- A stream that is long for its number of segments loses at most one part in m+1. The
    share of the waiting bytes is at most u / v. -/
theorem late_long {m : Nat} {s : Step → Nat} (pos : 0 < p) (cost : 0 < v*dc+u*rc)
    (chunks : K = 2*m*p*(v*(dc+rc)))
    (long : 2*m*(p*(v*(dc+rc)+v*(K*tau))) ≤ total size K)
    (even : ∀ k < K, size k ≤ total size K/K+1) (part : ∀ k < K, late k ≤ size k)
    (share : v*total late K ≤ u*total size K)
    (greedy : (latePlan K tau rc (fun k => dc*size k) late).Greedy p s) :
    m*p*v*(latePlan K tau rc (fun k => dc*size k) late).makespan s ≤
      (m+1)*(v*dc+u*rc)*total size K := by
  have bound := late_time pos greedy even part
  generalize (latePlan K tau rc (fun k => dc*size k) late).makespan s = T at bound ⊢
  have pieces : K*(total size K/K) ≤ total size K := Nat.mul_div_le _ K
  generalize total size K/K = q at *
  generalize total size K = N at *
  generalize total late K = L at *
  have one : p*T ≤ dc*N+rc*L+p*((dc+rc)*(q+1)+K*tau) := by
    obtain ⟨w,rfl⟩ : ∃ w, p = w+1 := ⟨p-1,by omega⟩
    rw [Nat.add_sub_cancel] at bound
    rw [Nat.succ_mul w ((dc+rc)*(q+1)+K*tau)]
    omega
  have two : v*(p*T) ≤ (v*dc+u*rc)*N+(p*(v*(dc+rc)*q)+p*(v*(dc+rc)+v*(K*tau))) := by
    have := Nat.mul_le_mul_left v one
    have := Nat.mul_le_mul_left rc share
    grind
  have three := Nat.mul_le_mul_left (2*m) two
  have four : 2*m*(p*(v*(dc+rc)*q)) ≤ N := by
    refine Nat.le_trans (Nat.le_of_eq ?_) pieces
    rw [chunks]
    grind
  have five : N ≤ (v*dc+u*rc)*N := Nat.le_mul_of_pos_left N cost
  generalize v*dc+u*rc = c at *
  have six : 2*(m*p*v*T) ≤ 2*((m+1)*c*N) := by
    rw [Nat.mul_add,Nat.mul_add] at three
    have : 2*m*(v*(p*T)) = 2*(m*p*v*T) := by grind
    have : 2*((m+1)*c*N) = 2*m*(c*N)+2*(c*N) := by grind
    omega
  omega

/-- **No ceiling with one window for each segment.** Let the waiting copies have at most
    the share f of all bytes. For every number of workers and every ε there are a number
    of segments and a stream length from which any greedy schedule reaches the speedup
    (1 - ε) p a / (dc + f rc). The bound grows with p, while `replay_ceiling` does not. -/
theorem late_no_ceiling (tau : Nat) (pos : 0 < p) (paid : 0 < dc) (least : 0 ≤ f)
    {ε : Rat} (gap : 0 < ε) :
    ∃ K N, ∀ size late : Nat → Nat, N ≤ total size K →
      (∀ k < K, size k ≤ total size K/K+1) → (∀ k < K, late k ≤ size k) →
        (total late K : Rat) ≤ f*(total size K : Rat) →
          ∀ s, (latePlan K tau rc (fun k => dc*size k) late).Greedy p s →
            (1-ε)*((p : Rat)*a)/((dc : Rat)+f*rc) ≤ speedup (a*total size K)
              ((latePlan K tau rc (fun k => dc*size k) late).makespan s) := by
  obtain ⟨u,v,down,ratio⟩ := share_fraction least
  have count : 0 < ε.den := ε.den_pos
  have cost : 0 < v*dc+u*rc := by have := Nat.mul_pos down paid;omega
  let K := 2*ε.den*p*(v*(dc+rc))
  refine ⟨K,2*ε.den*(p*(v*(dc+rc)+v*(K*tau))),fun size late long even part share s greedy => ?_⟩
  have few := share_scaled ratio share
  have time := late_long pos cost rfl long even part few greedy
  have bytes : 0 < total size K := by
    refine Nat.lt_of_lt_of_le ?_ long
    exact Nat.mul_pos (by omega) (Nat.mul_pos pos (by
      have := Nat.mul_pos down (show 0 < dc+rc by omega)
      omega))
  have live : 0 < (latePlan K tau rc (fun k => dc*size k) late).makespan s := by
    apply Plan.makespan_pos
    rw [latePlan,chain_work,total_mul]
    have := Nat.mul_pos paid bytes
    omega
  have same : (1-ε)*((p : Rat)*a)/((dc : Rat)+f*rc) =
      (1-ε)*((p*a*v : Nat) : Rat)/((v*dc+u*rc : Nat) : Rat) := by
    have v' : (0 : Rat) < v := by exact_mod_cast down
    have dc' : (0 : Rat) < dc := by exact_mod_cast paid
    have rc' : (0 : Rat) ≤ rc := by exact_mod_cast Nat.zero_le rc
    have unit : (0 : Rat) < (dc : Rat)+f*rc := by
      have := Rat.mul_nonneg least rc'
      grind
    have whole : ((v*dc+u*rc : Nat) : Rat) = v*((dc : Rat)+f*rc) := by
      rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,← ratio]
      grind
    rw [whole,Rat.natCast_mul,Rat.natCast_mul]
    generalize (dc : Rat)+f*rc = c at unit
    grind
  rw [same]
  refine speedup_near (x := p*a*v) gap cost live ?_
  have := Nat.mul_le_mul_left a time
  grind

/-- With one window for each segment every speedup is reached by enough workers, however
    many bytes wait. -/
theorem late_unbounded (tau : Nat) (paid : 0 < dc) (serial : 0 < a) (least : 0 ≤ f)
    (most : f ≤ 1) (B : Nat) :
    ∃ p K N, 0 < p ∧ ∀ size late : Nat → Nat, N ≤ total size K →
      (∀ k < K, size k ≤ total size K/K+1) → (∀ k < K, late k ≤ size k) →
        (total late K : Rat) ≤ f*(total size K : Rat) →
          ∀ s, (latePlan K tau rc (fun k => dc*size k) late).Greedy p s →
            (B : Rat) ≤ speedup (a*total size K)
              ((latePlan K tau rc (fun k => dc*size k) late).makespan s) := by
  let p := 2*B*(dc+rc)+1
  obtain ⟨K,N,fast⟩ := late_no_ceiling (p := p) (a := a) (rc := rc) tau (Nat.succ_pos _) paid
    least (ε := 1/2) (by decide +kernel)
  refine ⟨p,K,N,Nat.succ_pos _,fun size late long even part share s greedy =>
    Rat.le_trans ?_ (fast size late long even part share s greedy)⟩
  have dc' : (0 : Rat) < dc := by exact_mod_cast paid
  have rc' : (0 : Rat) ≤ rc := by exact_mod_cast Nat.zero_le rc
  have a' : (1 : Rat) ≤ a := by exact_mod_cast serial
  have B' : (0 : Rat) ≤ B := by exact_mod_cast Nat.zero_le B
  have waits := Rat.mul_le_mul_of_nonneg_right most rc'
  have waits' := Rat.mul_nonneg least rc'
  have unit : (0 : Rat) < (dc : Rat)+f*rc := by grind
  have count : (p : Rat) = 2*B*((dc : Rat)+rc)+1 := by
    simp only [p,Rat.natCast_add,Rat.natCast_mul]
    rfl
  rw [le_div unit]
  have one : (B : Rat)*((dc : Rat)+f*rc) ≤ B*((dc : Rat)+rc) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) B'
  have two : (p : Rat)*1 ≤ p*a :=
    Rat.mul_le_mul_of_nonneg_left a' (by exact_mod_cast Nat.zero_le p)
  grind

/-! ## Windows from a tree -/

open TreeScan

/-- **No ceiling at a fixed segment size.** With a tree of windows the segments may keep
    S bytes for any number of workers. A window then costs 4 tau / S per byte. The
    waiting copies have at most the share f of all bytes, and every segment runs its own
    ones. -/
theorem late_tree_scales (tau : Nat) (pos : 0 < p) (paid : 0 < dc) (least : 0 ≤ f)
    (full : 0 < S) {ε : Rat} (gap : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ size late : Nat → Nat, total size (2^levels (n/S+1)) = n →
      (∀ k < 2^levels (n/S+1), size k ≤ S) → (∀ k < 2^levels (n/S+1), late k ≤ size k) →
        (total late (2^levels (n/S+1)) : Rat) ≤ f*(n : Rat) →
          ∀ s, (treePlan (levels (n/S+1)) tau (fun k => dc*size k) fun k => rc*late k).Greedy p s →
            (1-ε)*((p : Rat)*a)/((dc : Rat)+f*rc+4*tau/S) ≤ speedup (a*n)
              ((treePlan (levels (n/S+1)) tau (fun k => dc*size k)
                fun k => rc*late k).makespan s) := by
  obtain ⟨u,v,down,ratio⟩ := share_fraction least
  have cost : 0 < v*dc+u*rc := by have := Nat.mul_pos down paid;omega
  let m := ε.den
  let M := 4*(m*S*p*tau*v)
  let A := m*S*p*v*((dc+rc)*S)
  refine ⟨S+2*A+8*(M*M)+1,fun n large size late bytes most part share s greedy => ?_⟩
  have few := share_scaled ratio share
  have chunks : 1 ≤ n/S := (Nat.one_le_div_iff full).mpr (by omega)
  have wide := levels_wide chunks
  have slow : M*levels (n/S+1) ≤ n := levels_slow (Nat.div_le_self n S) (by omega) (by omega)
  have pieces : S*(n/S) ≤ n := Nat.mul_div_le n S
  generalize levels (n/S+1) = e at *
  have time := tree_time (dm := dc*S) (rm := rc*S) pos greedy
    (fun k lt => Nat.mul_le_mul_left dc (most k lt))
    fun k lt => Nat.mul_le_mul_left rc (Nat.le_trans (part k lt) (most k lt))
  have live : 0 < (treePlan e tau (fun k => dc*size k) fun k => rc*late k).makespan s := by
    apply Plan.makespan_pos
    have := Nat.mul_pos paid (show 0 < n by omega)
    rw [tree_split,total_mul,total_mul,bytes]
    omega
  rw [total_mul,total_mul,bytes] at time
  generalize (treePlan e tau (fun k => dc*size k) fun k => rc*late k).makespan s = T at *
  generalize total late (2^e) = L at *
  generalize 2^e = w at *
  have one : p*T ≤ dc*n+rc*L+2*w*tau+p*((dc+rc)*S+2*e*tau) := by
    have : (p-1)*(dc*S+2*e*tau+rc*S) ≤ p*(dc*S+2*e*tau+rc*S) :=
      Nat.mul_le_mul_right _ (Nat.sub_le ..)
    grind
  have scaled : v*(p*T) ≤ (v*dc+u*rc)*n+v*(2*w*tau)+p*v*((dc+rc)*S+2*e*tau) := by
    have := Nat.mul_le_mul_left v one
    have := Nat.mul_le_mul_left rc few
    grind
  have two : S*w ≤ 2*n := by
    have := Nat.mul_le_mul_left S wide
    grind
  have positive : 0 < (v*dc+u*rc)*S := Nat.mul_pos cost full
  generalize whole : v*dc+u*rc = c at *
  have three : m*(S*(v*(p*T))) ≤ m*((c*S+4*tau*v)*n)+(A+m*S*p*v*(2*e*tau)) := by
    have := Nat.mul_le_mul_left (m*S) scaled
    have := Nat.mul_le_mul_left (2*m*tau*v) two
    simp only [A]
    grind
  have four : 2*(A+m*S*p*v*(2*e*tau)) ≤ 2*n := by
    simp only [M] at slow
    have : 4*(m*S*p*tau*v)*e = 2*(m*S*p*v*(2*e*tau)) := by grind
    omega
  have five : n ≤ (c*S+4*tau*v)*n := Nat.le_mul_of_pos_left n (by omega)
  have six : m*(S*(v*(p*T))) ≤ (m+1)*((c*S+4*tau*v)*n) := by
    rw [Nat.succ_mul]
    omega
  have same : (1-ε)*((p : Rat)*a)/((dc : Rat)+f*rc+4*tau/S) =
      (1-ε)*((p*a*S*v : Nat) : Rat)/((c*S+4*tau*v : Nat) : Rat) := by
    have v' : (0 : Rat) < v := by exact_mod_cast down
    have S' : (0 : Rat) < S := by exact_mod_cast full
    have dc' : (0 : Rat) < dc := by exact_mod_cast paid
    have rc' : (0 : Rat) ≤ rc := by exact_mod_cast Nat.zero_le rc
    have tau' : (0 : Rat) ≤ 4*tau/S := by
      rw [le_div S']
      have : (0 : Rat) ≤ tau := by exact_mod_cast Nat.zero_le tau
      grind
    have unit : (0 : Rat) < (dc : Rat)+f*rc+4*tau/S := by
      have := Rat.mul_nonneg least rc'
      grind
    have cast : ((c*S+4*tau*v : Nat) : Rat) = v*S*((dc : Rat)+f*rc+4*tau/S) := by
      rw [← whole]
      simp only [Rat.natCast_add,Rat.natCast_mul]
      rw [← ratio,show ((4 : Nat) : Rat) = 4 from rfl]
      grind
    rw [cast]
    simp only [Rat.natCast_mul]
    generalize (dc : Rat)+f*rc+4*tau/S = D at unit
    grind
  rw [same]
  refine speedup_near (x := p*a*S*v) (y := c*S+4*tau*v) gap (by omega) live ?_
  have := Nat.mul_le_mul_left a six
  change m*(p*a*S*v)*T ≤ (m+1)*(c*S+4*tau*v)*(a*n)
  grind

end RCompress.Workers
