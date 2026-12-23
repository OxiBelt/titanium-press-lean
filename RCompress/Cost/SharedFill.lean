import RCompress.Cost.ParallelScan

/-!
Cost of a parallel decode into one shared output, as a model of integer job costs.

The stream is cut into groups of blocks. One worker undoes the entropy coding of a group
ahead of time. A scan step gives the group its place. Then one worker executes the copies
of the group with references to the output in front of it. When all of that output is
final, the references are filled. The fill is divided into shares, and any worker can take
a share. A commit ends the group. Finding the start of a group and a checksum over the
whole output are chains of their own.

Upper bounds hold for every greedy schedule on p workers, lower bounds for every valid
one. The costs are parameters. Nothing here is a measurement, and memory bandwidth is not
part of the model.
-/
namespace RCompress.Workers

/-- Jobs of a parallel decode of the groups 0 .. K-1. -/
inductive Stage where
  /-- Find the start of group k in the stream. -/
  | walk (k : Nat)
  /-- Undo the entropy coding of group k. -/
  | decode (k : Nat)
  /-- The scan step that gives group k its position and its repeat offsets. -/
  | place (k : Nat)
  /-- Execute the copies of group k with references. -/
  | copy (k : Nat)
  /-- Fill share i of group k. -/
  | fill (k i : Nat)
  /-- Declare group k final. -/
  | commit (k : Nat)
  /-- Continue the checksum with group k. -/
  | check (k : Nat)
  deriving DecidableEq, Repr

/-- Costs of the jobs. A scan step and a commit cost the same for every group. -/
structure Prices where
  walk : Nat → Nat
  decode : Nat → Nat
  place : Nat
  copy : Nat → Nat
  fill : Nat → Nat → Nat
  commit : Nat
  check : Nat → Nat

/-- The job of the same kind for the group in front. -/
def prior (kind : Nat → Stage) : Nat → List Stage
  | 0 => []
  | k+1 => [kind k]

theorem mem_prior {kind : Nat → Stage} {k : Nat} {j : Stage} :
    j ∈ prior kind k ↔ ∃ i, k = i+1 ∧ j = kind i := by
  cases k <;> simp [prior]

/-- At most R groups are in flight. Group k waits until group k-R is final and its memory
    is free. R = 0 stands for unlimited memory. -/
def room (R k : Nat) : List Stage := if 0 < R ∧ R ≤ k then [.commit (k-R)] else []

theorem mem_room {R k : Nat} {j : Stage} :
    j ∈ room R k ↔ 0 < R ∧ R ≤ k ∧ j = .commit (k-R) := by
  unfold room
  split
  next yes => simp [yes]
  next no => simp only [List.not_mem_nil,false_iff];exact fun ⟨a,b,_⟩ => no ⟨a,b⟩

/-- The jobs of K groups with F shares each. -/
def stages (K F : Nat) : List Stage :=
  (List.range K).map .walk ++ ((List.range K).map .decode ++ ((List.range K).map .place ++
    ((List.range K).map .copy ++ ((List.range (K*F)).map (fun j => .fill (j/F) (j%F)) ++
      ((List.range K).map .commit ++ (List.range K).map .check)))))

/-- The group and the share of a job exist. -/
def Stage.Inside (K F : Nat) : Stage → Prop
  | .fill k i => k < K ∧ i < F
  | .walk k | .decode k | .place k | .copy k | .commit k | .check k => k < K

theorem mem_stages {K F : Nat} {j : Stage} : j ∈ stages K F ↔ j.Inside K F := by
  cases j with
  | fill k i =>
    simp only [stages,List.mem_append,List.mem_map,List.mem_range,Stage.Inside]
    constructor
    · rintro (⟨_,_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,_,eq⟩ | ⟨j,lt,eq⟩ | ⟨_,_,eq⟩ | ⟨_,_,eq⟩) <;>
        try contradiction
      cases eq
      have pos : 0 < F := Nat.pos_of_ne_zero fun zero => by simp [zero] at lt
      exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr lt,Nat.mod_lt _ pos⟩
    · rintro ⟨here,share⟩
      refine .inr (.inr (.inr (.inr (.inl ⟨F*k+i,?_,?_⟩))))
      · have := Nat.mul_le_mul_left F (show k+1 ≤ K from here)
        rw [Nat.mul_succ,Nat.mul_comm F K] at this
        omega
      · rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt share,Nat.mul_add_mod,
          Nat.mod_eq_of_lt share,Nat.add_zero]
  | _ k => simp [stages,Stage.Inside]

theorem stages_once (K F : Nat) : (stages K F).Nodup := by
  have grid : ((List.range (K*F)).map (fun j => Stage.fill (j/F) (j%F))).Nodup := by
    refine map_once (fun a b eq => ?_) List.nodup_range
    injection eq with one two
    rw [← Nat.div_add_mod a F,one,two,Nat.div_add_mod]
  have apart {A : Type} {xs ys : List A} (x : xs.Nodup) (y : ys.Nodup)
      (ne : ∀ a ∈ xs, a ∉ ys) : (xs++ys).Nodup :=
    List.nodup_append.mpr ⟨x,y,fun a ha b hb eq => ne a ha (by rwa [eq])⟩
  unfold stages
  refine apart (map_once (by simp) List.nodup_range) (apart (map_once (by simp) List.nodup_range)
    (apart (map_once (by simp) List.nodup_range) (apart (map_once (by simp) List.nodup_range)
      (apart grid (apart (map_once (by simp) List.nodup_range)
        (map_once (by simp) List.nodup_range) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    simp

/-- Which job waits for which one. -/
def Prices.plan (c : Prices) (K F R : Nat) : Plan Stage where
  jobs := stages K F
  cost
    | .walk k => c.walk k
    | .decode k => c.decode k
    | .place _ => c.place
    | .copy k => c.copy k
    | .fill k i => c.fill k i
    | .commit _ => c.commit
    | .check k => c.check k
  needs
    | .walk k => prior .walk k
    | .decode k => .walk k :: room R k
    | .place k => .decode k :: prior .place k
    | .copy k => [.place k]
    | .fill k _ => .copy k :: prior .commit k
    | .commit k => .copy k :: (prior .commit k ++ (List.range F).map (.fill k))
    | .check k => .commit k :: prior .check k
  rank
    | .walk k => 7*k
    | .decode k => 7*k+1
    | .place k => 7*k+2
    | .copy k => 7*k+3
    | .fill k _ => 7*k+4
    | .commit k => 7*k+5
    | .check k => 7*k+6
  closed j mem i need := by
    rw [mem_stages] at mem ⊢
    cases j with
    | walk k =>
      obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
      simp only [Stage.Inside] at *
      omega
    | decode k =>
      rcases List.mem_cons.mp need with rfl | need
      · simp only [Stage.Inside] at *
        omega
      · obtain ⟨pos,le,rfl⟩ := mem_room.mp need
        simp only [Stage.Inside] at *
        omega
    | place k =>
      rcases List.mem_cons.mp need with rfl | need
      · simp only [Stage.Inside] at *
        omega
      · obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
        simp only [Stage.Inside] at *
        omega
    | copy k =>
      obtain rfl := List.mem_singleton.mp need
      simp only [Stage.Inside] at *
      omega
    | fill k _ =>
      rcases List.mem_cons.mp need with rfl | need
      · simp only [Stage.Inside] at *
        omega
      · obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
        simp only [Stage.Inside] at *
        omega
    | commit k =>
      rcases List.mem_cons.mp need with rfl | need
      · simp only [Stage.Inside] at *
        omega
      rcases List.mem_append.mp need with need | need
      · obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
        simp only [Stage.Inside] at *
        omega
      · obtain ⟨m,lt,rfl⟩ := List.mem_map.mp need
        have := List.mem_range.mp lt
        simp only [Stage.Inside] at *
        omega
    | check k =>
      rcases List.mem_cons.mp need with rfl | need
      · simp only [Stage.Inside] at *
        omega
      · obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
        simp only [Stage.Inside] at *
        omega

variable {c : Prices} {p K F R f dm em m t S β : Nat} {s : Stage → Nat}

/-- Some schedule is greedy, on any number of workers. -/
theorem shared_greedy (pos : 0 < p) (c : Prices) (K F R : Nat) :
    ∃ s, (c.plan K F R).Valid p s ∧ (c.plan K F R).Greedy p s :=
  (c.plan K F R).exists_greedy pos (stages_once K F)

/-! ## Work and the longest path -/

theorem total_add (g : Nat → Nat) (a b : Nat) :
    total g (a+b) = total g a+total (fun i => g (a+i)) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc,total_succ,total_succ,ih,Nat.add_assoc]

theorem total_congr {g h : Nat → Nat} (same : ∀ k < K, g k = h k) : total g K = total h K :=
  Nat.le_antisymm (total_le fun k lt => Nat.le_of_eq (same k lt))
    (total_le fun k lt => Nat.le_of_eq (same k lt).symm)

theorem total_grid (g : Nat → Nat → Nat) (K F : Nat) :
    total (fun j => g (j/F) (j%F)) (K*F) = total (fun k => total (g k) F) K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul,total_add,total_succ,ih]
    congr 1
    refine total_congr fun i lt => ?_
    rw [Nat.mul_comm K F,Nat.mul_add_div (by omega),Nat.div_eq_of_lt lt,Nat.mul_add_mod,
      Nat.mod_eq_of_lt lt,Nat.add_zero]

/-- Cost of all shares of all groups. -/
def Prices.shares (c : Prices) (K F : Nat) : Nat := total (fun k => total (c.fill k) F) K

theorem shared_work (c : Prices) (K F R : Nat) : (c.plan K F R).work =
    total c.walk K+total c.decode K+total c.copy K+c.shares K F+K*(c.place+c.commit)+
      total c.check K := by
  simp only [Plan.work,Prices.plan,stages,List.map_append,List.sum_append,List.map_map,
    Function.comp_def]
  change total c.walk K+(total c.decode K+(total (fun _ => c.place) K+(total c.copy K+
    (total (fun j => c.fill (j/F) (j%F)) (K*F)+
      (total (fun _ => c.commit) K+total c.check K))))) = _
  rw [total_const,total_const,total_grid,Prices.shares,Nat.mul_add]
  omega

/-- Longest paths. Every group adds its share of the chain, and every R groups add the
    private work of one group. -/
def reach (c : Prices) (R dm em f : Nat) : Stage → Nat
  | .walk k => total c.walk (k+1)
  | .decode k => total c.walk (k+1)+k/R*(dm+em)+dm+k*(c.place+f+c.commit)
  | .place k => total c.walk (k+1)+k/R*(dm+em)+dm+k*(c.place+f+c.commit)+c.place
  | .copy k => total c.walk (k+1)+(k/R+1)*(dm+em)+k*(c.place+f+c.commit)+c.place
  | .fill k _ => total c.walk (k+1)+(k/R+1)*(dm+em)+k*(c.place+f+c.commit)+c.place+f
  | .commit k => total c.walk (k+1)+(k/R+1)*(dm+em)+(k+1)*(c.place+f+c.commit)
  | .check k => total c.walk (k+1)+(k/R+1)*(dm+em)+(k+1)*(c.place+f+c.commit)+
      total c.check (k+1)

theorem reach_level {since : Nat} (hd : ∀ k < K, c.decode k ≤ dm)
    (he : ∀ k < K, c.copy k ≤ em) (hf : ∀ k < K, ∀ i < F, c.fill k i ≤ f) :
    (c.plan K F R).Level s since (reach c R dm em f) := by
  intro j mem _
  replace mem := mem_stages.mp mem
  have step (k : Nat) : (k+1)*(c.place+f+c.commit) =
      k*(c.place+f+c.commit)+(c.place+f+c.commit) := Nat.succ_mul ..
  have pass (k : Nat) : k/R*(dm+em) ≤ (k+1)/R*(dm+em) :=
    Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.le_succ k))
  have own (k : Nat) : (k/R+1)*(dm+em) = k/R*(dm+em)+(dm+em) := Nat.succ_mul ..
  cases j with
  | walk k =>
    have := total_succ c.walk k
    refine ⟨by simp only [Prices.plan,reach];omega,fun i need _ => ?_⟩
    obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
    simp only [Prices.plan,reach]
    omega
  | decode k =>
    have := hd k mem
    refine ⟨by simp only [Prices.plan,reach];omega,fun i need _ => ?_⟩
    rcases List.mem_cons.mp need with rfl | need
    · simp only [Prices.plan,reach]
      omega
    · obtain ⟨pos,le,rfl⟩ := mem_room.mp need
      have back : (k-R)/R+1 = k/R := (Nat.div_eq_sub_div pos le).symm
      have less := Nat.mul_le_mul_right (c.place+f+c.commit) (show k-R+1 ≤ k by omega)
      have walks := total_mono c.walk (show k-R+1 ≤ k+1 by omega)
      simp only [Prices.plan,reach,back]
      omega
  | place k =>
    refine ⟨by simp only [Prices.plan,reach];omega,fun i need _ => ?_⟩
    rcases List.mem_cons.mp need with rfl | need
    · simp only [Prices.plan,reach]
      omega
    · obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
      have := step m
      have := pass m
      have := total_mono c.walk (show m+1 ≤ m+1+1 by omega)
      simp only [Prices.plan,reach]
      omega
  | copy k =>
    have := he k mem
    have := own k
    refine ⟨by simp only [Prices.plan,reach];omega,fun i need _ => ?_⟩
    obtain rfl := List.mem_singleton.mp need
    simp only [Prices.plan,reach]
    omega
  | fill k i =>
    have := hf k mem.1 i mem.2
    refine ⟨by simp only [Prices.plan,reach];omega,fun i need _ => ?_⟩
    rcases List.mem_cons.mp need with rfl | need
    · simp only [Prices.plan,reach]
      omega
    · obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
      have := pass m
      have := own m
      have := own (m+1)
      have := total_mono c.walk (show m+1 ≤ m+1+1 by omega)
      simp only [Prices.plan,reach]
      omega
  | commit k =>
    have := step k
    have := own k
    refine ⟨by simp only [Prices.plan,reach];omega,fun i need _ => ?_⟩
    rcases List.mem_cons.mp need with rfl | need
    · simp only [Prices.plan,reach]
      omega
    rcases List.mem_append.mp need with need | need
    · obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
      have := pass m
      have := own m
      have := own (m+1)
      have := total_mono c.walk (show m+1 ≤ m+1+1 by omega)
      simp only [Prices.plan,reach]
      omega
    · obtain ⟨m,_,rfl⟩ := List.mem_map.mp need
      simp only [Prices.plan,reach]
      omega
  | check k =>
    have := total_succ c.check k
    refine ⟨by simp only [Prices.plan,reach];omega,fun i need _ => ?_⟩
    rcases List.mem_cons.mp need with rfl | need
    · simp only [Prices.plan,reach]
      omega
    · obtain ⟨m,rfl,rfl⟩ := mem_prior.mp need
      have := step (m+1)
      have := pass m
      have := own m
      have := own (m+1)
      have := total_mono c.walk (show m+1 ≤ m+1+1 by omega)
      simp only [Prices.plan,reach]
      omega

theorem reach_most (j : Stage) (mem : j.Inside K F) : reach c R dm em f j ≤
    total c.walk K+((K-1)/R+1)*(dm+em)+K*(c.place+f+c.commit)+total c.check K := by
  have all (k : Nat) (lt : k < K) : reach c R dm em f j ≤ reach c R dm em f (.check k) →
      reach c R dm em f j ≤
        total c.walk K+((K-1)/R+1)*(dm+em)+K*(c.place+f+c.commit)+total c.check K := by
    intro le
    refine Nat.le_trans le ?_
    have := total_mono c.walk (show k+1 ≤ K by omega)
    have := total_mono c.check (show k+1 ≤ K by omega)
    have := Nat.mul_le_mul_right (c.place+f+c.commit) (show k+1 ≤ K by omega)
    have := Nat.mul_le_mul_right (dm+em)
      (Nat.add_le_add_right (Nat.div_le_div_right (c := R) (show k ≤ K-1 by omega)) 1)
    simp only [reach]
    omega
  have step (k : Nat) : (k+1)*(c.place+f+c.commit) =
      k*(c.place+f+c.commit)+(c.place+f+c.commit) := Nat.succ_mul ..
  have own (k : Nat) : (k/R+1)*(dm+em) = k/R*(dm+em)+(dm+em) := Nat.succ_mul ..
  cases j with
  | fill k i => exact all k mem.1 (by have := step k;have := own k;simp only [reach];omega)
  | _ k => exact all k mem (by have := step k;have := own k;simp only [reach];omega)

/-- **Time of a decode into one shared output.** The work is divided among the workers.
    The longest path holds the walk, the checksum, one share per group and the private work
    of one group for every R groups. -/
theorem shared_time (pos : 0 < p) (greedy : (c.plan K F R).Greedy p s)
    (hd : ∀ k < K, c.decode k ≤ dm) (he : ∀ k < K, c.copy k ≤ em)
    (hf : ∀ k < K, ∀ i < F, c.fill k i ≤ f) :
    p*(c.plan K F R).makespan s ≤ total c.decode K+total c.copy K+c.shares K F+
      p*(total c.walk K+total c.check K+((K-1)/R+1)*(dm+em)+K*(c.place+f+c.commit)) := by
  have bound := (c.plan K F R).greedy_makespan (since := 0) pos greedy (reach_level hd he hf)
    fun j mem => reach_most (K := K) (F := F) j (mem_stages.mp mem)
  have all := (c.plan K F R).left_work (s := s) 0
  rw [shared_work] at all
  rw [Nat.sub_zero] at bound
  obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
  rw [Nat.add_sub_cancel] at bound
  have spread := Nat.succ_mul u
    (total c.walk K+total c.check K+((K-1)/R+1)*(dm+em)+K*(c.place+f+c.commit))
  have same : total c.walk K+((K-1)/R+1)*(dm+em)+K*(c.place+f+c.commit)+total c.check K =
    total c.walk K+total c.check K+((K-1)/R+1)*(dm+em)+K*(c.place+f+c.commit) := by omega
  rw [same] at bound
  have less : K*(c.place+c.commit) ≤ K*(c.place+f+c.commit) :=
    Nat.mul_le_mul_left K (by omega)
  have : 0 ≤ ((K-1)/R+1)*(dm+em) := Nat.zero_le _
  rw [spread]
  omega

/-! ## Costs per byte -/

/-- Costs per byte: dc for the entropy coding, ec to execute with references, rc to fill and
    x for a checksum. A scan step costs a and a commit y. -/
def rates (dc ec rc x a y : Nat) (walk size : Nat → Nat) (share : Nat → Nat → Nat) :
    Prices where
  walk := walk
  decode k := dc*size k
  place := a
  copy k := ec*size k
  fill k i := rc*share k i
  commit := y
  check k := x*size k

/-- K groups of F shares. No share has more than β bytes, and all groups but the last are
    full. -/
structure Cut (K F β : Nat) (size : Nat → Nat) (share : Nat → Nat → Nat) : Prop where
  shares : ∀ k < K, total (share k) F = size k
  small : ∀ k < K, ∀ i < F, share k i ≤ β
  full : (K-1)*(F*β) ≤ total size K

variable {dc ec rc x a y b h G : Nat} {walk size : Nat → Nat} {share : Nat → Nat → Nat}

theorem Cut.most (cut : Cut K F β size share) (k : Nat) (lt : k < K) : size k ≤ F*β := by
  rw [← cut.shares k lt,← total_const β F]
  exact total_le fun i less => cut.small k lt i less

theorem rates_shares (cut : Cut K F β size share) :
    (rates dc ec rc x a y walk size share).shares K F = rc*total size K := by
  rw [← total_mul]
  exact total_congr fun k lt => by
    rw [← cut.shares k lt,← total_mul]
    rfl

/-- **The time for N bytes is at most (1 + 2/m) c N / p plus the serial chains plus terms of
    lower order.** Here c = dc + ec + rc. A group has m shares per worker, and at least m groups
    per worker are in flight. A share of β bytes pays for one scan step and one commit. -/
theorem stream_time (pos : 0 < p) (cut : Cut K (m*p) β size share)
    (ring : R = 0 ∨ m*p ≤ R) (worth : a+y ≤ (dc+ec+rc)*β)
    (greedy : ((rates dc ec rc x a y walk size share).plan K (m*p) R).Greedy p s) :
    m*(p*((rates dc ec rc x a y walk size share).plan K (m*p) R).makespan s) ≤
      (m+2)*((dc+ec+rc)*total size K)+(m*p+2)*((dc+ec+rc)*(m*p*β))+
        m*p*(total walk K+x*total size K) := by
  have time := shared_time (dm := dc*(m*p*β)) (em := ec*(m*p*β)) (f := rc*β) pos greedy
    (fun k lt => Nat.mul_le_mul_left dc (cut.most k lt))
    (fun k lt => Nat.mul_le_mul_left ec (cut.most k lt))
    fun k lt i less => Nat.mul_le_mul_left rc (cut.small k lt i less)
  rw [rates_shares cut,← Nat.add_mul dc ec] at time
  simp only [rates,total_mul] at time
  rw [← Nat.add_mul dc ec] at time
  change p*((rates dc ec rc x a y walk size share).plan K (m*p) R).makespan s ≤ _ at time
  generalize ((rates dc ec rc x a y walk size share).plan K (m*p) R).makespan s = T at *
  have full := cut.full
  generalize total size K = N at *
  generalize total walk K = W at *
  generalize dc+ec = dc at *
  -- all groups, with the last one rounded up
  have groups : K*(m*p*β) ≤ N+m*p*β := by
    cases K with
    | zero => simp
    | succ K =>
      rw [Nat.add_sub_cancel] at full
      rw [Nat.succ_mul]
      omega
  -- decodes on the longest path
  have waits : m*p*((K-1)/R)*(m*p*β) ≤ N := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) full
    rcases ring with rfl | le
    · simp
    · exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.mul_div_le (K-1) R)
  have one := Nat.mul_le_mul_left dc waits
  have two := Nat.mul_le_mul_left rc groups
  have three := Nat.mul_le_mul_left (dc+rc) groups
  have four := Nat.mul_le_mul_left (K*(m*p)) worth
  have five := Nat.mul_le_mul_left m time
  have six : m*p*(dc*(m*p*β))+rc*(m*p*β) ≤ (m*p+1)*((dc+rc)*(m*p*β)) := by
    have := Nat.mul_le_mul_left (m*p) (Nat.mul_le_mul_right (m*p*β) (Nat.le_add_right dc rc))
    have := Nat.mul_le_mul_right (m*p*β) (Nat.le_add_left rc dc)
    rw [Nat.succ_mul]
    omega
  generalize (K-1)/R = q at *
  have sort : m*(dc*N+rc*N+p*(W+x*N+(q+1)*(dc*(m*p*β))+K*(a+rc*β+y))) =
      m*((dc+rc)*N)+m*p*(W+x*N)+dc*(m*p*q*(m*p*β))+m*p*(dc*(m*p*β))+K*(m*p)*(a+y)+
        rc*(K*(m*p*β)) := by grind
  have swap : K*(m*p)*((dc+rc)*β) = (dc+rc)*(K*(m*p*β)) := by grind
  have left : (m+2)*((dc+rc)*N)+(m*p+2)*((dc+rc)*(m*p*β)) =
      m*((dc+rc)*N)+(dc*N+rc*N)+(dc+rc)*(N+m*p*β)+(m*p+1)*((dc+rc)*(m*p*β)) := by grind
  rw [sort] at five
  rw [swap] at four
  rw [Nat.mul_add rc] at two
  omega

/-- A stream that is long for its groups loses at most four parts in m+4, also if the walk
    costs one part in m. -/
theorem long_time (pos : 0 < p) (cut : Cut K (m*p) β size share)
    (ring : R = 0 ∨ m*p ≤ R) (worth : a+y ≤ (dc+ec+rc)*β)
    (quick : m*p*total walk K ≤ (dc+ec+rc)*total size K)
    (long : (m*p+2)*(m*p*β) ≤ total size K)
    (greedy : ((rates dc ec rc 0 a y walk size share).plan K (m*p) R).Greedy p s) :
    m*(p*((rates dc ec rc 0 a y walk size share).plan K (m*p) R).makespan s) ≤
      (m+4)*((dc+ec+rc)*total size K) := by
  have time := stream_time pos cut ring worth greedy
  have low := Nat.mul_le_mul_left (dc+ec+rc) long
  simp only [Nat.zero_mul,Nat.add_zero] at time
  have swap : (dc+ec+rc)*((m*p+2)*(m*p*β)) = (m*p+2)*((dc+ec+rc)*(m*p*β)) := by grind
  have split : (m+4)*((dc+ec+rc)*total size K) = (m+2)*((dc+ec+rc)*total size K)+
      (dc+ec+rc)*total size K+(dc+ec+rc)*total size K := by grind
  omega

/-- No schedule is faster than p workers at c per byte. -/
theorem shared_rate (cost : 0 < dc+ec+rc) (cut : Cut K F β size share)
    (ok : ((rates dc ec rc x a y walk size share).plan K F R).Valid p s) :
    speedup (b*total size K) (((rates dc ec rc x a y walk size share).plan K F R).makespan s) ≤
      ((p*b : Nat) : Rat)/((dc+ec+rc : Nat) : Rat) := by
  refine speedup_most cost ?_
  have law := Plan.work_law _ ok
  rw [shared_work,rates_shares cut] at law
  generalize ((rates dc ec rc x a y walk size share).plan K F R).makespan s = T at law ⊢
  simp only [rates,total_mul] at law
  have part : (dc+ec+rc)*total size K ≤ p*T := by
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have := Nat.mul_le_mul_left b part
  grind

/-- **No ceiling.** The costs per byte and per group are given. One share size β and one
    number m serve every number of workers p. Cut a stream into groups of m p shares, keep m p
    groups in flight, and let the walk cost at most one part in m. If the stream is long, some
    schedule has the speedup (1 - ε) p b / c, where b and c are the serial and the parallel
    cost per byte. No schedule has more than p b / c. -/
theorem shared_scaling (a y b : Nat) (cost : 0 < dc+ec+rc) {ε : Rat} (gap : 0 < ε) :
    ∃ β m, 0 < β ∧ 0 < m ∧ ∀ p, 0 < p → ∃ least, ∀ K walk size share,
      Cut K (m*p) β size share → least ≤ total size K →
      m*p*total walk K ≤ (dc+ec+rc)*total size K →
        (∃ s, ((rates dc ec rc 0 a y walk size share).plan K (m*p) (m*p)).Valid p s ∧
          (1-ε)*((p*b : Nat) : Rat)/((dc+ec+rc : Nat) : Rat) ≤ speedup (b*total size K)
            (((rates dc ec rc 0 a y walk size share).plan K (m*p) (m*p)).makespan s)) ∧
        ∀ s, ((rates dc ec rc 0 a y walk size share).plan K (m*p) (m*p)).Valid p s →
          speedup (b*total size K)
            (((rates dc ec rc 0 a y walk size share).plan K (m*p) (m*p)).makespan s) ≤
              ((p*b : Nat) : Rat)/((dc+ec+rc : Nat) : Rat) := by
  have count : 0 < ε.den := ε.den_pos
  refine ⟨a+y+1,4*ε.den,by omega,by omega,fun p pos => ?_⟩
  refine ⟨(4*ε.den*p+2)*(4*ε.den*p*(a+y+1)),fun K walk size share cut long quick => ⟨?_,?_⟩⟩
  · obtain ⟨s,ok,greedy⟩ := shared_greedy pos (rates dc ec rc 0 a y walk size share) K
      (4*ε.den*p) (4*ε.den*p)
    refine ⟨s,ok,?_⟩
    have worth : a+y ≤ (dc+ec+rc)*(a+y+1) :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ cost)
    have time := long_time pos cut (.inr (Nat.le_refl _)) worth quick long greedy
    have bytes : 0 < total size K := by
      refine Nat.lt_of_lt_of_le ?_ long
      exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by omega) pos) (by omega))
    have live : 0 < ((rates dc ec rc 0 a y walk size share).plan K (4*ε.den*p)
        (4*ε.den*p)).makespan s := by
      apply Plan.makespan_pos
      rw [shared_work,rates_shares cut]
      simp only [rates,total_mul]
      have := Nat.mul_pos cost bytes
      rw [Nat.add_mul,Nat.add_mul] at this
      omega
    refine speedup_near gap cost live ?_
    have := Nat.mul_le_mul_left b time
    grind
  · exact fun s ok => shared_rate cost cut ok

/-! ## Three serial chains -/

/-- Jobs of one kind that wait for each other run one after another. -/
theorem kind_floor {P : Plan Stage} (ok : P.Valid p s) (kind : Nat → Stage) (price : Nat → Nat)
    (inside : ∀ k < K, kind k ∈ P.jobs) (paid : ∀ k, P.cost (kind k) = price k)
    (chain : ∀ k, kind k ∈ P.needs (kind (k+1))) : total price K ≤ P.makespan s := by
  have each (k : Nat) (lt : k < K) : total price (k+1) ≤ P.finish s (kind k) := by
    induction k with
    | zero =>
      rw [total_succ,total_zero,Plan.finish,paid]
      omega
    | succ k ih =>
      have before := ih (by omega)
      have order := ok.order (kind (k+1)) (inside _ lt) (kind k) (chain k)
      rw [total_succ,Plan.finish,paid]
      omega
  cases K with
  | zero => exact Nat.zero_le _
  | succ K =>
    exact Nat.le_trans (each K (by omega))
      ((P.makespan_le (s := s)).mp (Nat.le_refl _) _ (inside K (by omega)))

/-- The walk, the scan, the commits and the checksum are serial for every number of workers. -/
theorem shared_floor (ok : (c.plan K F R).Valid p s) :
    total c.walk K ≤ (c.plan K F R).makespan s ∧ K*c.place ≤ (c.plan K F R).makespan s ∧
      K*c.commit ≤ (c.plan K F R).makespan s ∧ total c.check K ≤ (c.plan K F R).makespan s := by
  refine ⟨kind_floor ok .walk c.walk ?_ ?_ ?_,?_,?_,kind_floor ok .check c.check ?_ ?_ ?_⟩
  case refine_4 =>
    rw [← total_const c.place K]
    exact kind_floor ok .place _ (fun k lt => mem_stages.mpr lt) (fun _ => rfl)
      fun k => by simp [Prices.plan,prior]
  case refine_5 =>
    rw [← total_const c.commit K]
    exact kind_floor ok .commit _ (fun k lt => mem_stages.mpr lt) (fun _ => rfl)
      fun k => by simp [Prices.plan,prior]
  all_goals
    first
    | exact fun k lt => mem_stages.mpr lt
    | exact fun _ => rfl
    | exact fun k => by simp [Prices.plan,prior]

/-- **A walk over the headers caps the throughput.** If the walk costs h per stop, and no
    stop covers more than G bytes, then no number of workers is faster than b G / h. -/
theorem walk_ceiling {stops : Nat → Nat} (paid : 0 < h)
    (covers : ∀ k < K, size k ≤ G*stops k)
    (ok : ((rates dc ec rc x a y (fun k => h*stops k) size share).plan K F R).Valid p s) :
    speedup (b*total size K)
      (((rates dc ec rc x a y (fun k => h*stops k) size share).plan K F R).makespan s) ≤
        ((b*G : Nat) : Rat)/(h : Rat) := by
  refine speedup_most paid ?_
  have floor := (shared_floor ok).1
  simp only [rates,total_mul] at floor
  have bytes : total size K ≤ G*total stops K := by
    rw [← total_mul]
    exact total_le covers
  have one := Nat.mul_le_mul_left (b*h) bytes
  have two := Nat.mul_le_mul_left (b*G) floor
  change _ ≤ b*G*((rates dc ec rc x a y (fun k => h*stops k) size share).plan K F R).makespan s
    at two
  grind

/-- **The block headers of one Zstandard frame.** A block holds at most 131072 bytes. A walk
    with cost h per header caps the throughput at 131072 / h bytes per time unit. -/
theorem header_ceiling {blocks : Nat → Nat} (paid : 0 < h)
    (covers : ∀ k < K, size k ≤ 131072*blocks k)
    (ok : ((rates dc ec rc x a y (fun k => h*blocks k) size share).plan K F R).Valid p s) :
    speedup (total size K)
      (((rates dc ec rc x a y (fun k => h*blocks k) size share).plan K F R).makespan s) ≤
        (131072 : Rat)/(h : Rat) := by
  have cap := walk_ceiling (b := 1) paid covers ok
  rw [Nat.one_mul,Nat.one_mul] at cap
  exact cap

/-- **Stored segment starts.** The walk visits one stored start per segment of G bytes. If G
    grows with the number of workers, the walk is one part in m, as `shared_scaling` asks. -/
theorem stored_starts {stops : Nat → Nat} (grows : m*p*h ≤ (dc+ec+rc)*G)
    (segments : G*total stops K ≤ total size K) :
    m*p*total (fun k => h*stops k) K ≤ (dc+ec+rc)*total size K := by
  rw [total_mul]
  have one := Nat.mul_le_mul_right (total stops K) grows
  have two := Nat.mul_le_mul_left (dc+ec+rc) segments
  grind

/-- **Groups have to grow with the number of workers.** If no group has more than S bytes, the
    commits cap the throughput at b S / y. -/
theorem commit_ceiling (paid : 0 < y) (few : ∀ k < K, size k ≤ S)
    (ok : ((rates dc ec rc x a y walk size share).plan K F R).Valid p s) :
    speedup (b*total size K) (((rates dc ec rc x a y walk size share).plan K F R).makespan s) ≤
      ((b*S : Nat) : Rat)/(y : Rat) := by
  refine speedup_most paid ?_
  have floor := (shared_floor ok).2.2.1
  change K*y ≤ _ at floor
  have bytes : total size K ≤ K*S := by simpa using total_le few
  have one := Nat.mul_le_mul_left (b*y) bytes
  have two := Nat.mul_le_mul_left (b*S) floor
  grind

/-- Exchange the order of summation. -/
theorem total_swap (g : Nat → Nat → Nat) (A B : Nat) :
    total (fun i => total (g i) B) A = total (fun j => total (fun i => g i j) A) B := by
  have sum (g h : Nat → Nat) (n : Nat) :
      total (fun k => g k+h k) n = total g n+total h n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total_succ,total_succ,total_succ,ih]
      omega
  induction A with
  | zero => simp
  | succ A ih =>
    rw [total_succ,ih,← sum]
    exact total_congr fun j _ => (total_succ (fun i => g i j) A).symm

/-- A group waits for the one R places in front of it, and one worker does its private work.
    So R times the time is at least the private work of all groups. -/
theorem ring_floor (ok : (c.plan K F R).Valid p s) (flight : 0 < R) :
    total c.decode K+total c.copy K ≤ R*(c.plan K F R).makespan s := by
  let g (k : Nat) : Nat := if k < K then c.decode k+c.copy k else 0
  have own (k since : Nat) (lt : k < K) (late : since ≤ s (.decode k)) :
      since+g k ≤ (c.plan K F R).finish s (.commit k) := by
    have one := ok.order (.place k) (mem_stages.mpr lt) (.decode k) (by simp [Prices.plan])
    have two := ok.order (.copy k) (mem_stages.mpr lt) (.place k) (by simp [Prices.plan])
    have three := ok.order (.commit k) (mem_stages.mpr lt) (.copy k) (by simp [Prices.plan])
    simp only [g,ite_eq_left lt]
    simp only [Plan.finish,Prices.plan] at *
    omega
  -- The groups i, i+R, i+2R and so on work one after another.
  have chain (i n : Nat) (lt : R*n+i < K) :
      total (fun j => g (R*j+i)) (n+1) ≤ (c.plan K F R).finish s (.commit (R*n+i)) := by
    induction n with
    | zero =>
      rw [total_succ,total_zero]
      exact own _ 0 lt (Nat.zero_le _)
    | succ n ih =>
      have back : R*(n+1)+i-R = R*n+i := by rw [Nat.mul_succ];omega
      have before := ih (by rw [Nat.mul_succ] at lt;omega)
      have wait := ok.order (.decode (R*(n+1)+i)) (mem_stages.mpr lt) (.commit (R*n+i))
        (List.mem_cons_of_mem _ (mem_room.mpr ⟨flight,by rw [Nat.mul_succ];omega,by rw [back]⟩))
      rw [total_succ]
      exact own _ _ lt (Nat.le_trans before wait)
  have strand (i n : Nat) : total (fun j => g (R*j+i)) n ≤ (c.plan K F R).makespan s := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      by_cases lt : R*n+i < K
      · exact Nat.le_trans (chain i n lt) (((c.plan K F R).makespan_le).mp (Nat.le_refl _) _
          (mem_stages.mpr lt))
      · rw [total_succ,show g (R*n+i) = 0 from ite_eq_right lt]
        exact ih
  have sum : total c.decode K+total c.copy K = total g K := by
    have split (n : Nat) (le : n ≤ K) : total g n = total c.decode n+total c.copy n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [total_succ,total_succ,total_succ,ih (by omega),
          show g n = c.decode n+c.copy n from ite_eq_left (by omega)]
        omega
    exact (split K (Nat.le_refl K)).symm
  have rows : total g ((K/R+1)*R) = total (fun a => total (fun b => g (R*a+b)) R) (K/R+1) := by
    rw [← total_grid]
    exact total_congr fun j _ => by rw [Nat.div_add_mod]
  have wide : K ≤ (K/R+1)*R := by
    have := Nat.div_add_mod K R
    have := Nat.mod_lt K flight
    rw [Nat.succ_mul,Nat.mul_comm]
    omega
  rw [sum]
  refine Nat.le_trans (total_mono g wide) ?_
  rw [rows,total_swap,← total_const ((c.plan K F R).makespan s) R]
  exact total_le fun i _ => strand i _

/-- **The number of groups in flight is a ceiling.** With R groups in flight no number of
    workers is faster than b R over the private cost per byte. -/
theorem ring_ceiling (flight : 0 < R) (paid : 0 < dc+ec)
    (ok : ((rates dc ec rc x a y walk size share).plan K F R).Valid p s) :
    speedup (b*total size K) (((rates dc ec rc x a y walk size share).plan K F R).makespan s) ≤
      ((b*R : Nat) : Rat)/((dc+ec : Nat) : Rat) := by
  refine speedup_most paid ?_
  have floor := ring_floor ok flight
  simp only [rates,total_mul,← Nat.add_mul] at floor
  have := Nat.mul_le_mul_left b floor
  change _ ≤ b*(R*((rates dc ec rc x a y walk size share).plan K F R).makespan s) at this
  grind

/-- **Memory grows with the square of the speedup.** N bytes take the time T with R groups in
    flight and at most S bytes per group. Then y (dc+ec) N² ≤ R S T². Large groups pay for
    the commits, and many groups keep the workers busy that execute them. -/
theorem memory_floor (flight : 0 < R) (few : ∀ k < K, size k ≤ S)
    (ok : ((rates dc ec rc x a y walk size share).plan K F R).Valid p s) :
    y*(dc+ec)*(total size K*total size K) ≤
      R*S*(((rates dc ec rc x a y walk size share).plan K F R).makespan s*
        ((rates dc ec rc x a y walk size share).plan K F R).makespan s) := by
  have ring := ring_floor ok flight
  simp only [rates,total_mul,← Nat.add_mul] at ring
  change _ ≤ R*((rates dc ec rc x a y walk size share).plan K F R).makespan s at ring
  have chain := (shared_floor ok).2.2.1
  change K*y ≤ _ at chain
  have bytes : total size K ≤ K*S := by simpa using total_le few
  generalize ((rates dc ec rc x a y walk size share).plan K F R).makespan s = T at *
  generalize total size K = N at *
  have one : y*N ≤ S*T := by
    have := Nat.mul_le_mul_left y bytes
    have := Nat.mul_le_mul_left S chain
    grind
  have := Nat.mul_le_mul one ring
  grind

/-- **A checksum over the whole output is one chain.** With x per byte no number of workers
    is faster than b / x. -/
theorem checksum_ceiling (paid : 0 < x)
    (ok : ((rates dc ec rc x a y walk size share).plan K F R).Valid p s) :
    speedup (b*total size K) (((rates dc ec rc x a y walk size share).plan K F R).makespan s) ≤
      (b : Rat)/(x : Rat) := by
  refine speedup_most paid ?_
  have floor := (shared_floor ok).2.2.2
  simp only [rates,total_mul] at floor
  have := Nat.mul_le_mul_left b floor
  change _ ≤ b*((rates dc ec rc x a y walk size share).plan K F R).makespan s at this
  grind

/-! ## Latency of the merge -/

/-- Only the last R terms count. -/
theorem total_tail {g : Nat → Nat} {u : Nat} (none : ∀ k < K-R, g k = 0)
    (most : ∀ k < K, g k ≤ u) : total g K ≤ R*u := by
  by_cases few : K ≤ R
  · refine Nat.le_trans (total_le most) ?_
    rw [total_const]
    exact Nat.mul_le_mul_right u few
  · obtain ⟨B,rfl⟩ : ∃ B, K = B+R := ⟨K-R,by omega⟩
    rw [Nat.add_sub_cancel] at none
    rw [total_add]
    have front := total_le (g := fun _ => 0) fun k lt => Nat.le_of_eq (none k lt)
    have back := total_le (K := R) (f := fun i => g (B+i)) (g := fun _ => u)
      fun i lt => most (B+i) (by omega)
    rw [total_const] at front back
    omega

/-- A job that needs j ends after it. -/
theorem Plan.later {P : Plan Stage} (ok : P.Valid p s) {i j : Stage} (mem : i ∈ P.jobs)
    (need : j ∈ P.needs i) (done : P.finish s i ≤ t) : P.finish s j ≤ t := by
  have := ok.order i mem j need
  unfold Plan.finish at *
  omega

/-- When the last group is executed, only the last R groups are not final. -/
theorem commits_done (ok : (c.plan K F R).Valid p s) (flight : 0 < R)
    (executed : ∀ k < K, (c.plan K F R).finish s (.copy k) ≤ t) (k : Nat) (lt : k < K-R) :
    (c.plan K F R).finish s (.commit k) ≤ t := by
  have last : (c.plan K F R).finish s (.commit (K-1-R)) ≤ t := by
    refine Plan.later ok (i := .decode (K-1)) (mem_stages.mpr (show K-1 < K by omega))
      (List.mem_cons_of_mem _ (mem_room.mpr ⟨flight,by omega,rfl⟩)) ?_
    refine Plan.later ok (i := .place (K-1)) (mem_stages.mpr (show K-1 < K by omega))
      (by simp [Prices.plan]) ?_
    exact Plan.later ok (i := .copy (K-1)) (mem_stages.mpr (show K-1 < K by omega))
      (by simp [Prices.plan]) (executed (K-1) (by omega))
  have back (n : Nat) (inside : k+n < K) (done : (c.plan K F R).finish s (.commit (k+n)) ≤ t) :
      (c.plan K F R).finish s (.commit k) ≤ t := by
    induction n with
    | zero => exact done
    | succ n ih =>
      exact ih (by omega) (Plan.later ok (i := .commit (k+n+1)) (mem_stages.mpr inside)
        (by simp [Prices.plan,prior]) done)
  exact back (K-1-R-k) (by omega) (by rwa [show k+(K-1-R-k) = K-1-R by omega])

/-- **Latency of the merge.** From any time t at which all groups are executed, the output is
    complete after a time that depends on the groups in flight and not on the length of the
    stream. With m p groups in flight this is a constant per worker. -/
theorem shared_latency (pos : 0 < p) (ok : (c.plan K (m*p) R).Valid p s)
    (greedy : (c.plan K (m*p) R).Greedy p s) (flight : 0 < R)
    (hf : ∀ k < K, ∀ i < m*p, c.fill k i ≤ f)
    (executed : ∀ k < K, (c.plan K (m*p) R).finish s (.copy k) ≤ t) :
    (c.plan K (m*p) R).makespan s-t ≤ R*(c.commit+(m+1)*f)+total c.check K := by
  have committed := commits_done ok flight executed
  have placed (k : Nat) (lt : k < K) : (c.plan K (m*p) R).finish s (.place k) ≤ t :=
    Plan.later ok (i := .copy k) (mem_stages.mpr lt) (by simp [Prices.plan]) (executed k lt)
  have decoded (k : Nat) (lt : k < K) : (c.plan K (m*p) R).finish s (.decode k) ≤ t :=
    Plan.later ok (i := .place k) (mem_stages.mpr lt) (by simp [Prices.plan]) (placed k lt)
  have walked (k : Nat) (lt : k < K) : (c.plan K (m*p) R).finish s (.walk k) ≤ t :=
    Plan.later ok (i := .decode k) (mem_stages.mpr lt) (by simp [Prices.plan]) (decoded k lt)
  have filled (k : Nat) (lt : k < K-R) (i : Nat) (less : i < m*p) :
      (c.plan K (m*p) R).finish s (.fill k i) ≤ t :=
    Plan.later ok (i := .commit k) (mem_stages.mpr (show k < K by omega))
      (by simp [Prices.plan,less]) (committed k lt)
  -- the longest path of unfinished jobs
  let level : Stage → Nat
    | .walk _ | .decode _ | .place _ | .copy _ => 0
    | .fill k _ => (k-(K-R))*(f+c.commit)+f
    | .commit k => (k+1-(K-R))*(f+c.commit)
    | .check k => (k+1-(K-R))*(f+c.commit)+total c.check (k+1)
  have lev : (c.plan K (m*p) R).Level s t level := by
    intro j mem open_
    replace mem := mem_stages.mp mem
    cases j with
    | walk k => exact absurd (walked k mem) (Nat.not_le_of_lt open_)
    | decode k => exact absurd (decoded k mem) (Nat.not_le_of_lt open_)
    | place k => exact absurd (placed k mem) (Nat.not_le_of_lt open_)
    | copy k => exact absurd (executed k mem) (Nat.not_le_of_lt open_)
    | fill k i =>
      have := hf k mem.1 i mem.2
      refine ⟨by simp only [Prices.plan,level];omega,fun j need unfinished => ?_⟩
      rcases List.mem_cons.mp need with rfl | need
      · exact absurd (executed k mem.1) (Nat.not_le_of_lt unfinished)
      · obtain ⟨n,rfl,rfl⟩ := mem_prior.mp need
        simp only [Prices.plan,level]
        omega
    | commit k =>
      have late : K-R ≤ k := Nat.le_of_not_lt fun lt =>
        absurd (committed k lt) (Nat.not_le_of_lt open_)
      have step : (k+1-(K-R))*(f+c.commit) = (k-(K-R))*(f+c.commit)+(f+c.commit) := by
        rw [show k+1-(K-R) = k-(K-R)+1 by omega,Nat.succ_mul]
      refine ⟨by simp only [Prices.plan,level];omega,fun j need unfinished => ?_⟩
      rcases List.mem_cons.mp need with rfl | need
      · exact absurd (executed k mem) (Nat.not_le_of_lt unfinished)
      rcases List.mem_append.mp need with need | need
      · obtain ⟨n,rfl,rfl⟩ := mem_prior.mp need
        simp only [Prices.plan,level]
        omega
      · obtain ⟨n,_,rfl⟩ := List.mem_map.mp need
        simp only [Prices.plan,level]
        omega
    | check k =>
      have := total_succ c.check k
      refine ⟨by simp only [Prices.plan,level];omega,fun j need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | need
      · simp only [Prices.plan,level]
        omega
      · obtain ⟨n,rfl,rfl⟩ := mem_prior.mp need
        have := Nat.mul_le_mul_right (f+c.commit) (show n+1-(K-R) ≤ n+1+1-(K-R) by omega)
        simp only [Prices.plan,level]
        omega
  have most (j : Stage) (mem : j ∈ (c.plan K (m*p) R).jobs) :
      level j ≤ R*(f+c.commit)+total c.check K := by
    replace mem := mem_stages.mp mem
    have all (k : Nat) (lt : k < K) : (k-(K-R))*(f+c.commit)+(f+c.commit) ≤ R*(f+c.commit) ∧
        (k+1-(K-R))*(f+c.commit) ≤ R*(f+c.commit) ∧
          total c.check (k+1) ≤ total c.check K := by
      refine ⟨?_,Nat.mul_le_mul_right _ (by omega),total_mono _ (by omega)⟩
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    cases j with
    | fill k i =>
      have := all k mem.1
      simp only [level]
      omega
    | commit k =>
      have := all k mem
      simp only [level]
      omega
    | check k =>
      have := all k mem
      simp only [level]
      omega
    | _ => exact Nat.zero_le _
  -- the work that is left
  have rest : (c.plan K (m*p) R).left s t ≤ R*(m*p*f)+(R*c.commit+total c.check K) := by
    have over (price : Nat → Nat) (kind : Nat → Stage)
        (done : ∀ k < K, (c.plan K (m*p) R).finish s (kind k) ≤ t) :
        total (fun k => min (price k) ((c.plan K (m*p) R).finish s (kind k)-t)) K ≤ 0 := by
      have := total_le (K := K) (g := fun _ => 0)
        (f := fun k => min (price k) ((c.plan K (m*p) R).finish s (kind k)-t)) fun k lt => by
          have := done k lt
          omega
      rwa [total_const,Nat.mul_zero] at this
    have walks := over c.walk .walk walked
    have decodes := over c.decode .decode decoded
    have places := over (fun _ => c.place) .place placed
    have copies := over c.copy .copy executed
    have commits : total (fun k => min c.commit
        ((c.plan K (m*p) R).finish s (.commit k)-t)) K ≤ R*c.commit :=
      total_tail (fun k lt => by have := committed k lt;omega) fun k _ => Nat.min_le_left ..
    have checks : total (fun k => min (c.check k)
        ((c.plan K (m*p) R).finish s (.check k)-t)) K ≤ total c.check K :=
      total_le fun k _ => Nat.min_le_left ..
    have fills : total (fun k => total (fun i => min (c.fill k i)
        ((c.plan K (m*p) R).finish s (.fill k i)-t)) (m*p)) K ≤ R*(m*p*f) := by
      refine total_tail (fun k lt => ?_) fun k lt => ?_
      · have := total_le (K := m*p) (g := fun _ => 0) (f := fun i => min (c.fill k i)
          ((c.plan K (m*p) R).finish s (.fill k i)-t)) fun i less => by
            have := filled k lt i less
            omega
        rw [total_const,Nat.mul_zero] at this
        exact Nat.le_zero.mp this
      · rw [← total_const f (m*p)]
        exact total_le fun i less => Nat.le_trans (Nat.min_le_left ..) (hf k lt i less)
    rw [← total_grid fun k i => min (c.fill k i)
      ((c.plan K (m*p) R).finish s (.fill k i)-t)] at fills
    have split : (c.plan K (m*p) R).left s t =
        total (fun k => min (c.walk k) ((c.plan K (m*p) R).finish s (.walk k)-t)) K+
        (total (fun k => min (c.decode k) ((c.plan K (m*p) R).finish s (.decode k)-t)) K+
        (total (fun k => min c.place ((c.plan K (m*p) R).finish s (.place k)-t)) K+
        (total (fun k => min (c.copy k) ((c.plan K (m*p) R).finish s (.copy k)-t)) K+
        (total (fun j => min (c.fill (j/(m*p)) (j%(m*p)))
          ((c.plan K (m*p) R).finish s (.fill (j/(m*p)) (j%(m*p)))-t)) (K*(m*p))+
        (total (fun k => min c.commit ((c.plan K (m*p) R).finish s (.commit k)-t)) K+
          total (fun k => min (c.check k)
            ((c.plan K (m*p) R).finish s (.check k)-t)) K))))) := by
      simp only [Plan.left,total]
      change (List.map _ (stages K (m*p))).sum = _
      simp only [stages,List.map_append,List.sum_append,List.map_map,Function.comp_def]
      rfl
    rw [split]
    omega
  have bound := (c.plan K (m*p) R).greedy_makespan pos greedy lev most
  generalize (c.plan K (m*p) R).makespan s-t = T at bound ⊢
  refine Nat.le_of_mul_le_mul_left ?_ pos
  refine Nat.le_trans bound (Nat.le_trans (Nat.add_le_add_right rest _) ?_)
  obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
  rw [Nat.add_sub_cancel]
  have : R*c.commit ≤ R*(f+c.commit) := Nat.mul_le_mul_left R (by omega)
  grind

end RCompress.Workers
