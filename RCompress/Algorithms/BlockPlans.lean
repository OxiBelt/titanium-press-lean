import RCompress.Cost.GreedySchedule

/-!
Where to end blocks if the whole input is known.

The input is a list of pieces. Each has the work of its decoder and the bytes that a cut
in front of it loses. A plan divides the pieces into blocks, which decode on their own.
The budget rule looks for the shortest longest block among all plans whose losses stay
within a budget. `least` computes the smallest loss for a limit on the blocks, and the
rule takes the smallest limit that the budget allows.

The rule does not know the number of workers. `budget_workers` says that this costs less
than a factor of two on any number of them, and `budget_wide` that it costs nothing on as
many workers as there are blocks.

A rule for the length of the input alone cannot be followed by an encoder that has to
decide before it has seen the end, as `equal_late` shows for blocks of the same length.

Works and losses are given numbers. The module makes no claim about how to estimate them.
-/
namespace RCompress.BlockPlans
open Workers

structure Piece where
  /-- The work of the decoder. -/
  work : Nat
  /-- The bytes that a cut in front of the piece loses. -/
  loss : Nat
  deriving DecidableEq, Repr

variable {m m' o n p budget : Nat} {ps a : List Piece} {bs : List (List Piece)}

def workOf (b : List Piece) : Nat := (b.map Piece.work).sum

/-- The bytes that a cut in front of a block loses. -/
def lossAt (b : List Piece) : Nat := (b.head?.map Piece.loss).getD 0

/-- The losses of a list of blocks that all have a cut in front of them. -/
def losses (bs : List (List Piece)) : Nat := (bs.map lossAt).sum

/-- The input starts with a block, so there is no cut in front of the first one. -/
def lossOf (bs : List (List Piece)) : Nat := losses bs.tail

/-- The work of the longest block. -/
def longest (bs : List (List Piece)) : Nat := (bs.map workOf).foldr max 0

/-- Blocks with at least one piece each that are the input together. -/
structure IsPlan (ps : List Piece) (bs : List (List Piece)) : Prop where
  all : bs.flatten = ps
  full : ∀ b ∈ bs, b ≠ []

theorem longest_le : longest bs ≤ m ↔ ∀ b ∈ bs, workOf b ≤ m := by
  induction bs with
  | nil => simp [longest]
  | cons b bs ih =>
    have : longest (b::bs) = max (workOf b) (longest bs) := rfl
    rw [this,Nat.max_le,ih]
    simp

theorem workOf_append (a b : List Piece) : workOf (a++b) = workOf a+workOf b := by
  simp [workOf]

theorem workOf_flatten (bs : List (List Piece)) :
    workOf bs.flatten = (bs.map workOf).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.flatten_cons,workOf_append,ih];rfl

/-! ## The smallest loss for a limit -/

/-- The smallest loss behind an open block with the work `o`, if no block may have more work
    than m. `none` says that a piece is too long. -/
def least (m : Nat) : Nat → List Piece → Option Nat
  | o, [] => if o ≤ m then some 0 else none
  | o, p::ps =>
    if o ≤ m then
      match least m (o+p.work) ps, least m p.work ps with
      | some go, some cut => some (min go (p.loss+cut))
      | some go, none => some go
      | none, some cut => some (p.loss+cut)
      | none, none => none
    else none

/-- **The computed loss is a lower bound.** The open block goes on with `a`, and the blocks
    `bs` follow. -/
theorem least_le (whole : a++bs.flatten = ps) (full : ∀ b ∈ bs, b ≠ [])
    (open_ : o+workOf a ≤ m) (short : ∀ b ∈ bs, workOf b ≤ m) :
    ∃ l, least m o ps = some l ∧ l ≤ losses bs := by
  induction ps generalizing o a bs with
  | nil =>
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp whole
    refine ⟨0,?_,Nat.zero_le _⟩
    have : o ≤ m := by simpa [workOf] using open_
    simp [least,this]
  | cons p ps ih =>
    have fits : o ≤ m := Nat.le_trans (Nat.le_add_right ..) open_
    cases a with
    | cons q a =>
      rw [List.cons_append,List.cons.injEq] at whole
      obtain ⟨rfl,whole⟩ := whole
      have : o+q.work+workOf a ≤ m := by simpa [workOf,Nat.add_assoc] using open_
      obtain ⟨l,eq,le⟩ := ih whole full this short
      simp only [least,fits,ite_true,eq]
      cases least m q.work ps with
      | none => exact ⟨l,rfl,le⟩
      | some cut => exact ⟨_,rfl,Nat.le_trans (Nat.min_le_left ..) le⟩
    | nil =>
      cases bs with
      | nil => simp at whole
      | cons b bs =>
        cases b with
        | nil => exact absurd rfl (full [] (by simp))
        | cons q b =>
          rw [List.nil_append,List.flatten_cons,List.cons_append,List.cons.injEq] at whole
          obtain ⟨rfl,whole⟩ := whole
          have own : q.work+workOf b ≤ m := by
            simpa [workOf] using short (q::b) (by simp)
          obtain ⟨l,eq,le⟩ := ih whole (fun b mem => full b (List.mem_cons_of_mem _ mem)) own
            (fun b mem => short b (List.mem_cons_of_mem _ mem))
          have sum : losses ((q::b)::bs) = q.loss+losses bs := by simp [losses,lossAt]
          simp only [least,fits,ite_true,eq,sum]
          cases least m (o+q.work) ps with
          | none => exact ⟨_,rfl,by omega⟩
          | some go => exact ⟨_,rfl,by omega⟩

/-- **Some plan has the computed loss.** -/
theorem least_plan {l : Nat} (eq : least m o ps = some l) :
    ∃ a bs, a++bs.flatten = ps ∧ (∀ b ∈ bs, b ≠ []) ∧ o+workOf a ≤ m ∧
      (∀ b ∈ bs, workOf b ≤ m) ∧ losses bs = l := by
  induction ps generalizing o l with
  | nil =>
    have : o ≤ m ∧ 0 = l := by
      unfold least at eq
      split at eq <;> simp_all
    exact ⟨[],[],rfl,by simp,by simpa [workOf] using this.1,by simp,this.2⟩
  | cons p ps ih =>
    have fits : o ≤ m := by
      unfold least at eq
      split at eq
      · assumption
      · cases eq
    -- The block goes on with p, or p starts the next one.
    have go {l : Nat} (eq : least m (o+p.work) ps = some l) : ∃ a bs, a++bs.flatten = p::ps ∧
        (∀ b ∈ bs, b ≠ []) ∧ o+workOf a ≤ m ∧ (∀ b ∈ bs, workOf b ≤ m) ∧ losses bs = l := by
      obtain ⟨a,bs,whole,full,own,short,sum⟩ := ih eq
      refine ⟨p::a,bs,by rw [List.cons_append,whole],full,?_,short,sum⟩
      simpa [workOf,Nat.add_assoc] using own
    have cut {l : Nat} (eq : least m p.work ps = some l) : ∃ a bs, a++bs.flatten = p::ps ∧
        (∀ b ∈ bs, b ≠ []) ∧ o+workOf a ≤ m ∧ (∀ b ∈ bs, workOf b ≤ m) ∧
          losses bs = p.loss+l := by
      obtain ⟨a,bs,whole,full,own,short,sum⟩ := ih eq
      refine ⟨[],(p::a)::bs,?_,?_,by simpa [workOf] using fits,?_,?_⟩
      · rw [List.nil_append,List.flatten_cons,List.cons_append,whole]
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | mem
        · simp
        · exact full b mem
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | mem
        · simpa [workOf] using own
        · exact short b mem
      · rw [← sum]
        simp [losses,lossAt]
    simp only [least,fits,ite_true] at eq
    split at eq
    · next g c hg hc =>
      cases eq
      rcases Nat.le_total g (p.loss+c) with le | le
      · rw [Nat.min_eq_left le]
        exact go hg
      · rw [Nat.min_eq_right le]
        exact cut hc
    · next g hg _ => cases eq;exact go hg
    · next c _ hc => cases eq;exact cut hc
    · cases eq

/-! ## The budget rule -/

/-- The limit m allows a plan within the budget. -/
def Allows (budget : Nat) (ps : List Piece) (m : Nat) : Prop :=
  ∃ bs, IsPlan ps bs ∧ lossOf bs ≤ budget ∧ longest bs ≤ m

/-- The rule decides this with one pass over the pieces. -/
theorem allows_iff {p : Piece} : Allows budget (p::ps) m ↔
    ∃ l, least m p.work ps = some l ∧ l ≤ budget := by
  constructor
  · rintro ⟨bs,plan,loss,long⟩
    have short := longest_le.mp long
    cases bs with
    | nil => cases plan.all
    | cons b bs =>
      cases b with
      | nil => exact absurd rfl (plan.full [] (by simp))
      | cons q b =>
        have whole := plan.all
        rw [List.flatten_cons,List.cons_append,List.cons.injEq] at whole
        obtain ⟨rfl,whole⟩ := whole
        obtain ⟨l,eq,le⟩ := least_le (m := m) (o := q.work) whole
          (fun b mem => plan.full b (List.mem_cons_of_mem _ mem))
          (by simpa [workOf] using short (q::b) (by simp))
          (fun b mem => short b (List.mem_cons_of_mem _ mem))
        exact ⟨l,eq,Nat.le_trans le loss⟩
  · rintro ⟨l,eq,le⟩
    obtain ⟨a,bs,whole,full,own,short,sum⟩ := least_plan eq
    refine ⟨(p::a)::bs,⟨by rw [List.flatten_cons,List.cons_append,whole],?_⟩,?_,?_⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp
      · exact full b mem
    · show losses bs ≤ budget
      omega
    · refine longest_le.mpr fun b mem => ?_
      rcases List.mem_cons.mp mem with rfl | mem
      · simpa [workOf] using own
      · exact short b mem

/-- A higher limit allows more, so the smallest one can be found by halving. -/
theorem allows_mono (le : m ≤ m') (ok : Allows budget ps m) : Allows budget ps m' := by
  obtain ⟨bs,plan,loss,long⟩ := ok
  exact ⟨bs,plan,loss,Nat.le_trans long le⟩

/-- One block loses nothing. -/
theorem allows_one (budget : Nat) (ps : List Piece) : Allows budget ps (workOf ps) := by
  cases ps with
  | nil => exact ⟨[],⟨rfl,by simp⟩,Nat.zero_le _,Nat.zero_le _⟩
  | cons p ps =>
    refine ⟨[p::ps],⟨by simp,by simp⟩,Nat.zero_le _,?_⟩
    exact longest_le.mpr (by simp)

/-- The test of the rule for one limit. -/
def allowed (budget : Nat) : List Piece → Nat → Bool
  | [], _ => true
  | p::ps, m => match least m p.work ps with
    | some l => decide (l ≤ budget)
    | none => false

theorem allowed_iff : allowed budget ps m = true ↔ Allows budget ps m := by
  cases ps with
  | nil => exact ⟨fun _ => ⟨[],⟨rfl,by simp⟩,Nat.zero_le _,Nat.zero_le _⟩,fun _ => rfl⟩
  | cons p ps =>
    rw [allows_iff]
    simp only [allowed]
    cases least m p.work ps <;> simp

/-- The smallest number from `low` to `high` that passes the test, by halving. -/
def halve (ok : Nat → Bool) (low high : Nat) : Nat :=
  if low < high then
    if ok ((low+high)/2) then halve ok low ((low+high)/2) else halve ok ((low+high)/2+1) high
  else high
termination_by high-low

theorem halve_spec {ok : Nat → Bool} (mono : ∀ i j, i ≤ j → ok i = true → ok j = true)
    {low high : Nat} (last : ok high = true) : ok (halve ok low high) = true ∧
      ∀ i, low ≤ i → ok i = true → halve ok low high ≤ max i low := by
  fun_induction halve ok low high with
  | case1 low high lt pass ih =>
    exact ih pass
  | case2 low high lt fail ih =>
    obtain ⟨one,two⟩ := ih last
    refine ⟨one,fun i le pass => ?_⟩
    have above : (low+high)/2 < i := by
      refine Nat.lt_of_not_le fun below => fail ?_
      exact mono _ _ below pass
    have := two i above pass
    omega
  | case3 low high ge =>
    exact ⟨last,fun i le _ => by omega⟩

/-- **The budget rule.** The smallest limit that the budget allows. -/
def best (budget : Nat) (ps : List Piece) : Nat :=
  halve (allowed budget ps) 0 (workOf ps)

theorem best_spec (budget : Nat) (ps : List Piece) :
    Allows budget ps (best budget ps) ∧ ∀ i, Allows budget ps i → best budget ps ≤ i := by
  have mono (i j : Nat) (le : i ≤ j) (ok : allowed budget ps i = true) :
      allowed budget ps j = true := allowed_iff.mpr (allows_mono le (allowed_iff.mp ok))
  obtain ⟨one,two⟩ := halve_spec (low := 0) mono (allowed_iff.mpr (allows_one budget ps))
  refine ⟨allowed_iff.mp one,fun i ok => ?_⟩
  exact Nat.le_trans (two i (Nat.zero_le _) (allowed_iff.mpr ok)) (by simp)

/-- **No plan within the budget has a shorter longest block.** -/
theorem best_le (plan : IsPlan ps bs) (loss : lossOf bs ≤ budget) :
    best budget ps ≤ longest bs :=
  (best_spec budget ps).2 _ ⟨bs,plan,loss,Nat.le_refl _⟩

/-- The plan of the rule. -/
theorem best_plan (budget : Nat) (ps : List Piece) :
    ∃ bs, IsPlan ps bs ∧ lossOf bs ≤ budget ∧ longest bs = best budget ps := by
  obtain ⟨bs,plan,loss,long⟩ := (best_spec budget ps).1
  exact ⟨bs,plan,loss,Nat.le_antisymm long (best_le plan loss)⟩

/-- A larger budget never makes the longest block longer. -/
theorem best_budget {more : Nat} (le : budget ≤ more) : best more ps ≤ best budget ps := by
  obtain ⟨bs,plan,loss,long⟩ := best_plan budget ps
  exact long ▸ best_le plan (Nat.le_trans loss le)

/-! ## Workers -/

/-- Every block is a job, and none needs another one. -/
def jobs (bs : List (List Piece)) : Plan Nat where
  jobs := List.range bs.length
  cost k := workOf (bs[k]?.getD [])
  needs _ := []
  rank _ := 0
  closed := by simp

theorem jobs_work (bs : List (List Piece)) : (jobs bs).work = workOf bs.flatten := by
  rw [workOf_flatten]
  show ((List.range bs.length).map fun k => workOf (bs[k]?.getD [])).sum = _
  congr 1
  refine List.ext_getElem (by simp) fun k _ lt => ?_
  have : k < bs.length := by simpa using lt
  simp [this]

theorem cost_le (k : Nat) : (jobs bs).cost k ≤ longest bs := by
  show workOf (bs[k]?.getD []) ≤ _
  rcases Nat.lt_or_ge k bs.length with lt | ge
  · rw [List.getElem?_eq_getElem lt]
    exact longest_le.mp (Nat.le_refl _) _ (List.getElem_mem lt)
  · rw [List.getElem?_eq_none ge]
    exact Nat.zero_le _

/-- No schedule ends before the longest block. -/
theorem longest_time (s : Nat → Nat) : longest bs ≤ (jobs bs).makespan s := by
  refine longest_le.mpr fun b mem => ?_
  obtain ⟨k,lt,rfl⟩ := List.getElem_of_mem mem
  have := ((jobs bs).makespan_le (s := s)).mp (Nat.le_refl _) k (List.mem_range.mpr lt)
  have cost : (jobs bs).cost k = workOf bs[k] := by simp [jobs,lt]
  unfold Plan.finish at this
  omega

/-- **A speedup needs as many blocks.** On any number of workers, the time is at least the
    work divided by the number of blocks. -/
theorem blocks_needed (plan : IsPlan ps bs) (s : Nat → Nat) :
    workOf ps ≤ bs.length*(jobs bs).makespan s := by
  rw [← plan.all,workOf_flatten]
  have each := longest_le.mp (longest_time (bs := bs) s)
  generalize (jobs bs).makespan s = t at each
  clear plan
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have := each b (by simp)
    have := ih fun b mem => each b (List.mem_cons_of_mem _ mem)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The time of any order of the blocks in which no worker waits. -/
theorem greedy_time {s : Nat → Nat} (pos : 0 < p) (greedy : (jobs bs).Greedy p s) :
    p*(jobs bs).makespan s ≤ workOf bs.flatten+(p-1)*longest bs := by
  have level : (jobs bs).Level s 0 (jobs bs).cost :=
    fun j _ _ => ⟨Nat.le_refl _,fun i need => absurd need (by simp [jobs])⟩
  have := (jobs bs).greedy_makespan pos greedy level fun j _ => cost_le j
  have := (jobs bs).left_work (s := s) 0
  rw [jobs_work] at this
  rw [Nat.sub_zero] at *
  omega

/-- **The budget rule is good for any number of workers.** Its plan, in any order in which
    no worker waits, takes less than twice the time of any plan within the budget and any
    schedule on as many workers. -/
theorem budget_workers {bs' : List (List Piece)} {s s' : Nat → Nat} (pos : 0 < p)
    (plan : IsPlan ps bs) (long : longest bs = best budget ps) (greedy : (jobs bs).Greedy p s)
    (other : IsPlan ps bs') (loss : lossOf bs' ≤ budget) (ok : (jobs bs').Valid p s') :
    p*(jobs bs).makespan s ≤ (2*p-1)*(jobs bs').makespan s' := by
  have time := greedy_time pos greedy
  have load := (jobs bs').work_law ok
  have span := Nat.le_trans (best_le other loss) (longest_time (bs := bs') s')
  rw [jobs_work,other.all] at load
  rw [plan.all,long] at time
  generalize (jobs bs').makespan s' = t at *
  have : (p-1)*best budget ps ≤ (p-1)*t := Nat.mul_le_mul_left _ span
  have : (2*p-1)*t = p*t+(p-1)*t := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

/-- **With a worker for every block it is the best.** No plan within the budget is decoded
    faster, on any number of workers and in any order. -/
theorem budget_wide {bs' : List (List Piece)} {s s' : Nat → Nat} (wide : bs.length ≤ p)
    (long : longest bs = best budget ps) (greedy : (jobs bs).Greedy p s)
    (other : IsPlan ps bs') (loss : lossOf bs' ≤ budget) :
    (jobs bs).makespan s ≤ (jobs bs').makespan s' := by
  refine Nat.le_trans ?_ (Nat.le_trans (long ▸ best_le other loss) (longest_time s'))
  refine ((jobs bs).makespan_le).mpr fun j mem => ?_
  -- A block that has not started leaves a worker for itself.
  have now : s j = 0 := by
    refine Nat.eq_zero_of_not_pos fun late => ?_
    have some_ : (jobs bs).running s 0 < p := by
      refine Nat.lt_of_lt_of_le ?_ (Nat.le_trans (Nat.le_of_eq (List.length_range ..)) wide)
      refine Nat.lt_of_le_of_ne List.countP_le_length fun all => ?_
      have := (List.countP_eq_length.mp all) j mem
      simp only [decide_eq_true_eq] at this
      omega
    obtain ⟨i,need,_⟩ := greedy j mem 0 late some_
    exact absurd need (by simp [jobs])
  unfold Plan.finish
  rw [now,Nat.zero_add]
  exact cost_le j

/-! ## Rules that only look at the length -/

/-- Whether an input of n bytes has a cut at p, if it has K blocks of the same length, the
    last one of which may be shorter. -/
def equal (K n p : Nat) : Bool := decide (0 < p ∧ p < n ∧ (n+K-1)/K ∣ p)

/-- The decision for p is made at the latest d bytes behind p. -/
def Within (d : Nat) (cut : Nat → Nat → Bool) : Prop :=
  ∀ n n' p, p+d ≤ n → p+d ≤ n' → cut n p = cut n' p

/-- **Equal blocks cannot be decided on the way**, whatever the delay is. So no encoder with
    a limited buffer writes them for inputs of unknown length. -/
theorem equal_late {K : Nat} (some_ : 2 ≤ K) (d : Nat) : ¬ Within d (equal K) := by
  intro within
  -- The first cut of K (d+1) bytes is at d+1, that of K (d+2) bytes is behind it.
  have size (k : Nat) : (K*k+K-1)/K = k := by
    have : K*k+K-1 = K-1+K*k := by omega
    rw [this,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have two (k : Nat) : 2*k ≤ K*k := Nat.mul_le_mul_right k some_
  have same := within (K*(d+1)) (K*(d+2)) (d+1) (by have := two (d+1);omega)
    (by have := two (d+2);omega)
  have here : equal K (K*(d+1)) (d+1) = true := by
    have := two (d+1)
    simp only [equal,size,decide_eq_true_eq]
    exact ⟨by omega,by omega,Nat.dvd_refl _⟩
  have later : equal K (K*(d+2)) (d+1) = false := by
    simp only [equal,size,decide_eq_false_iff_not]
    rintro ⟨_,_,div⟩
    have := Nat.le_of_dvd (by omega) div
    omega
  rw [here,later] at same
  cases same

/-- **The best plan cannot be decided on the way either.** With 2 k equal pieces and a budget
    for one cut the cut is behind k pieces, so its place depends on the end of the input. -/
theorem best_late {k : Nat} (pos : 0 < k) (plan : IsPlan (List.replicate (2*k) ⟨1,1⟩) bs)
    (loss : lossOf bs ≤ 1) (long : longest bs = best 1 (List.replicate (2*k) ⟨1,1⟩)) :
    bs.map workOf = [k,k] := by
  have work (n : Nat) : workOf (List.replicate n ⟨1,1⟩) = n := by simp [workOf]
  have half : longest bs ≤ k := by
    have two : IsPlan (List.replicate (2*k) ⟨1,1⟩)
        [List.replicate k (⟨1,1⟩ : Piece),List.replicate k ⟨1,1⟩] := by
      refine ⟨by simp [Nat.two_mul],fun b mem => ?_⟩
      have : b = List.replicate k ⟨1,1⟩ := by simpa using mem
      rw [this]
      simp
      omega
    refine long ▸ Nat.le_trans (best_le two ?_) (longest_le.mpr fun b mem => ?_)
    · cases k with
      | zero => omega
      | succ k => simp [lossOf,losses,lossAt,List.replicate_succ]
    · have : b = List.replicate k ⟨1,1⟩ := by simpa using mem
      rw [this,work]
      exact Nat.le_refl _
  have short := longest_le.mp half
  have sum : (bs.map workOf).sum = 2*k := by rw [← workOf_flatten,plan.all,work]
  -- Every cut loses one byte, so there is at most one.
  have one (b : List Piece) (mem : b ∈ bs) : lossAt b = 1 := by
    cases b with
    | nil => exact absurd rfl (plan.full _ mem)
    | cons q b =>
      have : q ∈ bs.flatten := List.mem_flatten.mpr ⟨_,mem,by simp⟩
      rw [plan.all] at this
      rw [List.eq_of_mem_replicate this]
      rfl
  match bs, short, sum, one, loss with
  | [], _, sum, _, _ => simp at sum;omega
  | [b], short, sum, _, _ =>
    have := short b (by simp)
    simp at sum
    omega
  | [b,c], short, sum, _, _ =>
    have := short b (by simp)
    have := short c (by simp)
    simp at sum ⊢
    omega
  | b::c::d::rest, _, _, one, loss =>
    have two := one c (by simp)
    have three := one d (by simp)
    simp [lossOf,losses,two,three] at loss
    omega

end RCompress.BlockPlans
