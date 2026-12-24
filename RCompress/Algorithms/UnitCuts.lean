import Init

/-!
Cuts that stay within a budget of lost bytes.

A cut in front of a segment makes the segments behind it independent of the ones before
it and costs some bytes. The rule cuts when the losses so far and the new one are at most
the share num/den of the bytes in front of the segment. The losses then never exceed that
share. If a cut costs at most L bytes and every segment has at least a bytes, a constant
number of segments always contains a cut. The number of units therefore grows with the
input.

Sizes and losses are given numbers. The rule reads the sizes of earlier segments and the
loss of one cut, so both may depend on earlier decisions. It may also read estimates that
are known before a coder runs, lower ones for the sizes and upper ones for the losses. How
an encoder finds the loss of a cut is outside this module.
-/
namespace RCompress.UnitCuts

variable {num den size spent a L g n : Nat} {segs more : List (Nat × Nat)}

/-- Cut if the loss fits into the budget. -/
def fits (num den size spent loss : Nat) : Bool := decide (den*(spent+loss) ≤ num*size)

/-- Decisions for a list of segments, each with its size and the loss of a cut in front of
    it. `size` and `spent` count the bytes and the losses so far. -/
def cuts (num den : Nat) : Nat → Nat → List (Nat × Nat) → List Bool
  | _, _, [] => []
  | size, spent, (a,l)::rest =>
    let cut := fits num den size spent l
    cut :: cuts num den (size+a) (if cut then spent+l else spent) rest

/-- Bytes and losses behind a list of segments. -/
def account (num den : Nat) : Nat → Nat → List (Nat × Nat) → Nat × Nat
  | size, spent, [] => (size,spent)
  | size, spent, (a,l)::rest =>
    account num den (size+a) (if fits num den size spent l then spent+l else spent) rest

@[simp] theorem cuts_length : (cuts num den size spent segs).length = segs.length := by
  induction segs generalizing size spent with
  | nil => rfl
  | cons s segs ih => rw [cuts,List.length_cons,ih,List.length_cons]

theorem account_append : account num den size spent (segs++more) =
    account num den (account num den size spent segs).1 (account num den size spent segs).2
      more := by
  induction segs generalizing size spent with
  | nil => rfl
  | cons s segs ih => rw [List.cons_append,account,ih,account]

theorem cuts_append : cuts num den size spent (segs++more) = cuts num den size spent segs++
    cuts num den (account num den size spent segs).1 (account num den size spent segs).2
      more := by
  induction segs generalizing size spent with
  | nil => rfl
  | cons s segs ih => rw [List.cons_append,cuts,ih,cuts,account,List.cons_append]

/-- The account adds the sizes of all segments and the losses of the cuts. -/
theorem account_sum : (account num den size spent segs).1 = size+(segs.map Prod.fst).sum ∧
    (account num den size spent segs).2 = spent+
      ((segs.zip (cuts num den size spent segs)).map fun x => if x.2 then x.1.2 else 0).sum := by
  induction segs generalizing size spent with
  | nil => exact ⟨rfl,rfl⟩
  | cons s segs ih =>
    obtain ⟨h1,h2⟩ := ih (size := size+s.1)
      (spent := if fits num den size spent s.2 then spent+s.2 else spent)
    refine ⟨?_,?_⟩
    · rw [account,h1,List.map_cons,List.sum_cons]
      omega
    · rw [account,h2,cuts,List.zip_cons_cons,List.map_cons,List.sum_cons]
      dsimp only
      split <;> omega

/-- **The losses never exceed the budget**, at the end of every prefix of the input. -/
theorem within (start : den*spent ≤ num*size) :
    den*(account num den size spent segs).2 ≤ num*(account num den size spent segs).1 := by
  induction segs generalizing size spent with
  | nil => exact start
  | cons s segs ih =>
    rw [account]
    refine ih ?_
    have grow : num*size ≤ num*(size+s.1) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    split
    next fit =>
      have := of_decide_eq_true fit
      exact Nat.le_trans this grow
    next => exact Nat.le_trans start grow

/-- Losses of the whole run in terms of sums. -/
theorem loss_share : den*((segs.zip (cuts num den 0 0 segs)).map
    fun x => if x.2 then x.1.2 else 0).sum ≤ num*(segs.map Prod.fst).sum := by
  have ok := within (num := num) (den := den) (size := 0) (spent := 0) (segs := segs)
    (Nat.zero_le _)
  rw [account_sum.1,account_sum.2,Nat.zero_add,Nat.zero_add] at ok
  exact ok

/-- **Estimates are enough.** The rule may read numbers that are known before a segment is
    coded. If they are at most the sizes and at least the losses, the losses of its cuts stay
    within the share of the bytes. `real` has the sizes and the losses. -/
theorem estimates_share {real : List (Nat × Nat)} (same : real.length = segs.length)
    (bounds : ∀ x ∈ segs.zip real, x.1.1 ≤ x.2.1 ∧ x.2.2 ≤ x.1.2) :
    den*((real.zip (cuts num den 0 0 segs)).map fun x => if x.2 then x.1.2 else 0).sum ≤
      num*(real.map Prod.fst).sum := by
  have sums : ∀ (segs real : List (Nat × Nat)) (cs : List Bool), real.length = segs.length →
      (∀ x ∈ segs.zip real, x.1.1 ≤ x.2.1 ∧ x.2.2 ≤ x.1.2) →
      (segs.map Prod.fst).sum ≤ (real.map Prod.fst).sum ∧
        ((real.zip cs).map fun x => if x.2 then x.1.2 else 0).sum ≤
          ((segs.zip cs).map fun x => if x.2 then x.1.2 else 0).sum := by
    intro segs
    induction segs with
    | nil =>
      intro real cs same _
      rw [List.eq_nil_of_length_eq_zero same]
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons s segs ih =>
      intro real cs same bounds
      cases real with
      | nil => contradiction
      | cons r real =>
        have own := bounds (s,r) (by rw [List.zip_cons_cons];exact List.mem_cons_self)
        have rest := fun cs => ih real cs (Nat.succ.inj same) fun x mem =>
          bounds x (by rw [List.zip_cons_cons];exact List.mem_cons_of_mem _ mem)
        dsimp only at own
        refine ⟨?_,?_⟩
        · have := (rest cs).1
          simp only [List.map_cons,List.sum_cons]
          omega
        · cases cs with
          | nil => exact Nat.le_refl _
          | cons c cs =>
            have := (rest cs).2
            simp only [List.zip_cons_cons,List.map_cons,List.sum_cons]
            cases c <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  obtain ⟨size,lost⟩ := sums segs real (cuts num den 0 0 segs) same bounds
  exact Nat.le_trans (Nat.mul_le_mul_left _ lost)
    (Nat.le_trans loss_share (Nat.mul_le_mul_left _ size))

/-- While nothing is cut, the budget grows. After g segments it covers any loss. -/
theorem cut_soon (start : den*spent ≤ num*size) (least : ∀ s ∈ segs, a ≤ s.1)
    (most : ∀ s ∈ segs, s.2 ≤ L) (enough : den*L ≤ num*(g*a)) (long : g < segs.length) :
    true ∈ (cuts num den size spent segs).take (g+1) := by
  have general : ∀ (g : Nat) (segs : List (Nat × Nat)) (size : Nat),
      (∀ s ∈ segs, a ≤ s.1) → (∀ s ∈ segs, s.2 ≤ L) →
      den*(spent+L) ≤ num*(size+g*a) → g < segs.length →
      true ∈ (cuts num den size spent segs).take (g+1) := by
    intro g
    induction g with
    | zero =>
      intro segs size _ most enough long
      cases segs with
      | nil => contradiction
      | cons s segs =>
        have small := most s List.mem_cons_self
        have fit : fits num den size spent s.2 = true := by
          refine decide_eq_true ?_
          have : den*(spent+s.2) ≤ den*(spent+L) := Nat.mul_le_mul_left _ (by omega)
          simp only [Nat.zero_mul,Nat.add_zero] at enough
          exact Nat.le_trans this enough
        rw [cuts]
        simp [fit]
    | succ g ih =>
      intro segs size least most enough long
      cases segs with
      | nil => contradiction
      | cons s segs =>
        rw [cuts]
        by_cases fit : fits num den size spent s.2 = true
        · simp [fit]
        · simp only [fit,Bool.false_eq_true,↓reduceIte,List.take_succ_cons,List.mem_cons,
            reduceCtorEq,false_or]
          refine ih segs (size+s.1) (fun s mem => least s (List.mem_cons_of_mem _ mem))
            (fun s mem => most s (List.mem_cons_of_mem _ mem)) ?_
            (by rw [List.length_cons] at long;omega)
          refine Nat.le_trans enough (Nat.mul_le_mul_left _ ?_)
          have := least s List.mem_cons_self
          rw [Nat.succ_mul]
          omega
  refine general g segs size least most ?_ long
  rw [Nat.mul_add,Nat.mul_add]
  omega

/-- **A constant number of segments contains a cut.** With segments of at least a bytes
    and losses of at most L bytes, any g+1 neighbouring segments contain one, where g a
    times the share is at least L. -/
theorem cut_near (least : ∀ s ∈ segs, a ≤ s.1) (most : ∀ s ∈ segs, s.2 ≤ L)
    (enough : den*L ≤ num*(g*a)) {j : Nat} (inside : j+g < segs.length) :
    true ∈ ((cuts num den 0 0 segs).drop j).take (g+1) := by
  have parts : segs = segs.take j++segs.drop j := (List.take_append_drop ..).symm
  have front : (cuts num den 0 0 (segs.take j)).length = j := by
    rw [cuts_length,List.length_take]
    omega
  have whole : cuts num den 0 0 segs = _ := (congrArg (cuts num den 0 0) parts).trans cuts_append
  rw [whole,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),
    List.nil_append]
  exact cut_soon (within (Nat.zero_le _)) (fun s mem => least s (List.mem_of_mem_drop mem))
    (fun s mem => most s (List.mem_of_mem_drop mem)) enough
    (by rw [List.length_drop];omega)

/-- A list in which every window of g+1 entries has a cut has at least one in every group. -/
theorem count_near {cs : List Bool}
    (near : ∀ j, j+g < cs.length → true ∈ (cs.drop j).take (g+1)) :
    cs.length/(g+1) ≤ cs.count true := by
  induction h : cs.length/(g+1) generalizing cs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have long : (n+1)*(g+1) ≤ cs.length := by
      rw [← h]
      exact Nat.div_mul_le_self ..
    have lead : g+1 ≤ cs.length := by
      refine Nat.le_trans ?_ long
      rw [Nat.succ_mul]
      omega
    have rest := ih (cs := cs.drop (g+1)) (fun j lt => by
      rw [List.length_drop] at lt
      rw [List.drop_drop]
      exact near _ (by omega)) (by
      have := Nat.div_eq_sub_div (show 0 < g+1 by omega) lead
      rw [List.length_drop]
      omega)
    have first := near 0 (by omega)
    rw [List.drop_zero] at first
    have one := List.count_pos_iff.mpr first
    have split := congrArg (List.count true) (List.take_append_drop (g+1) cs)
    rw [List.count_append] at split
    omega

/-- **The number of cuts grows without bound.** -/
theorem cut_count (least : ∀ s ∈ segs, a ≤ s.1) (most : ∀ s ∈ segs, s.2 ≤ L)
    (enough : den*L ≤ num*(g*a)) :
    segs.length/(g+1) ≤ (cuts num den 0 0 segs).count true := by
  have := count_near (g := g) (cs := cuts num den 0 0 segs) fun j lt => by
    rw [cuts_length] at lt
    exact cut_near least most enough lt
  rwa [cuts_length] at this

/-! ## Parts between the cuts -/

variable {A : Type} {opens : A → Bool} {xs : List A}

/-- Cut a list in front of every entry that opens a part. -/
def parts (opens : A → Bool) : List A → List (List A)
  | [] => []
  | x::xs => match parts opens xs with
    | [] => [[x]]
    | u::us => if (xs.head?.map opens).getD false then [x]::u::us else (x::u)::us

theorem parts_flatten (opens : A → Bool) (xs : List A) : (parts opens xs).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parts]
    split
    next none => rw [none] at ih;simp at ih;simp [← ih]
    next u us eq =>
      rw [eq] at ih
      split
      · rw [List.flatten_cons,ih];rfl
      · rw [List.flatten_cons,List.cons_append,← List.flatten_cons,ih]

theorem parts_head (opens : A → Bool) (xs : List A) :
    ∀ u ∈ (parts opens xs).head?, u ≠ [] ∧ u.head? = xs.head? := by
  cases xs with
  | nil => intro u mem;contradiction
  | cons x xs =>
    intro u mem
    rw [parts] at mem
    split at mem
    · cases mem;simp
    · split at mem <;> cases mem <;> simp

/-- Every part but the first one starts with an entry that opens it. -/
theorem parts_open (opens : A → Bool) (xs : List A) :
    ∀ u ∈ (parts opens xs).tail, u ≠ [] ∧ ∀ x ∈ u.head?, opens x = true := by
  induction xs with
  | nil => intro u mem;contradiction
  | cons x xs ih =>
    have head := parts_head opens xs
    rw [parts]
    split
    · intro u mem;contradiction
    next u us eq =>
      rw [eq] at ih head
      have first := head u rfl
      split
      next cut =>
        intro v mem
        rcases List.mem_cons.mp mem with rfl | later
        · refine ⟨first.1,fun x mem => ?_⟩
          rw [first.2] at mem
          rw [Option.mem_def.mp mem] at cut
          simpa using cut
        · exact ih v later
      · exact ih

theorem parts_full (opens : A → Bool) (xs : List A) : ∀ u ∈ parts opens xs, u ≠ [] := by
  intro u mem
  cases eq : parts opens xs with
  | nil => rw [eq] at mem;contradiction
  | cons v us =>
    rw [eq] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact (parts_head opens xs u (by rw [eq];rfl)).1
    · exact (parts_open opens xs u (by rw [eq];exact later)).1

/-- No entry inside a part opens one. -/
theorem parts_quiet (opens : A → Bool) (xs : List A) :
    ∀ u ∈ parts opens xs, ∀ x ∈ u.tail, opens x = false := by
  induction xs with
  | nil => intro u mem;contradiction
  | cons x xs ih =>
    have head := parts_head opens xs
    rw [parts]
    split
    · intro u mem y inside
      cases List.mem_singleton.mp mem
      contradiction
    next u us eq =>
      rw [eq] at ih head
      have first := head u rfl
      split
      · intro v mem y inside
        rcases List.mem_cons.mp mem with rfl | later
        · contradiction
        · exact ih v later y inside
      next no =>
        intro v mem y inside
        rcases List.mem_cons.mp mem with rfl | later
        · obtain ⟨z,rest,rfl⟩ := List.exists_cons_of_ne_nil first.1
          rw [← first.2] at no
          rcases List.mem_cons.mp inside with rfl | deep
          · simpa using no
          · exact ih _ List.mem_cons_self y deep
        · exact ih v (List.mem_cons_of_mem _ later) y inside

/-- **Parts are short.** If any g+1 neighbours contain an entry that opens a part, no part
    has more than g+1 entries. -/
theorem parts_short (near : ∀ j, j+g < xs.length → true ∈ ((xs.map opens).drop j).take (g+1)) :
    ∀ u ∈ parts opens xs, u.length ≤ g+1 := by
  intro u mem
  refine Nat.le_of_not_lt fun long => ?_
  obtain ⟨before,behind,split⟩ := List.append_of_mem mem
  have whole := parts_flatten opens xs
  rw [split,List.flatten_append,List.flatten_cons] at whole
  have quiet := parts_quiet opens xs u mem
  obtain ⟨x,rest,rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by rintro rfl;simp at long)
  rw [List.length_cons] at long
  have inside : before.flatten.length+1+g < xs.length := by
    rw [← whole]
    simp only [List.length_append,List.length_cons]
    omega
  have cut := near _ inside
  rw [← whole] at cut
  rw [List.map_append,List.drop_append,
    List.drop_eq_nil_of_le (by rw [List.length_map];omega),List.length_map,
    show before.flatten.length+1-before.flatten.length = 1 by omega,List.nil_append,
    List.cons_append,List.map_cons,List.drop_succ_cons,List.drop_zero,List.map_append,
    List.take_append_of_le_length (by rw [List.length_map];omega)] at cut
  obtain ⟨y,member,eq⟩ := List.mem_map.mp (List.mem_of_mem_take cut)
  rw [quiet y member] at eq
  contradiction

/-- Put a list in front of the first part, or in front of all parts if there is a cut. -/
def attach (cut : Bool) (s : List A) : List (List A) → List (List A)
  | [] => [s]
  | u::us => if cut then s::u::us else (s++u)::us

theorem parts_attach (x : A) (s : List A) (quiet : ∀ y ∈ s, opens y = false) :
    parts opens (x::s++xs) =
      attach ((xs.head?.map opens).getD false) (x::s) (parts opens xs) := by
  induction s generalizing x with
  | nil =>
    rw [List.singleton_append,parts]
    cases parts opens xs <;> rfl
  | cons y s ih =>
    have calm := quiet y List.mem_cons_self
    rw [List.cons_append,parts,ih y fun z mem => quiet z (List.mem_cons_of_mem _ mem)]
    simp only [List.cons_append,List.head?_cons,Option.map_some,Option.getD_some,calm]
    cases parts opens xs with
    | nil => rfl
    | cons u us => cases (xs.head?.map opens).getD false <;> rfl

/-- The first entry of a segment opens a part. -/
def leads (opens : A → Bool) (s : List A) : Bool := (s.head?.map opens).getD false

/-- If only the first entry of a segment can open a part, the parts of all entries are the
    parts of the segments. -/
theorem parts_segments (segs : List (List A)) (full : ∀ s ∈ segs, s ≠ [])
    (quiet : ∀ s ∈ segs, ∀ x ∈ s.tail, opens x = false) :
    parts opens segs.flatten = (parts (leads opens) segs).map List.flatten := by
  induction segs with
  | nil => rfl
  | cons s segs ih =>
    have before := ih (fun s mem => full s (List.mem_cons_of_mem _ mem))
      fun s mem => quiet s (List.mem_cons_of_mem _ mem)
    obtain ⟨x,s,rfl⟩ := List.exists_cons_of_ne_nil (full s List.mem_cons_self)
    have next : (segs.flatten.head?.map opens).getD false =
        (segs.head?.map (leads opens)).getD false := by
      cases segs with
      | nil => rfl
      | cons t segs =>
        obtain ⟨y,rest,rfl⟩ := List.exists_cons_of_ne_nil
          (full t (List.mem_cons_of_mem _ List.mem_cons_self))
        rfl
    rw [List.flatten_cons,parts_attach x s (quiet _ List.mem_cons_self),before,next,parts]
    cases parts (leads opens) segs with
    | nil => simp [attach]
    | cons u us => cases (segs.head?.map (leads opens)).getD false <;> simp [attach]

/-! ## Units of the budget rule -/

/-- The segments between two cuts. A segment has a size and a loss. -/
def chunks (num den : Nat) (segs : List (Nat × Nat)) : List (List (Bool × Nat × Nat)) :=
  parts Prod.fst ((cuts num den 0 0 segs).zip segs)

/-- Bytes of a unit. -/
def bytes (unit : List (Bool × Nat × Nat)) : Nat := (unit.map fun x => x.2.1).sum

/-- **Units have a bounded size.** With segments of a up to S bytes and losses of at most L
    bytes, no unit has more than (g+1) S bytes, however long the input is. -/
theorem chunks_size {S : Nat} (least : ∀ s ∈ segs, a ≤ s.1) (wide : ∀ s ∈ segs, s.1 ≤ S)
    (most : ∀ s ∈ segs, s.2 ≤ L) (enough : den*L ≤ num*(g*a)) :
    (∀ u ∈ chunks num den segs, a ≤ bytes u ∧ bytes u ≤ (g+1)*S) ∧
      ((chunks num den segs).map bytes).sum = (segs.map Prod.fst).sum := by
  have flags : ((cuts num den 0 0 segs).zip segs).map Prod.fst = cuts num den 0 0 segs :=
    List.map_fst_zip (by rw [cuts_length];exact Nat.le_refl _)
  have items : ((cuts num den 0 0 segs).zip segs).map Prod.snd = segs :=
    List.map_snd_zip (by rw [cuts_length];exact Nat.le_refl _)
  have long : ((cuts num den 0 0 segs).zip segs).length = segs.length := by
    rw [List.length_zip,cuts_length,Nat.min_self]
  have whole := parts_flatten Prod.fst ((cuts num den 0 0 segs).zip segs)
  constructor
  · intro u mem
    have short := parts_short (g := g) (opens := Prod.fst)
      (xs := (cuts num den 0 0 segs).zip segs)
      (fun j lt => by rw [flags];exact cut_near least most enough (by omega)) u mem
    have inside : ∀ x ∈ u, x.2 ∈ segs := fun x inner => by
      have : x ∈ (parts Prod.fst ((cuts num den 0 0 segs).zip segs)).flatten :=
        List.mem_flatten.mpr ⟨u,mem,inner⟩
      rw [whole] at this
      exact (List.of_mem_zip this).2
    obtain ⟨x,rest,rfl⟩ := List.exists_cons_of_ne_nil (parts_full _ _ u mem)
    constructor
    · rw [bytes,List.map_cons,List.sum_cons]
      exact Nat.le_trans (least _ (inside x List.mem_cons_self)) (Nat.le_add_right ..)
    · refine Nat.le_trans ?_ (Nat.mul_le_mul_right S short)
      generalize x::rest = u at inside
      clear short mem
      induction u with
      | nil => exact Nat.zero_le _
      | cons x u ih =>
        have one := wide _ (inside x List.mem_cons_self)
        have more := ih fun y mem => inside y (List.mem_cons_of_mem _ mem)
        rw [bytes] at more
        rw [bytes,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        omega
  · have sum (us : List (List (Bool × Nat × Nat))) : (us.map bytes).sum = bytes us.flatten := by
      induction us with
      | nil => rfl
      | cons u us ih =>
        rw [List.map_cons,List.sum_cons,ih,List.flatten_cons,bytes,bytes,bytes,List.map_append,
          List.sum_append]
    rw [sum,chunks,whole,bytes]
    conv => rhs;rw [← items,List.map_map]
    rfl

end RCompress.UnitCuts
