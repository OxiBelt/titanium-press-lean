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
loss of one cut, so both may depend on earlier decisions. Whether the loss of a cut is
known exactly is a question about the encoder and outside this module.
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

end RCompress.UnitCuts
