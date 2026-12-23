import RCompress.Formats.Bzip2.Stream

/-!
How many wrong starts a file can hold.

A worker starts behind every place where the 48 bits of the mark occur. Nothing stops a
file from holding them inside a block. But the mark overlaps itself in at most three
bits, so two of these places are at least 45 bits apart. The number of starts is linear
in the length of the file, whoever has made it.
-/
namespace RCompress.Bzip2

variable {input : ByteArray} {pos d n v i : Nat}

/-- The digits of a number that is read bit by bit. -/
theorem fold_bit (f : Nat → Bool) (lt : i < n) :
    ((List.range n).foldl (fun v i => 2*v+(f i).toNat) 0).testBit (n-1-i) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    generalize (List.range n).foldl (fun v i => 2*v+(f i).toNat) 0 = v at ih ⊢
    by_cases last : i = n
    · subst last
      rw [show i+1-1-i = 0 by omega,Nat.testBit_zero]
      cases f i <;> simp <;> omega
    · rw [show n+1-1-i = (n-1-i)+1 by omega,Nat.testBit_succ]
      have half : (2*v+(f n).toNat)/2 = v := by
        have := Bool.toNat_lt (f n)
        omega
      rw [half]
      exact ih (by omega)

theorem field_bit (got : field input pos n = some v) (lt : i < n) :
    bit input (pos+i) = v.testBit (n-1-i) := by
  unfold field at got
  split at got
  · rw [← Option.some.inj got]
    exact (fold_bit (fun i => bit input (pos+i)) lt).symm
  · contradiction

/-- A shorter shift moves some bit of the mark onto a different one. -/
theorem mark_shift : ∀ d < 45, 1 ≤ d →
    ∃ i < 48-d, blockMark.testBit (47-(d+i)) ≠ blockMark.testBit (47-i) := by
  decide

/-- **Two marks are at least 45 bits apart.** -/
theorem marks_apart (one : field input pos 48 = some blockMark)
    (two : field input (pos+d) 48 = some blockMark) (pos_ : 1 ≤ d) : 45 ≤ d := by
  refine Nat.le_of_not_lt fun near => ?_
  obtain ⟨i,lt,other⟩ := mark_shift d near pos_
  have a := field_bit one (show d+i < 48 by omega)
  have b := field_bit two (show i < 48 by omega)
  rw [Nat.add_assoc] at b
  exact other (a.symm.trans b)

/-- All positions with a mark. -/
def marks (input : ByteArray) : List Nat :=
  (List.range (8*input.size)).filter fun pos => field input pos 48 = some blockMark

theorem marks_inside (mem : pos ∈ marks input) :
    field input pos 48 = some blockMark ∧ pos+48 ≤ 8*input.size := by
  have got : field input pos 48 = some blockMark := of_decide_eq_true (List.mem_filter.mp mem).2
  refine ⟨got,Nat.le_of_not_lt fun late => ?_⟩
  rw [field,ite_eq_right (by omega)] at got
  contradiction

theorem spread {xs : List Nat} {gap top first : Nat}
    (apart : (first::xs).Pairwise fun a b => a+gap ≤ b) (inside : ∀ x ∈ first::xs, x ≤ top) :
    first+gap*xs.length ≤ top := by
  induction xs generalizing first with
  | nil => simpa using inside first List.mem_cons_self
  | cons x xs ih =>
    have := ih apart.tail fun y mem => inside y (List.mem_cons_of_mem _ mem)
    have := List.rel_of_pairwise_cons apart List.mem_cons_self
    rw [List.length_cons,Nat.mul_succ]
    omega

/-- **A file of n bytes gives workers at most 8 n / 45 places to start.** -/
theorem marks_few (input : ByteArray) : 45*(marks input).length ≤ 8*input.size := by
  have apart : (marks input).Pairwise fun a b => a+45 ≤ b := by
    refine (List.pairwise_lt_range.filter _).imp_of_mem fun {a b} ma mb lt => ?_
    have two : field input (a+(b-a)) 48 = some blockMark := by
      rw [Nat.add_sub_cancel' (Nat.le_of_lt lt)]
      exact (marks_inside mb).1
    have := marks_apart (marks_inside ma).1 two (by omega)
    omega
  have inside : ∀ x ∈ marks input, x ≤ 8*input.size-48 := fun x mem => by
    have := (marks_inside mem).2
    omega
  cases eq : marks input with
  | nil => simp
  | cons x xs =>
    have first := (marks_inside (show x ∈ marks input by rw [eq];exact List.mem_cons_self)).2
    rw [eq] at apart inside
    have := spread apart inside
    rw [List.length_cons]
    omega

end RCompress.Bzip2
