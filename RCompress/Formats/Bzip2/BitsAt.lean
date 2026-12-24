import RCompress.Formats.Bzip2.BlockReader
import RCompress.Formats.Bzip2.Marks
import RCompress.Formats.Bzip2.Join

/-!
Bits at a place of a file.

The reader asks for numbers at absolute positions, the writer gives a bit string. The
module connects the two: a file holds a bit string at a position, a string divides at
any place, and the reader gets the number that the writer has spelled.
-/
namespace RCompress.Bzip2
open Wire

/-- The file holds these bits from a position on. -/
def At (input : ByteArray) (pos : Nat) (bs : Bits) : Prop :=
  ∀ i (lt : i < bs.length), pos+i < 8*input.size ∧ bit input (pos+i) = bs[i]

/-- The n lowest bits of a number, the most significant one first. -/
def digits (n v : Nat) : Bits := (List.range n).map fun i => v.testBit (n-1-i)

/-- The number that some bits spell. -/
def number (bs : Bits) : Nat := bs.foldl (fun v b => 2*v+b.toNat) 0

variable {input : ByteArray} {pos n v : Nat} {as bs : Bits}

@[simp] theorem digits_length (n v : Nat) : (digits n v).length = n := by simp [digits]

theorem at_append : At input pos (as++bs) ↔ At input pos as ∧ At input (pos+as.length) bs := by
  constructor
  · intro all
    refine ⟨fun i lt => ?_,fun i lt => ?_⟩
    · have := all i (by rw [List.length_append];omega)
      rwa [List.getElem_append_left lt] at this
    · have := all (as.length+i) (by rw [List.length_append];omega)
      rw [List.getElem_append_right (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      rwa [Nat.add_assoc]
  · rintro ⟨front,back⟩ i lt
    rw [List.length_append] at lt
    by_cases early : i < as.length
    · rw [List.getElem_append_left early]
      exact front i early
    · rw [List.getElem_append_right (by omega)]
      have := back (i-as.length) (by omega)
      rwa [show pos+as.length+(i-as.length) = pos+i by omega] at this

theorem at_nil : At input pos [] := fun i lt => absurd lt (Nat.not_lt_zero i)

theorem at_cons {b : Bool} : At input pos (b::bs) ↔ At input pos [b] ∧ At input (pos+1) bs :=
  at_append (as := [b])

theorem at_end (all : At input pos bs) (some : bs ≠ []) : pos+bs.length ≤ 8*input.size := by
  have pos_ := List.length_pos_iff.mpr some
  have := (all (bs.length-1) (by omega)).1
  omega

theorem number_snoc (bs : Bits) (b : Bool) : number (bs++[b]) = 2*number bs+b.toNat := by
  simp [number]

theorem number_bound (bs : Bits) : number bs < 2^bs.length := by
  have go (bs : Bits) (v : Nat) :
      bs.foldl (fun v b => 2*v+b.toNat) v < (v+1)*2^bs.length := by
    induction bs generalizing v with
    | nil => simp
    | cons b bs ih =>
      have := ih (2*v+b.toNat)
      have bit_ := Bool.toNat_lt b
      have : (2*v+b.toNat+1)*2^bs.length ≤ (2*(v+1))*2^bs.length :=
        Nat.mul_le_mul_right _ (by omega)
      rw [List.foldl_cons,List.length_cons,Nat.pow_succ]
      have : (v+1)*(2^bs.length*2) = (2*(v+1))*2^bs.length := by grind
      omega
  simpa [number] using go bs 0

/-- The reader gets the number of the bits. -/
theorem field_at (all : At input pos bs) (some_ : bs ≠ []) :
    field input pos bs.length = some (number bs) := by
  rw [field,ite_eq_left (at_end all some_)]
  congr 1
  have go (n : Nat) (le : n ≤ bs.length) :
      (List.range n).foldl (fun v i => 2*v+(bit input (pos+i)).toNat) 0 = number (bs.take n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,ih (by omega),List.foldl_cons,List.foldl_nil,
        List.take_succ_eq_append_getElem (by omega),number_snoc,(all n (by omega)).2]
  rw [go _ (Nat.le_refl _),List.take_length]

theorem need_at (all : At input pos bs) (some_ : bs ≠ []) :
    need input pos bs.length = .ok (number bs) := by
  rw [need,field_at all some_]

theorem digits_succ (n v : Nat) : digits (n+1) v = digits n (v/2)++[v.testBit 0] := by
  have front : (List.range n).map (fun i => v.testBit (n+1-1-i)) = digits n (v/2) :=
    List.map_congr_left fun i mem => by
      have := List.mem_range.mp mem
      rw [show n+1-1-i = (n-1-i)+1 by omega,Nat.testBit_succ]
  rw [digits,List.range_succ,List.map_append,front]
  simp

theorem number_digits (lt : v < 2^n) : number (digits n v) = v := by
  induction n generalizing v with
  | zero =>
    rw [Nat.pow_zero] at lt
    rw [Nat.lt_one_iff.mp lt]
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at lt
    rw [digits_succ,number_snoc,ih (by omega),Nat.testBit_zero]
    by_cases odd : v%2 = 1 <;> simp [odd] <;> omega

/-- A number is read as it was written. -/
theorem need_digits (all : At input pos (digits n v)) (some_ : 0 < n) (lt : v < 2^n) :
    need input pos n = .ok v := by
  have ne : digits n v ≠ [] := by
    intro nil
    have := congrArg List.length nil
    rw [digits_length,List.length_nil] at this
    omega
  have got := need_at all ne
  rwa [digits_length,number_digits lt] at got

theorem field_digits (all : At input pos (digits n v)) (some_ : 0 < n) (lt : v < 2^n) :
    field input pos n = some v := by
  have got := need_digits all some_ lt
  unfold need at got
  split at got
  · contradiction
  next w eq =>
    cases got
    exact eq

/-- Bit i of a number that is read from left to right. -/
theorem number_bit (bs : Bits) {i : Nat} (lt : i < bs.length) :
    (number bs).testBit (bs.length-1-i) = bs[i] := by
  have same : number bs =
      (List.range bs.length).foldl (fun v i => 2*v+(bs[i]?.getD false).toNat) 0 := by
    have go (n : Nat) (le : n ≤ bs.length) :
        (List.range n).foldl (fun v i => 2*v+(bs[i]?.getD false).toNat) 0 =
          number (bs.take n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ,List.foldl_append,ih (by omega),List.foldl_cons,List.foldl_nil,
          List.take_succ_eq_append_getElem (by omega),number_snoc,
          List.getElem?_eq_getElem (by omega),Option.getD_some]
    rw [go _ (Nat.le_refl _),List.take_length]
  rw [same,fold_bit (fun i => bs[i]?.getD false) lt,List.getElem?_eq_getElem lt,Option.getD_some]

theorem need_bit {b : Bool} (all : At input pos [b]) : need input pos 1 = .ok b.toNat := by
  have := need_at all (by simp)
  simpa [number] using this

theorem digits_high (n v : Nat) : digits n v = high n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [digits_succ,ih,high,high,low,List.reverse_cons,Nat.testBit_zero]

theorem bit_list (xs : List UInt8) (i : Nat) :
    bit ⟨xs.toArray⟩ i = (xs[i/8]?.getD 0).toNat.testBit (7-i%8) := by
  have byte : (ByteArray.mk xs.toArray).get! (i/8) = xs[i/8]?.getD 0 := by
    change xs.toArray[i/8]! = _
    rw [List.getElem!_toArray,List.getElem!_eq_getElem?_getD]
    rfl
  rw [bit,byte]

theorem unpackHigh_get (xs : List UInt8) {i : Nat} (lt : i < 8*xs.length) :
    (unpackHigh xs)[i]? = some (bit ⟨xs.toArray⟩ i) := by
  rw [bit_list]
  induction xs generalizing i with
  | nil => simp at lt
  | cons x xs ih =>
    have split : unpackHigh (x::xs) = digits 8 x.toNat++unpackHigh xs := by
      rw [digits_high]
      rfl
    rw [split]
    rw [List.length_cons] at lt
    by_cases early : i < 8
    · rw [List.getElem?_append_left (by simpa using early),Nat.div_eq_of_lt early,
        Nat.mod_eq_of_lt early]
      simp [digits,early]
    · rw [List.getElem?_append_right (by simpa using early),digits_length,ih (by omega)]
      rw [show i/8 = (i-8)/8+1 by omega,show i%8 = (i-8)%8 by omega,List.getElem?_cons_succ]

/-- The bytes of a writer hold its bits. -/
theorem at_packHigh (bs : Bits) : At ⟨(packHigh bs).toArray⟩ 0 bs := by
  intro i lt
  have size : (ByteArray.mk (packHigh bs).toArray).size = (bs.length+7)/8 := by
    change (packHigh bs).toArray.size = _
    rw [List.size_toArray,packHigh,List.length_map,pack_length]
  have length : (packHigh bs).length = (bs.length+7)/8 := by
    rw [packHigh,List.length_map,pack_length]
  rw [Nat.zero_add]
  refine ⟨by omega,?_⟩
  have got := unpackHigh_get (packHigh bs) (i := i) (by omega)
  rw [unpackHigh_pack,align,List.getElem?_append_left lt,List.getElem?_eq_getElem lt] at got
  exact (Option.some.inj got).symm

end RCompress.Bzip2
