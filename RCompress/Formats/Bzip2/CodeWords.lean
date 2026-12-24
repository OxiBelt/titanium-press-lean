import RCompress.Formats.Bzip2.BitsAt

/-!
Code words of a table of code lengths.

Symbols with the same length are numbered in ascending order, and the first word of a
length follows from the numbers of shorter ones. The reader finds a symbol from these
counts alone. The module proves that it finds every symbol from its word, for every
table whose words fit.
-/
namespace RCompress.Bzip2
open Wire

/-- The symbols with code length l. -/
def sameLength (lengths : List Nat) (l : Nat) : List Nat :=
  (List.range lengths.length).filter fun s => lengths[s]? = some l

/-- The first code word of length l. -/
def firstWord (counts : List Nat) : Nat → Nat
  | 0 => 0
  | l+1 => 2*(firstWord counts l+counts[l]?.getD 0)

/-- The number of symbols with shorter words. -/
def shorter (counts : List Nat) (l : Nat) : Nat := (counts.take l).sum

/-- The number of symbols in front of s that have a word of the same length. -/
def rank (lengths : List Nat) (l s : Nat) : Nat :=
  ((List.range s).filter fun t => lengths[t]? = some l).length

/-- The word of a symbol as a number. -/
def wordOf (lengths : List Nat) (s : Nat) : Nat :=
  firstWord (Code.make lengths).counts (lengths[s]?.getD 0)+rank lengths (lengths[s]?.getD 0) s

/-- The word of a symbol. -/
def codeWord (lengths : List Nat) (s : Nat) : Bits :=
  digits (lengths[s]?.getD 0) (wordOf lengths s)

variable {lengths counts : List Nat} {s l m n r pos : Nat} {input : ByteArray}

theorem count_same (lengths : List Nat) (l : Nat) :
    lengths.count l = (sameLength lengths l).length := by
  have all : lengths = (List.range lengths.length).map fun i => lengths[i]?.getD 0 := by
    refine List.ext_getElem (by simp) fun i hi hr => ?_
    simp [hi]
  conv => lhs; rw [all]
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,sameLength]
  congr 1
  refine List.filter_congr fun i mem => ?_
  have lt := List.mem_range.mp mem
  simp only [Function.comp_apply,List.getElem?_eq_getElem lt,Option.getD_some,
    Option.some.injEq]
  exact Bool.beq_eq_decide_eq ..

theorem same_rank (hit : lengths[s]? = some l) :
    (sameLength lengths l)[rank lengths l s]? = some s := by
  have lt : s < lengths.length := (List.getElem?_eq_some_iff.mp hit).1
  obtain ⟨m,size⟩ : ∃ m, lengths.length = s+(m+1) := ⟨lengths.length-s-1,by omega⟩
  rw [sameLength,size,List.range_add,List.range_succ_eq_map,List.filter_append,rank]
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  simp [hit]

theorem rank_lt (hit : lengths[s]? = some l) : rank lengths l s < (sameLength lengths l).length :=
  (List.getElem?_eq_some_iff.mp (same_rank hit)).1

/-- An element of a list of lists by the sizes in front of it. -/
theorem flat_get (g : Nat → List Nat) (lt : l < n) (inside : r < (g l).length) :
    ((List.range n).flatMap g)[((List.range l).map fun k => (g k).length).sum+r]? =
      (g l)[r]? := by
  have size (n : Nat) : ((List.range n).flatMap g).length =
      ((List.range n).map fun k => (g k).length).sum := by
    rw [List.length_flatMap]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    by_cases last : l = n
    · subst last
      rw [List.getElem?_append_right (by rw [size];omega),size,Nat.add_sub_cancel_left]
      simp
    · have before : l < n := by omega
      have grow : ((List.range (l+1)).map fun k => (g k).length).sum ≤
          ((List.range n).map fun k => (g k).length).sum := by
        obtain ⟨m,rfl⟩ : ∃ m, n = l+1+m := ⟨n-(l+1),by omega⟩
        rw [List.range_add (n := l+1),List.map_append,List.sum_append]
        exact Nat.le_add_right ..
      rw [List.range_succ,List.map_append,List.sum_append] at grow
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at grow
      rw [List.getElem?_append_left (by rw [size];omega)]
      exact ih before

theorem make_count (le : l ≤ longest) (pos : 1 ≤ l) :
    (Code.make lengths).counts[l]?.getD 0 = (sameLength lengths l).length := by
  have lt : l < longest+1 := by omega
  simp only [Code.make,List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.getD_some]
  rw [ite_eq_right (by omega),count_same]

/-- The table of symbols has every symbol at the place that the reader computes. -/
theorem make_symbol (hit : lengths[s]? = some l) (le : l ≤ longest) (pos : 1 ≤ l) :
    (Code.make lengths).symbols[shorter (Code.make lengths).counts l+rank lengths l s]? =
      some s := by
  let g (l : Nat) : List Nat := if l = 0 then [] else sameLength lengths l
  have own : g l = sameLength lengths l := ite_eq_right (by omega)
  have sizes : shorter (Code.make lengths).counts l =
      ((List.range l).map fun k => (g k).length).sum := by
    rw [shorter,Code.make,← List.map_take,List.take_range,Nat.min_eq_left (by omega)]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [g]
    split
    · rfl
    · exact count_same ..
  rw [sizes]
  have found := flat_get g (show l < longest+1 by omega) (r := rank lengths l s)
    (by rw [own];exact rank_lt hit)
  rw [own,same_rank hit] at found
  exact found

/-- Shorter words end in front of the longer ones. -/
theorem first_grows (counts : List Nat) (lt : l < m) :
    2^(m-l)*(firstWord counts l+counts[l]?.getD 0) ≤ firstWord counts m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases last : l = m
    · subst last
      rw [show l+1-l = 1 by omega,firstWord]
      omega
    · have := ih (by omega)
      rw [show m+1-l = (m-l)+1 by omega,Nat.pow_succ,firstWord]
      have : 2^(m-l)*2*(firstWord counts l+counts[l]?.getD 0) =
        2*(2^(m-l)*(firstWord counts l+counts[l]?.getD 0)) := by grind
      omega

/-- **The reader finds a symbol from its word.** -/
theorem read_word (hit : lengths[s]? = some l) (pos_ : 1 ≤ l) (le : l ≤ longest)
    (fits : wordOf lengths s < 2^l) (all : At input pos (codeWord lengths s)) :
    (Code.make lengths).read input pos (Code.make lengths).counts 0 0 0 = .ok (s,pos+l) := by
  have width : lengths[s]?.getD 0 = l := by rw [hit,Option.getD_some]
  have value : wordOf lengths s = firstWord (Code.make lengths).counts l+rank lengths l s := by
    rw [wordOf,width]
  rw [codeWord,width] at all
  have go (k i : Nat) (sum : i+k = l) :
      (Code.make lengths).read input (pos+i) ((Code.make lengths).counts.drop i)
        (wordOf lengths s/2^k) (firstWord (Code.make lengths).counts i)
        (shorter (Code.make lengths).counts i) = .ok (s,pos+l) := by
    induction k generalizing i with
    | zero =>
      have same : i = l := by omega
      subst same
      have there : i < (Code.make lengths).counts.length := by
        simp only [Code.make,List.length_map,List.length_range]
        omega
      have count := make_count (lengths := lengths) le pos_
      rw [List.getElem?_eq_getElem there,Option.getD_some] at count
      rw [List.drop_eq_getElem_cons there,Code.read,Nat.pow_zero,Nat.div_one]
      have inside := rank_lt hit
      rw [ite_eq_left (by omega),value,Nat.add_sub_cancel_left,make_symbol hit le pos_]
      rfl
    | succ k ih =>
      have there : i < (Code.make lengths).counts.length := by
        simp only [Code.make,List.length_map,List.length_range]
        omega
      have next := ih (i+1) (by omega)
      have grow := first_grows (Code.make lengths).counts (show i < l by omega)
      rw [show l-i = k+1 by omega,List.getElem?_eq_getElem there,Option.getD_some] at grow
      have beyond : firstWord (Code.make lengths).counts i+(Code.make lengths).counts[i] ≤
          wordOf lengths s/2^(k+1) := by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.mul_comm]
        omega
      have at_ := all i (by rw [digits_length];omega)
      have one : At input (pos+i) [(wordOf lengths s).testBit (l-1-i)] := by
        intro j lt
        have : j = 0 := by simpa using lt
        subst this
        simpa [digits] using at_
      have half : wordOf lengths s/2^k =
          2*(wordOf lengths s/2^(k+1))+((wordOf lengths s).testBit (l-1-i)).toNat := by
        have bit_ := Nat.testBit_eq_decide_div_mod_eq (x := wordOf lengths s) (i := k)
        rw [show l-1-i = k by omega,bit_,Nat.pow_succ,← Nat.div_div_eq_div_mul]
        by_cases odd : wordOf lengths s/2^k%2 = 1 <;> simp [odd] <;> omega
      have first : firstWord (Code.make lengths).counts (i+1) =
          2*(firstWord (Code.make lengths).counts i+(Code.make lengths).counts[i]) := by
        rw [firstWord,List.getElem?_eq_getElem there,Option.getD_some]
      have index : shorter (Code.make lengths).counts (i+1) =
          shorter (Code.make lengths).counts i+(Code.make lengths).counts[i] := by
        rw [shorter,shorter,List.take_succ_eq_append_getElem there,List.sum_append]
        simp
      rw [half,first,index,← Nat.add_assoc] at next
      rw [List.drop_eq_getElem_cons there,Code.read,ite_eq_right (by omega)]
      simp only [need_bit one]
      exact next
  have := go l 0 (by omega)
  rw [Nat.div_eq_of_lt fits] at this
  simpa [firstWord,shorter] using this

theorem word_room {w f c u whole room part : Nat} (unit : 0 < u) (inside : w+1 ≤ f+c)
    (part_ : f*u+c*u ≤ part) (all : part ≤ whole) (fits : whole ≤ room*u) : w < room := by
  refine Nat.lt_of_mul_lt_mul_right (a := u) ?_
  have := Nat.mul_le_mul_right u inside
  rw [Nat.add_mul,Nat.add_mul] at this
  omega

/-- The part of the longest words that n words of a length take. -/
def share (x : Nat × Nat) : Nat := x.1*2^(longest-x.2)

theorem first_area (counts : List Nat) (le : l ≤ longest) (lt : l ≤ counts.length) :
    firstWord counts l*2^(longest-l) = ((counts.zipIdx.take l).map share).sum := by
  induction l with
  | zero => rw [firstWord,Nat.zero_mul,List.take_zero];rfl
  | succ l ih =>
    have there : l < counts.length := by omega
    have before := ih (by omega) (by omega)
    have twice : 2^(longest-l) = 2*2^(longest-(l+1)) := by
      rw [show longest-l = longest-(l+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
    rw [List.take_succ_eq_append_getElem (by simpa using there),List.map_append,
      List.sum_append,← before,firstWord,List.getElem?_eq_getElem there,Option.getD_some]
    simp only [share,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.getElem_zipIdx,Nat.zero_add]
    rw [twice]
    generalize 2^(longest-(l+1)) = u
    grind

theorem make_size (lengths : List Nat) : (Code.make lengths).counts.length = longest+1 := by
  rw [Code.make,List.length_map,List.length_range]

theorem make_total (fits : (Code.make lengths).overfull = false) :
    ((Code.make lengths).counts.zipIdx.map share).sum ≤ 2^longest := by
  unfold Code.overfull at fits
  exact Nat.le_of_not_lt (of_decide_eq_false fits)

/-- The words of a table that is not overfull have their length. -/
theorem word_fits (fits : (Code.make lengths).overfull = false) (hit : lengths[s]? = some l)
    (pos_ : 1 ≤ l) (le : l ≤ longest) : wordOf lengths s < 2^l := by
  have count := make_count (lengths := lengths) le pos_
  have inside := rank_lt hit
  have value : wordOf lengths s = firstWord (Code.make lengths).counts l+rank lengths l s := by
    rw [wordOf,hit,Option.getD_some]
  have size := make_size lengths
  have total := make_total fits
  generalize (Code.make lengths).counts = counts at *
  have there : l < counts.length := by omega
  have own := first_area counts le (by omega)
  have whole : ((counts.zipIdx.take (l+1)).map share).sum ≤ (counts.zipIdx.map share).sum := by
    conv => rhs; rw [← List.take_append_drop (l+1) counts.zipIdx]
    rw [List.map_append,List.sum_append]
    exact Nat.le_add_right ..
  rw [List.getElem?_eq_getElem there,Option.getD_some] at count
  rw [List.take_succ_eq_append_getElem (by simpa using there),List.map_append,List.sum_append,
    ← own] at whole
  simp only [share,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.getElem_zipIdx,Nat.zero_add] at whole
  have split : 2^longest = 2^l*2^(longest-l) := by
    rw [← Nat.pow_add,Nat.add_sub_cancel' le]
  rw [split] at total
  exact word_room (Nat.two_pow_pos _) (by rw [value,count];exact Nat.add_lt_add_left inside _)
    whole (Nat.le_refl _) total

end RCompress.Bzip2
