import RCompress.Formats.Bzip2.FileWrite

/-!
A plain encoder.

The theorem about files holds for every legal choice. The module shows that there
always is one. It sorts the rotations, gives all symbols nearly the same length and uses
the same table everywhere. No block between the first and the last one is empty, so the
encoder is defined for every input and every division into parts of five bytes or more.
-/
namespace RCompress.Bzip2
open Wire

variable {x xs : List UInt8} {ts : List Token} {M o lo k n : Nat}

/-! ## No block is empty -/

/-- A token is at most five bytes long, so the next part of five bytes has a start. -/
theorem first_inside (chain : Chained o ts) (near : o < lo+5) (some_ : ∃ t ∈ ts, lo ≤ t.offset) :
    ∃ t rest, ts.dropWhile (fun t => decide (t.offset < lo)) = t::rest ∧ lo ≤ t.offset ∧
      t.offset < lo+5 := by
  induction ts generalizing o with
  | nil =>
    obtain ⟨t,mem,_⟩ := some_
    contradiction
  | cons t ts ih =>
    have at_ := chain.1
    by_cases early : t.offset < lo
    · have wide : width t.count ≤ 5 := by unfold width;split <;> omega
      rw [List.dropWhile_cons_of_pos (by simpa using early)]
      refine ih chain.2 (by unfold Token.stop;omega) ?_
      obtain ⟨u,mem,late⟩ := some_
      rcases List.mem_cons.mp mem with rfl | later
      · omega
      · exact ⟨u,later,late⟩
    · rw [List.dropWhile_cons_of_neg (by simpa using early)]
      exact ⟨t,ts,rfl,by omega,by omega⟩

theorem block_some (big : 5 ≤ M) (some_ : xs ≠ []) (lt : k < front (part xs).enter/M+1) :
    text (block (k*M) ((k+1)*M) (tokens xs)) ≠ [] := by
  have reach : k*M ≤ front (state xs) := by
    rw [part_state] at lt
    exact Nat.le_trans (Nat.mul_le_mul_right M (Nat.le_of_lt_succ lt)) (Nat.div_mul_le_self ..)
  have split := resume_append none xs []
  rw [List.append_nil] at split
  have last : ∃ t ∈ tokens xs, k*M ≤ t.offset := by
    rw [show tokens xs = resume none xs from rfl,split]
    cases eq : xs.foldl step none with
    | none =>
      obtain ⟨b,more,rfl⟩ := List.exists_cons_of_ne_nil some_
      have live (xs : List UInt8) (s : Token) : xs.foldl step (some s) ≠ none := by
        induction xs generalizing s with
        | nil => simp
        | cons b rest ih => exact ih _
      exact absurd eq (live more _)
    | some s =>
      refine ⟨s,by simp [resume,scan],?_⟩
      rw [state,eq] at reach
      exact reach
  obtain ⟨t,rest,eq,low,high⟩ := first_inside (tokens_chained xs) (by omega) last
  rw [block,eq,List.takeWhile_cons_of_pos (by rw [Nat.succ_mul];simp;omega)]
  have mem : t ∈ tokens xs := by
    refine (List.dropWhile_sublist (fun t => decide (t.offset < k*M))).subset ?_
    rw [eq]
    exact List.mem_cons_self
  intro nil
  have size := congrArg List.length nil
  rw [text_cons] at size
  have := width_pos (tokens_counted xs t mem).1
  rw [List.length_nil] at size
  omega

/-! ## A legal choice -/

/-- Lengths for n symbols that differ by one at most. No word is left over, because some
    decoders refuse a table with free words. -/
def flat (n : Nat) : List Nat :=
  let l := (n-1).log2
  List.replicate (2^(l+1)-n) l++List.replicate (2*n-2^(l+1)) (l+1)

theorem flat_bounds (low : 3 ≤ n) (small : n ≤ 512) :
    1 ≤ (n-1).log2 ∧ (n-1).log2 ≤ 8 ∧ 2^(n-1).log2 < n ∧ n ≤ 2^((n-1).log2+1) := by
  have some_ : n-1 ≠ 0 := by omega
  have one : 1 ≤ (n-1).log2 := (Nat.le_log2 some_).mpr (by omega)
  have eight : (n-1).log2 < 9 := (Nat.log2_lt some_).mpr (by omega)
  have down := Nat.log2_self_le some_
  have up := @Nat.lt_log2_self (n-1)
  omega

theorem flat_length (low : 3 ≤ n) (small : n ≤ 512) : (flat n).length = n := by
  have := flat_bounds low small
  rw [Nat.pow_succ] at this
  rw [flat,List.length_append,List.length_replicate,List.length_replicate,Nat.pow_succ]
  omega

/-! The words that two neighbouring lengths take. -/

theorem sum_indexed (f w : Nat → Nat) (m : Nat) :
    (((List.range m).map f).zipIdx.map fun (k,l) => k*w l).sum =
      ((List.range m).map fun l => f l*w l).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp

theorem sum_pick (f : Nat → Nat) (m i : Nat) (lt : i < m) (rest : ∀ j, j ≠ i → f j = 0) :
    ((List.range m).map f).sum = f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    by_cases last : i = m
    · have none_ : ((List.range m).map f).sum = 0 := by
        rw [List.sum_eq_zero_iff_forall_eq_nat]
        intro v mem
        obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mem
        exact rest j (by have := List.mem_range.mp mj;omega)
      rw [none_,last,Nat.zero_add]
    · rw [ih (by omega),rest m (Ne.symm last),Nat.add_zero]

theorem sum_add (f g : Nat → Nat) (m : Nat) : ((List.range m).map fun k => f k+g k).sum =
    ((List.range m).map f).sum+((List.range m).map g).sum := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,
      List.sum_singleton]
    omega

theorem two_sum {a b l : Nat} (one : 1 ≤ l) (fits : l < longest) :
    ((Code.make (List.replicate a l++List.replicate b (l+1))).counts.zipIdx.map
      fun (k,l) => k*2^(longest-l)).sum = a*2^(longest-l)+b*2^(longest-(l+1)) := by
  have counts : (Code.make (List.replicate a l++List.replicate b (l+1))).counts =
      (List.range (longest+1)).map fun k => if k = 0 then 0 else
        (if l = k then a else 0)+(if l+1 = k then b else 0) := by
    simp only [Code.make,List.count_append,List.count_replicate,beq_iff_eq]
  have split (k : Nat) : (if k = 0 then 0 else (if l = k then a else 0)+(if l+1 = k then b else 0))*
      2^(longest-k) = (if l = k then a*2^(longest-k) else 0)+
        (if l+1 = k then b*2^(longest-k) else 0) := by
    split
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.zero_mul]
    · rw [Nat.add_mul]
      congr 1 <;> split <;> simp
  rw [counts,sum_indexed (w := fun l => 2^(longest-l))]
  simp only [split]
  rw [sum_add,sum_pick _ _ l (by omega) (fun j ne => ite_eq_right (Ne.symm ne)),
    sum_pick _ _ (l+1) (by omega) (fun j ne => ite_eq_right (Ne.symm ne)),ite_eq_left rfl,
    ite_eq_left rfl]

/-- Exactly all words are in use. -/
theorem flat_full (low : 3 ≤ n) (small : n ≤ 512) :
    ((Code.make (flat n)).counts.zipIdx.map fun (k,l) => k*2^(longest-l)).sum = 2^longest := by
  obtain ⟨one,eight,down,up⟩ := flat_bounds low small
  have twenty : longest = 20 := rfl
  rw [flat]
  generalize (n-1).log2 = l at *
  rw [two_sum one (by omega)]
  have half : 2^(longest-l) = 2*2^(longest-(l+1)) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have all : 2^longest = 2^(l+1)*2^(longest-(l+1)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [half,all,← Nat.mul_assoc,← Nat.add_mul]
  congr 1
  rw [Nat.pow_succ] at *
  omega

theorem flat_table (low : 3 ≤ n) (small : n ≤ 512) : Table (flat n) := by
  refine ⟨fun l mem => ?_,?_⟩
  · have := flat_bounds low small
    have : longest = 20 := rfl
    rcases List.mem_append.mp mem with a | a <;> have := (List.mem_replicate.mp a).2 <;> omega
  · unfold Code.overfull
    rw [flat_full low small]
    exact decide_eq_false (Nat.lt_irrefl _)

theorem usedList_small (used : Nat → Bool) : (usedList used).length ≤ 256 := by
  have most (l : List Nat) (g : Nat → Nat) (le : ∀ a ∈ l, g a ≤ 16) :
      (l.map g).sum ≤ 16*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have := le a List.mem_cons_self
      have := ih fun b mem => le b (List.mem_cons_of_mem a mem)
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  rw [usedList,List.length_flatMap]
  refine Nat.le_trans (most _ _ fun high _ => ?_) (by simp)
  rw [usedRow,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

theorem runDigits_short (n : Nat) : (runDigits n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [runDigits]
    split
    · simp
    · have := ih ((n-1)/2) (by omega)
      rw [List.length_cons]
      omega

/-- A block has at most one symbol for every byte and one for its end. -/
theorem columnSymbols_short (last run : Nat) (order xs : List UInt8) :
    (columnSymbols last order run xs).length ≤ run+xs.length+1 := by
  induction xs generalizing order run with
  | nil =>
    have := runDigits_short run
    simp only [columnSymbols,List.length_append,List.length_singleton,List.length_nil]
    omega
  | cons x xs ih =>
    rw [columnSymbols]
    have := runDigits_short run
    split
    · have := ih (run+1) order
      rw [List.length_cons]
      omega
    · have := ih 0 (x::(order.take (order.idxOf x)++order.drop (order.idxOf x+1)))
      rw [List.length_append,List.length_cons,List.length_cons]
      omega

/-- Sorted rotations and one table for every group. -/
def plain (x : List UInt8) : Choice :=
  let rows := (List.range x.length).mergeSort fun i j => decide (rotation x i ≤ rotation x j)
  { rows
    origin := rows.idxOf 0
    tables := [flat ((usedList (uses x)).length+2),flat ((usedList (uses x)).length+2)]
    selectors := List.replicate (((symbolsOf x rows).length+groupSize-1)/groupSize) 0 }

theorem sort_rows (x : List UInt8) :
    Sorted x ((List.range x.length).mergeSort fun i j =>
      decide (rotation x i ≤ rotation x j)) := by
  refine ⟨List.mergeSort_perm ..,?_⟩
  have sorted := List.pairwise_mergeSort (le := fun i j => decide (rotation x i ≤ rotation x j))
    (fun a b c one two => decide_eq_true
      (List.le_trans (of_decide_eq_true one) (of_decide_eq_true two)))
    (fun a b => by simpa using List.le_total (rotation x a) (rotation x b)) (List.range x.length)
  exact sorted.imp fun le => of_decide_eq_true le

/-- **Every text of a block has a legal choice.** -/
theorem plain_valid (some_ : x ≠ []) (small : x.length ≤ largest) : (plain x).Valid x := by
  have sorted := sort_rows x
  have zero : 0 ∈ (plain x).rows :=
    sorted.all.mem_iff.mpr (List.mem_range.mpr (List.length_pos_iff.mpr some_))
  have there : (plain x).origin < (plain x).rows.length := List.idxOf_lt_length_of_mem zero
  have own : (plain x).rows[(plain x).origin]? = some 0 := by
    rw [List.getElem?_eq_getElem there]
    exact congrArg some (List.getElem_idxOf there)
  have few := usedList_small (uses x)
  have many := List.length_pos_iff.mpr (uses_some some_)
  have wide := flat_length (n := (usedList (uses x)).length+2) (by omega) (by omega)
  have table := flat_table (n := (usedList (uses x)).length+2) (by omega) (by omega)
  have length : (lastColumn x (plain x).rows).length = x.length := by
    have := sorted.all.length_eq
    rw [List.length_range] at this
    rw [lastColumn,List.length_map]
    exact this
  have symbols : (symbolsOf x (plain x).rows).length ≤ x.length+1 := by
    have := columnSymbols_short ((usedList (uses x)).length+1) 0 (usedList (uses x))
      (lastColumn x (plain x).rows)
    rw [length,Nat.zero_add] at this
    exact this
  have groups : (plain x).selectors.length =
      ((symbolsOf x (plain x).rows).length+groupSize-1)/groupSize := List.length_replicate ..
  have fifty : groupSize = 50 := rfl
  have large : largest = 900000 := rfl
  have cap : mostSelectors = 18002 := rfl
  rw [fifty] at groups
  refine ⟨sorted,there,(row_zero own).2,Nat.le_refl 2,show 2 ≤ 6 by decide,fun t mem => ?_,
    fun t mem => ?_,?_,fun i mem => ?_,?_⟩
  · have : t = flat ((usedList (uses x)).length+2) := by simpa [plain] using mem
    rw [this,wide]
  · have : t = flat ((usedList (uses x)).length+2) := by simpa [plain] using mem
    rw [this]
    exact table
  · rw [groups]
    omega
  · rw [(List.mem_replicate.mp mem).2]
    exact Nat.zero_lt_two
  · rw [groups,fifty]
    omega

/-! ## The encoder -/

/-- The bytes of a file. `M` is the size of a part of the shortened text. -/
def encode (level M : Nat) (xs : List UInt8) : List UInt8 :=
  let K := if xs = [] then 0 else front (part xs).enter/M+1
  packHigh (fragments level (ready xs M K fun k =>
    plain (text (block (k*M) ((k+1)*M) (tokens xs))))).flatten

/-- **Every input comes back**, for every size of a stream and every division. -/
theorem decode_encode (gaps : List Nat) (multi : Bool) {level : Nat} (low : 1 ≤ level)
    (high : level ≤ 9) (big : 5 ≤ M) (fit : M+4 ≤ 100000*level) (xs : List UInt8) :
    decode ⟨(encode level M xs).toArray⟩ multi
      (readBlock gaps ⟨(encode level M xs).toArray⟩) none = .ok xs := by
  refine serial_back low high fit (K := if xs = [] then 0 else front (part xs).enter/M+1)
    (fun t mem => ?_) (fun k lt => ?_) rfl
  · by_cases none_ : xs = []
    · rw [none_] at mem
      contradiction
    · rw [ite_eq_right none_]
      exact blocks_enough (by omega) xs t mem
  · by_cases none_ : xs = []
    · rw [ite_eq_left none_] at lt
      omega
    · rw [ite_eq_right none_] at lt
      refine plain_valid (block_some big none_ lt) ?_
      have := block_length (tokens_chained xs) (k*M) ((k+1)*M)
      have : largest = 900000 := rfl
      rw [Nat.succ_mul] at *
      omega

end RCompress.Bzip2
