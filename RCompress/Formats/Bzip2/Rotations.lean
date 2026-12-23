import RCompress.Formats.Bzip2.Rows

/-!
Sorted rotations and back.

The encoder sorts the rotations of a block and keeps the last byte of each. The
decoder has only this column and the number of a row that holds the block itself. The
module proves that it gets the block back for every order that sorts the rotations.

Equal rotations, which occur in periodic data, may stand in any order. They end with
the same byte, so every way to sort gives the same column. Only the number of the row
can differ, and each of the equal rows is right. So a sort by many workers writes the
same bits as a serial one, if both take the first of the equal rows.
-/
namespace RCompress.Bzip2

/-- The text read from position i on, around the end. -/
def rotation (x : List UInt8) (i : Nat) : List UInt8 := x.drop i++x.take i

/-- Every position once, in an order that sorts the rotations. -/
structure Sorted (x : List UInt8) (rows : List Nat) : Prop where
  all : rows.Perm (List.range x.length)
  order : rows.Pairwise fun i j => rotation x i ≤ rotation x j

/-- The last byte of every row. -/
def lastColumn (x : List UInt8) (rows : List Nat) : List UInt8 :=
  rows.map fun i => (rotation x i).getLastD 0

/-- The last element in front of the others. -/
def turnBack (w : List UInt8) : List UInt8 := w.getLastD 0::w.dropLast

variable {x w v : List UInt8} {rows : List Nat} {i j n : Nat}

theorem rotation_length (x : List UInt8) (i : Nat) :
    (rotation x i).length = x.length := by
  simp only [rotation,List.length_append,List.length_drop,List.length_take]
  omega

theorem turnBack_split (ne : w ≠ []) : w.dropLast++[w.getLastD 0] = w := by
  have split := List.dropLast_concat_getLast ne
  have same : w.getLastD 0 = w.getLast ne := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne,Option.getD_some]
  rwa [same]

theorem turnBack_snoc (w : List UInt8) (a : UInt8) : turnBack (w++[a]) = a::w := by
  simp [turnBack]

/-- One step back leads to the rotation of the position in front. -/
theorem turnBack_rotation (lt : i < x.length) :
    turnBack (rotation x i) = rotation x ((i+x.length-1)%x.length) := by
  cases i with
  | zero =>
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    have ne : x ≠ [] := by
      intro nil
      simp [nil] at lt
    have split := turnBack_split ne
    have cut : x.length-1 = x.dropLast.length := by simp
    rw [show rotation x 0 = x by simp [rotation]]
    rw [turnBack,rotation,cut]
    conv => rhs; rw [← split]
    simp
  | succ i =>
    rw [show i+1+x.length-1 = i+x.length by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    have here : i < x.length := by omega
    rw [rotation,rotation,List.take_succ_eq_append_getElem here,← List.append_assoc,
      turnBack_snoc,List.drop_eq_getElem_cons here,List.cons_append]

theorem back_perm (n : Nat) :
    ((List.range n).map fun i => (i+n-1)%n).Perm (List.range n) := by
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun i => ?_
  · refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem ?_)
    intro a b ma mb ne same
    have la := List.mem_range.mp ma
    have lb := List.mem_range.mp mb
    apply ne
    have down (c : Nat) (lt : c < n) : (c+n-1)%n = if c = 0 then n-1 else c-1 := by
      split
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [show c+n-1 = c-1+n by omega,Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [down a la,down b lb] at same
    split at same <;> split at same <;> omega
  · rw [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨a,ma,rfl⟩
      have := List.mem_range.mp ma
      exact Nat.mod_lt _ (by omega)
    · intro lt
      refine ⟨(i+1)%n,List.mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
      by_cases last : i+1 = n
      · rw [last,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : i+1 < n),show i+1+n-1 = i+n by omega,
          Nat.add_mod_right]
        exact Nat.mod_eq_of_lt lt

/-- Moving equal last bytes to the front keeps the order. -/
theorem turnBack_le (len : w.length = v.length) (ne : w ≠ [])
    (same : w.getLastD 0 = v.getLastD 0) (le : w ≤ v) : turnBack w ≤ turnBack v := by
  have ne' : v ≠ [] := by
    intro nil
    rw [nil] at len
    exact ne (List.length_eq_zero_iff.mp len)
  rw [← turnBack_split ne,← turnBack_split ne',same] at le
  rw [List.append_right_le_iff_of_length_eq _ (by simp [len])] at le
  rw [turnBack,turnBack,same]
  exact List.cons_le_cons_iff.mpr (.inr ⟨rfl,le⟩)

theorem turnBack_lt (less : w.getLastD 0 < v.getLastD 0) : turnBack w ≤ turnBack v :=
  List.cons_le_cons_iff.mpr (.inl less)

/-- Row i of the sorted rotations. -/
def sortedRow (x : List UInt8) (rows : List Nat) (i : Nat) : List UInt8 :=
  ((rows.map (rotation x))[i]?).getD []

theorem sortedRow_eq (lt : i < rows.length) : sortedRow x rows i = rotation x rows[i] := by
  simp [sortedRow,lt]

theorem column_row (lt : i < rows.length) :
    (lastColumn x rows)[i]? = some ((sortedRow x rows i).getLastD 0) := by
  rw [sortedRow_eq lt]
  simp [lastColumn,lt]

theorem rows_all (rows : List Nat) :
    (List.range rows.length).map (sortedRow x rows) = rows.map (rotation x) := by
  refine List.ext_getElem (by simp) fun i hi hr => ?_
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  exact sortedRow_eq (by simpa using hi)

/-- **Bringing the last byte of every sorted row to the front and sorting by it alone
    gives the sorted rows again.** This is what the order of the decoder does. -/
theorem rows_again (ok : Sorted x rows) :
    (rowOrder (lastColumn x rows)).map (fun i => turnBack (sortedRow x rows i)) =
      rows.map (rotation x) := by
  have size : rows.length = x.length := by simpa using ok.all.length_eq
  have wide : (lastColumn x rows).length = rows.length := by rw [lastColumn,List.length_map]
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => List.le_antisymm) ?_ ?_ ?_
  · refine List.pairwise_map.mpr ?_
    unfold rowOrder
    refine List.pairwise_flatMap.mpr ⟨fun c _ => ?_,?_⟩
    · refine (List.pairwise_lt_range.filter _).imp_of_mem fun {a b} ma mb lt => ?_
      simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,wide] at ma mb
      rw [column_row ma.1,Option.some.injEq] at ma
      rw [column_row mb.1,Option.some.injEq] at mb
      have le := List.pairwise_iff_getElem.mp ok.order a b ma.1 mb.1 lt
      rw [← sortedRow_eq ma.1,← sortedRow_eq mb.1] at le
      refine turnBack_le ?_ ?_ (ma.2.trans mb.2.symm) le
      · rw [sortedRow_eq ma.1,sortedRow_eq mb.1,rotation_length,rotation_length]
      · intro nil
        have zero := congrArg List.length nil
        rw [sortedRow_eq ma.1,rotation_length,List.length_nil] at zero
        omega
    · refine List.pairwise_lt_range.imp_of_mem fun {c d} mc md lt a ma b mb => ?_
      simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,wide] at ma mb mc md
      rw [column_row ma.1,Option.some.injEq] at ma
      rw [column_row mb.1,Option.some.injEq] at mb
      refine turnBack_lt ?_
      rw [ma.2,mb.2,UInt8.lt_iff_toNat_lt,UInt8.toNat_ofNat',UInt8.toNat_ofNat']
      omega
  · exact List.pairwise_map.mpr ok.order
  · have inner := (rowOrder_perm (lastColumn x rows)).map
      (fun i => turnBack (sortedRow x rows i))
    refine inner.trans ?_
    rw [wide]
    change ((List.range rows.length).map (turnBack ∘ sortedRow x rows)).Perm _
    rw [← List.map_map,rows_all,List.map_map]
    refine (ok.all.map _).trans (.trans ?_ (ok.all.map _).symm)
    have back : (List.range x.length).map (turnBack ∘ rotation x) =
        ((List.range x.length).map fun i => (i+x.length-1)%x.length).map (rotation x) := by
      rw [List.map_map]
      exact List.map_congr_left fun i m => turnBack_rotation (List.mem_range.mp m)
    rw [back]
    exact (back_perm _).map _

/-- The step of the decoder goes to the row that starts one byte later. -/
theorem next_row (ok : Sorted x rows) (lt : j < rows.length) :
    rowNext (lastColumn x rows) j < rows.length ∧
      sortedRow x rows j = turnBack (sortedRow x rows (rowNext (lastColumn x rows) j)) := by
  have wide : (lastColumn x rows).length = rows.length := by rw [lastColumn,List.length_map]
  have inside := (rowNext_rows (lastColumn x rows)).inside j (by rwa [wide])
  refine ⟨by rwa [wide] at inside,?_⟩
  have there : j < (rowOrder (lastColumn x rows)).length := by rwa [rowOrder_length,wide]
  have again := congrArg (fun l => (l[j]?).getD []) (rows_again ok)
  simp only [List.getElem?_map,List.getElem?_eq_getElem there,Option.map_some,
    Option.getD_some] at again
  rw [rowNext,List.getElem?_eq_getElem there,Option.getD_some,again]
  simp [sortedRow]

/-- The walk spells the row that it starts from. -/
theorem walk_row (ok : Sorted x rows) (u v : List UInt8) (lt : j < rows.length)
    (row : sortedRow x rows j = u++v) :
    MarkedWalk.serial (rowNext (lastColumn x rows)) (rowByte (lastColumn x rows))
      u.length j = u := by
  induction u generalizing v j with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨inside,back⟩ := next_row ok lt
    rw [row,turnBack,List.cons_append,List.cons.injEq] at back
    have ne : sortedRow x rows (rowNext (lastColumn x rows) j) ≠ [] := by
      rw [sortedRow_eq inside]
      intro nil
      have zero := congrArg List.length nil
      rw [sortedRow_eq lt] at row
      have full := congrArg List.length row
      rw [rotation_length] at zero full
      rw [List.length_nil] at zero
      rw [List.length_append,List.length_cons] at full
      omega
    have split := turnBack_split ne
    rw [← back.1,← back.2,List.append_assoc] at split
    rw [List.length_cons,MarkedWalk.serial,ih _ inside split.symm,rowByte,column_row inside,
      Option.getD_some,← back.1]

/-- **The decoder gets the text back from the sorted rotations**, for every order that
    sorts them and from every row that holds the text. -/
theorem unsort_sorted (ok : Sorted x rows) {origin : Nat} (lt : origin < rows.length)
    (own : sortedRow x rows origin = x) : unsort (lastColumn x rows) origin = x := by
  have size : rows.length = x.length := by simpa using ok.all.length_eq
  have wide : (lastColumn x rows).length = x.length := by rw [lastColumn,List.length_map,size]
  rw [unsort_eq,wide]
  exact walk_row ok x [] lt (by rw [own,List.append_nil])

/-- The row of position 0 holds the text. -/
theorem row_zero {origin : Nat} (own : rows[origin]? = some 0) :
    origin < rows.length ∧ sortedRow x rows origin = x := by
  obtain ⟨lt,zero⟩ := List.getElem?_eq_some_iff.mp own
  refine ⟨lt,?_⟩
  rw [sortedRow_eq lt,zero]
  simp [rotation]

/-- The chains of the parallel decoder get it back too. -/
theorem chains_sorted (ok : Sorted x rows) {origin : Nat} (lt : origin < rows.length)
    (own : sortedRow x rows origin = x) {mark : Nat → Bool} (marked : mark origin = true) :
    MarkedWalk.turns x.length (MarkedWalk.join (rowNext (lastColumn x rows))
      (rowByte (lastColumn x rows)) mark x.length origin x.length origin) = x := by
  have size : rows.length = x.length := by simpa using ok.all.length_eq
  have wide : (lastColumn x rows).length = x.length := by rw [lastColumn,List.length_map,size]
  have both := unsort_chains (last := lastColumn x rows) (mark := mark) (origin := origin)
    (by omega) marked
  rw [wide,unsort_sorted ok lt own] at both
  exact both

/-- **All orders that sort the rotations give the same rows.** -/
theorem sorted_unique {other : List Nat} (one : Sorted x rows) (two : Sorted x other) :
    rows.map (rotation x) = other.map (rotation x) :=
  List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => List.le_antisymm)
    (List.pairwise_map.mpr one.order) (List.pairwise_map.mpr two.order)
    ((one.all.trans two.all.symm).map _)

/-- So they give the same column, and the same rows hold the text. -/
theorem column_unique {other : List Nat} (one : Sorted x rows) (two : Sorted x other) :
    lastColumn x rows = lastColumn x other ∧ sortedRow x rows = sortedRow x other := by
  have same := sorted_unique one two
  refine ⟨?_,funext fun i => by rw [sortedRow,same,sortedRow]⟩
  have last (l : List Nat) :
      lastColumn x l = (l.map (rotation x)).map fun w => w.getLastD 0 := by
    rw [List.map_map]
    rfl
  rw [last,same,last]

end RCompress.Bzip2
