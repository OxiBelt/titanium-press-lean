import RCompress.Formats.Bzip2.BlockReader

/-!
The sorted rows of a block, read by several chains.

`unsort` walks through all rows of a block one after another. The step from a row to
the next one is a permutation, also for a column that no encoder has written. So the
chains of `MarkedWalk` apply to every block that a file can hold.
-/
namespace RCompress.Bzip2

variable {last : List UInt8} {n i j origin : Nat}

theorem rowOrder_mem : i ∈ rowOrder last ↔ i < last.length := by
  unfold rowOrder
  simp only [List.mem_flatMap,List.mem_range,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,lt,_⟩
    exact lt
  · intro lt
    exact ⟨last[i].toNat,last[i].toNat_lt,lt,by simp [lt]⟩

theorem rowOrder_once (last : List UInt8) : (rowOrder last).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun c _ => List.nodup_range.filter _,?_⟩
  refine List.pairwise_lt_range.imp_of_mem fun {a b} ma mb lt x left y right same => ?_
  simp only [List.mem_filter,decide_eq_true_eq] at left right
  rw [same,right.2,Option.some.injEq] at left
  have ha := List.mem_range.mp ma
  have hb := List.mem_range.mp mb
  have eq := congrArg UInt8.toNat left.2
  rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat'] at eq
  omega

theorem rowOrder_perm (last : List UInt8) : (rowOrder last).Perm (List.range last.length) :=
  (List.perm_ext_iff_of_nodup (rowOrder_once last) List.nodup_range).mpr fun i => by
    rw [rowOrder_mem,List.mem_range]

theorem rowOrder_length (last : List UInt8) : (rowOrder last).length = last.length := by
  simpa using (rowOrder_perm last).length_eq

/-- The step from row to row. -/
def rowNext (last : List UInt8) (r : Nat) : Nat := (rowOrder last)[r]?.getD 0

/-- The first byte of a row. -/
def rowByte (last : List UInt8) (r : Nat) : UInt8 := last[rowNext last r]?.getD 0

/-- The step is a permutation, whatever the column is. -/
theorem rowNext_rows (last : List UInt8) : MarkedWalk.Rows last.length (rowNext last) := by
  constructor
  · intro r lt
    have there : r < (rowOrder last).length := by rwa [rowOrder_length]
    rw [rowNext,List.getElem?_eq_getElem there]
    exact rowOrder_mem.mp (List.getElem_mem there)
  · intro r lr s ls same
    have hr : r < (rowOrder last).length := by rwa [rowOrder_length]
    have hs : s < (rowOrder last).length := by rwa [rowOrder_length]
    rw [rowNext,rowNext,List.getElem?_eq_getElem hr,List.getElem?_eq_getElem hs] at same
    exact (rowOrder_once last).getElem_inj.mp same

theorem unsort_eq (last : List UInt8) (origin : Nat) :
    unsort last origin = MarkedWalk.serial (rowNext last) (rowByte last) last.length origin := by
  unfold unsort
  simp only [List.getElem?_toArray]
  rfl

/-- **Chains give the text of every block.** `mark` holds any rows and the origin. The
    column may come from a damaged file. -/
theorem unsort_chains {mark : Nat → Bool} (inside : origin < last.length)
    (own : mark origin = true) :
    MarkedWalk.turns last.length (MarkedWalk.join (rowNext last) (rowByte last) mark
      last.length origin last.length origin) = unsort last origin := by
  rw [unsort_eq]
  exact MarkedWalk.chains_serial (rowNext_rows last) inside own

end RCompress.Bzip2
