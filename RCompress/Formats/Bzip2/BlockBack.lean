import RCompress.Formats.Bzip2.Rotations

/-!
One block of an encoder and back, without its codes.

An encoder cuts the tokens of the first step into blocks, sorts the rotations of the
text of every block and keeps the last column. The decoder sorts the column, walks
through the rows and undoes the runs. The module joins the two proofs. What is left out
is the way of the column into the file: the move-to-front list, the runs of the front
byte and the Huffman codes.
-/
namespace RCompress.Bzip2

/-- The step of the reader and the one of the encoder's proof agree. The reader also gives
    the bytes in front of a missing count. -/
theorem expand_all (xs : List UInt8) :
    expand xs = if (expandAll xs).2 = true then some (expandAll xs).1 else none := by
  induction xs using expandAll.induct with
  | case1 a b c d same =>
    rw [expand.eq_1,expandAll.eq_1]
    simp only [same,and_self,↓reduceIte,Bool.false_eq_true]
  | case2 a b c d same n more ih =>
    rw [expand.eq_2,expandAll.eq_2]
    simp only [same,and_self,↓reduceIte,ih]
    split <;> rfl
  | case3 a b c d rest other ih =>
    have one : expand (a::b::c::d::rest) = (expand (b::c::d::rest)).map (a::·) := by
      cases rest with
      | nil => rw [expand.eq_1,ite_eq_right other]
      | cons n more => rw [expand.eq_2,ite_eq_right other]
    have two : expandAll (a::b::c::d::rest) =
        (a::(expandAll (b::c::d::rest)).1,(expandAll (b::c::d::rest)).2) := by
      cases rest with
      | nil => rw [expandAll.eq_1,ite_eq_right other]
      | cons n more => rw [expandAll.eq_2,ite_eq_right other]
    rw [one,two,ih]
    split <;> rfl
  | case4 xs short =>
    match xs with
    | [] | [_] | [_,_] | [_,_,_] => simp [expand,expandAll]
    | a::b::c::d::rest => exact absurd rfl (short a b c d rest)

variable {xs : List UInt8} {rows : List Nat} {lo hi origin : Nat}

/-- **Every block comes back.** The rows may be sorted by any method, and `origin` is any
    row that holds the text of the block. The count at the end is never missing. -/
theorem block_back (ok : Sorted (text (block lo hi (tokens xs))) rows)
    (lt : origin < rows.length)
    (own : sortedRow (text (block lo hi (tokens xs))) rows origin =
      text (block lo hi (tokens xs))) :
    expandAll (unsort (lastColumn (text (block lo hi (tokens xs))) rows) origin) =
      (bytes (block lo hi (tokens xs)),true) := by
  rw [unsort_sorted ok lt own]
  have back := expand_all (text (block lo hi (tokens xs)))
  rw [expand_block] at back
  split at back
  next whole => exact Prod.ext (Option.some.inj back).symm whole
  next => contradiction

/-- **The blocks of an encoder give back its input.** Block k has the tokens that start in
    part k of the encoded data. Workers may sort the blocks in any way. -/
theorem blocks_back (M K : Nat) (xs : List UInt8) (all : ∀ t ∈ tokens xs, t.offset < K*M)
    (rows : Nat → List Nat) (origin : Nat → Nat)
    (ok : ∀ k < K, Sorted (text (block (k*M) ((k+1)*M) (tokens xs))) (rows k))
    (lt : ∀ k < K, origin k < (rows k).length)
    (own : ∀ k < K, sortedRow (text (block (k*M) ((k+1)*M) (tokens xs))) (rows k) (origin k) =
      text (block (k*M) ((k+1)*M) (tokens xs))) :
    ((List.range K).map fun k => (expandAll (unsort
      (lastColumn (text (block (k*M) ((k+1)*M) (tokens xs))) (rows k)) (origin k))).1).flatten =
        xs := by
  refine Eq.trans (congrArg List.flatten (List.map_congr_left fun k mem => ?_))
    (blocks_bytes M K xs all)
  have inside := List.mem_range.mp mem
  rw [block_back (ok k inside) (lt k inside) (own k inside)]

end RCompress.Bzip2
