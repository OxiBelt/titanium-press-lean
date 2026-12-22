import RCompress.Core.PackMerge

/-!
Parallel writers of one byte buffer.

Every piece belongs at the prefix sum of the lengths in front of it. The buffer
may hold anything before the first write. Whatever the order of the writes, it
ends as the concatenation of the pieces, and bytes outside them stay as they
were. This is the byte companion of `pack_jobs`. No byte is shared, so nothing
has to be combined. The statement is about lists of bytes. It makes no claim
about speed.
-/
namespace RCompress.Wire

/-- Write a piece at a byte offset. All other bytes keep their value. -/
def place (buf : Bytes) (offset : Nat) (piece : Bytes) : Bytes :=
  buf.mapIdx fun i old => if i < offset then old else piece[i-offset]?.getD old

@[simp] theorem place_length (buf : Bytes) (offset : Nat) (piece : Bytes) :
    (place buf offset piece).length = buf.length := by simp [place]

theorem place_get (buf : Bytes) (offset : Nat) (piece : Bytes) (i : Nat) :
    (place buf offset piece)[i]? =
      buf[i]?.map fun old => if i < offset then old else piece[i-offset]?.getD old := by
  simp [place]

/-- Pieces that do not overlap can be written in either order, into any buffer. -/
theorem place_comm (buf : Bytes) {a b : Nat × Bytes}
    (apart : a.1+a.2.length ≤ b.1 ∨ b.1+b.2.length ≤ a.1) :
    place (place buf a.1 a.2) b.1 b.2 = place (place buf b.1 b.2) a.1 a.2 := by
  apply List.ext_getElem?
  intro i
  simp only [place_get,Option.map_map]
  cases buf[i]? with
  | none => rfl
  | some old =>
    simp only [Option.map_some,Function.comp,Option.some.injEq]
    by_cases la : i < a.1
    · simp only [la,↓reduceIte]
    · by_cases lb : i < b.1
      · simp only [lb,↓reduceIte]
      · simp only [la,lb,↓reduceIte]
        rcases apart with far | far
        · rw [List.getElem?_eq_none (show a.2.length ≤ i-a.1 by omega)]
          rfl
        · rw [List.getElem?_eq_none (show b.2.length ≤ i-b.1 by omega)]
          rfl

/-- One write behind a finished prefix. -/
theorem place_front {front buf piece : Bytes} (room : piece.length ≤ buf.length) :
    place (front++buf) front.length piece = front++(piece++buf.drop piece.length) := by
  apply List.ext_getElem?
  intro i
  rw [place_get]
  by_cases low : i < front.length
  · rw [List.getElem?_append_left low,List.getElem?_append_left low]
    simp [low]
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
    simp only [low,↓reduceIte]
    generalize i-front.length = j
    by_cases inside : j < piece.length
    · rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside,
        List.getElem?_eq_getElem (show j < buf.length by omega)]
      rfl
    · rw [List.getElem?_append_right (by omega),List.getElem?_drop,
        List.getElem?_eq_none (show piece.length ≤ j by omega),
        show piece.length+(j-piece.length) = j by omega]
      simp

/-- Offsets are prefix sums of the piece lengths. -/
def starts : Nat → List Bytes → List (Nat × Bytes)
  | _, [] => []
  | o, b::bs => (o,b) :: starts (o+b.length) bs

theorem starts_later {o : Nat} {pieces : List Bytes} {x : Nat × Bytes}
    (mem : x ∈ starts o pieces) : o ≤ x.1 := by
  induction pieces generalizing o with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right ..) (ih later)

/-- Two pieces of one plan are the same piece or lie apart. -/
theorem starts_apart {o : Nat} {pieces : List Bytes} {x y : Nat × Bytes}
    (hx : x ∈ starts o pieces) (hy : y ∈ starts o pieces) :
    x = y ∨ x.1+x.2.length ≤ y.1 ∨ y.1+y.2.length ≤ x.1 := by
  induction pieces generalizing o with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp hx with rfl | lx <;> rcases List.mem_cons.mp hy with rfl | ly
    · exact .inl rfl
    · exact .inr (.inl (starts_later ly))
    · exact .inr (.inr (starts_later lx))
    · exact ih lx ly

/-- All writes of a list of jobs, in the order of the list. -/
def placeAll (buf : Bytes) (jobs : List (Nat × Bytes)) : Bytes :=
  jobs.foldl (fun b x => place b x.1 x.2) buf

theorem place_order (front buf : Bytes) (pieces : List Bytes)
    (room : pieces.flatten.length ≤ buf.length) :
    placeAll (front++buf) (starts front.length pieces) =
      front++(pieces.flatten++buf.drop pieces.flatten.length) := by
  induction pieces generalizing front buf with
  | nil => simp [placeAll,starts]
  | cons b bs ih =>
    rw [List.flatten_cons,List.length_append] at room
    have later := ih (front++b) (buf.drop b.length) (by rw [List.length_drop];omega)
    rw [List.length_append,List.append_assoc] at later
    rw [starts,placeAll,List.foldl_cons,place_front (show b.length ≤ buf.length by omega)]
    refine Eq.trans later ?_
    rw [List.flatten_cons,List.length_append,List.drop_drop]
    simp only [List.append_assoc]

theorem place_perm {o : Nat} {pieces : List Bytes} {jobs more : List (Nat × Bytes)}
    (perm : jobs.Perm more) (plan : ∀ x ∈ jobs, x ∈ starts o pieces) (buf : Bytes) :
    placeAll buf jobs = placeAll buf more := by
  refine perm.foldl_eq' (fun x hx y hy z => ?_) buf
  rcases starts_apart (plan x hx) (plan y hy) with rfl | apart
  · rfl
  · exact place_comm z apart

/-- **Pieces may be written in any order.** Every job writes one piece at its
    prefix-sum offset into a buffer with arbitrary contents. Bytes behind the last
    piece are not touched. -/
theorem place_jobs {pieces : List Bytes} {jobs : List (Nat × Bytes)}
    (perm : jobs.Perm (starts 0 pieces)) {buf : Bytes}
    (room : pieces.flatten.length ≤ buf.length) :
    placeAll buf jobs = pieces.flatten++buf.drop pieces.flatten.length := by
  rw [place_perm perm (fun x mem => perm.mem_iff.mp mem) buf]
  exact place_order [] buf pieces room

/-- A buffer of the exact size ends as the concatenation. -/
theorem place_exact {pieces : List Bytes} {jobs : List (Nat × Bytes)}
    (perm : jobs.Perm (starts 0 pieces)) {buf : Bytes}
    (room : buf.length = pieces.flatten.length) : placeAll buf jobs = pieces.flatten := by
  rw [place_jobs perm (by omega),List.drop_eq_nil_of_le (by omega),List.append_nil]

/-! ## Pieces of a bit stream that end at byte boundaries -/

theorem pack_aligned {a : Bits} (whole : a.length%8 = 0) (b : Bits) :
    pack (a++b) = pack a++pack b := by
  have eq := pack_append (pack a) b
  rwa [unpack_pack,align_already whole] at eq

/-- Fragments whose predecessors end at byte boundaries can be packed on their own. -/
theorem pack_pieces {fragments : List Bits}
    (whole : ∀ x ∈ fragments.dropLast, x.length%8 = 0) :
    pack fragments.flatten = (fragments.map pack).flatten := by
  have nil : pack [] = [] := by simpa using pack_unpack []
  induction fragments with
  | nil => simp [nil]
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      rw [List.dropLast_cons_of_ne_nil (by simp)] at whole
      rw [List.flatten_cons,pack_aligned (whole a List.mem_cons_self),
        ih fun x mem => whole x (List.mem_cons_of_mem _ mem),List.map_cons (l := b::bs),
        List.flatten_cons]

/-- Encoder jobs with byte-aligned fragments write one stream in any order. -/
theorem place_fragments {fragments : List Bits} {jobs : List (Nat × Bytes)}
    (whole : ∀ x ∈ fragments.dropLast, x.length%8 = 0)
    (perm : jobs.Perm (starts 0 (fragments.map pack))) {buf : Bytes}
    (room : buf.length = (pack fragments.flatten).length) :
    placeAll buf jobs = pack fragments.flatten := by
  rw [pack_pieces whole] at room ⊢
  exact place_exact perm room

end RCompress.Wire
