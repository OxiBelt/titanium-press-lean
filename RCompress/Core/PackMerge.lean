import RCompress.Core.Tail

/-!
Parallel writers of one logical bit stream. A stream is a list of bits and its
bytes are `pack` of that list, zero padded at the end. Every job writes its own
fragment at its prefix-sum bit offset into a zero buffer; the bytewise OR of the
buffers, in any order, is the packed concatenation. This is a statement about
lists of bytes only. It makes no claim about speed, cache lines or the atomicity
of the byte that two neighbouring jobs share.
-/
namespace RCompress.Wire

/-- Bytewise OR. The tail of the longer operand is kept. -/
def orBytes : Bytes → Bytes → Bytes
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x ||| y) :: orBytes xs ys

@[simp] theorem nil_orBytes (xs : Bytes) : orBytes [] xs = xs := by simp [orBytes]

@[simp] theorem orBytes_nil (xs : Bytes) : orBytes xs [] = xs := by cases xs <;> simp [orBytes]

theorem orBytes_comm (xs ys : Bytes) : orBytes xs ys = orBytes ys xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys <;> simp [orBytes, ih, UInt8.or_comm]

theorem orBytes_assoc (xs ys zs : Bytes) :
    orBytes (orBytes xs ys) zs = orBytes xs (orBytes ys zs) := by
  induction xs generalizing ys zs with
  | nil => simp
  | cons x xs ih =>
    cases ys <;> cases zs <;> simp [orBytes, ih, UInt8.or_assoc]

/-- Bitwise OR of streams. The tail of the longer operand is kept. -/
def orBits : Bits → Bits → Bits
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => (a || b) :: orBits as bs

theorem orBits_length (as bs : Bits) : (orBits as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [orBits]
  | cons a as ih => cases bs <;> simp [orBits, ih]

theorem orBits_get (as bs : Bits) (i : Nat) :
    (orBits as bs)[i]?.getD false = (as[i]?.getD false || bs[i]?.getD false) := by
  induction as generalizing bs i with
  | nil => simp [orBits]
  | cons a as ih => cases bs <;> cases i <;> simp [orBits, ih]

theorem orBits_append {as bs : Bits} (len : as.length = bs.length) (cs ds : Bits) :
    orBits (as ++ cs) (bs ++ ds) = orBits as bs ++ orBits cs ds := by
  induction as generalizing bs with
  | nil => cases List.length_eq_zero_iff.mp len.symm; simp [orBits]
  | cons a as ih =>
    cases bs with
    | nil => simp at len
    | cons b bs => simp [orBits, ih (Nat.succ.inj len)]

theorem low_or (w x y : Nat) : low w (x ||| y) = orBits (low w x) (low w y) := by
  induction w generalizing x y with
  | zero => rfl
  | succ w ih => simp [low, orBits, ← ih, Nat.or_div_two, Nat.or_mod_two_eq_one]

theorem unpack_or (xs ys : Bytes) : unpack (orBytes xs ys) = orBits (unpack xs) (unpack ys) := by
  induction xs generalizing ys with
  | nil => simp [orBits]
  | cons x xs ih =>
    cases ys with
    | nil => cases h : unpack (x::xs) <;> simp [orBits, h]
    | cons y ys =>
      rw [orBytes, unpack_cons, unpack_cons, unpack_cons, ih, orBits_append (by simp), octet,
        UInt8.toNat_or, low_or]
      rfl

theorem bits_ext {as bs : Bits} (len : as.length = bs.length)
    (eq : ∀ i : Nat, as[i]?.getD false = bs[i]?.getD false) : as = bs := by
  apply List.ext_getElem len
  intro i ha hb
  simpa [ha, hb] using eq i

theorem align_get (bs : Bits) (i : Nat) :
    (align bs)[i]?.getD false = bs[i]?.getD false := by
  rw [align, List.getElem?_append]
  split
  · rfl
  next out =>
    rw [List.getElem?_eq_none (Nat.le_of_not_lt out), List.getElem?_replicate]
    split <;> rfl

/-- A fragment written at bit `offset` of an otherwise zero stream. -/
def embed (offset : Nat) (bs : Bits) : Bytes := pack (List.replicate offset false ++ bs)

theorem unpack_zeros (n : Nat) :
    unpack (List.replicate n 0) = List.replicate (8*n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, unpack_cons, ih, Nat.mul_succ, Nat.add_comm,
      ← List.replicate_append_replicate]
    rfl

/-- The job only touches its own bytes: whole zero bytes, then the fragment at
    phase `offset % 8`. -/
theorem embed_eq (offset : Nat) (bs : Bits) :
    embed offset bs =
      List.replicate (offset/8) 0 ++ pack (List.replicate (offset%8) false ++ bs) := by
  rw [← pack_append, unpack_zeros, ← List.append_assoc, List.replicate_append_replicate,
    Nat.div_add_mod, embed]

/-- Two writers with adjacent bit ranges: OR of their buffers is the sequential result. -/
theorem pack_or (as bs : Bits) : pack (as ++ bs) = orBytes (pack as) (embed as.length bs) := by
  apply unpack_injective
  rw [unpack_or, embed, unpack_pack, unpack_pack, unpack_pack]
  apply bits_ext
  · simp only [orBits_length, align, padding, List.length_append, List.length_replicate]
    omega
  · intro i
    rw [orBits_get, align_get, align_get, align_get, List.getElem?_append, List.getElem?_append,
      List.length_replicate]
    split
    next lt => simp [lt]
    next out => simp [List.getElem?_eq_none (Nat.le_of_not_lt out)]

/-- Offsets are prefix sums of the fragment lengths. -/
def offsets : Nat → List Bits → List (Nat × Bits)
  | _, [] => []
  | o, b::bs => (o,b) :: offsets (o+b.length) bs

theorem pack_after (front : Bits) (fragments : List Bits) :
    pack (front ++ fragments.flatten) =
      ((offsets front.length fragments).map fun x => embed x.1 x.2).foldl orBytes (pack front) := by
  induction fragments generalizing front with
  | nil => simp [offsets]
  | cons b bs ih =>
    rw [List.flatten_cons, ← List.append_assoc, ih, pack_or, List.length_append]
    rfl

/-- Every job embeds its fragment at its prefix-sum offset; OR-ing all buffers
    gives the packed concatenation. -/
theorem pack_all (fragments : List Bits) :
    pack fragments.flatten =
      ((offsets 0 fragments).map fun x => embed x.1 x.2).foldl orBytes [] := by
  have nil : pack [] = [] := by simpa using pack_unpack []
  simpa [nil] using pack_after [] fragments

/-- The order in which the jobs' buffers are combined does not matter. -/
theorem any_order {xs ys : List Bytes} (perm : xs.Perm ys) :
    xs.foldl orBytes [] = ys.foldl orBytes [] := by
  generalize ([] : Bytes) = init
  induction perm generalizing init with
  | nil => rfl
  | cons x _ ih => exact ih _
  | swap x y xs =>
    simp only [List.foldl_cons]
    rw [orBytes_assoc, orBytes_comm y x, ← orBytes_assoc]
  | trans _ _ ih ih' => exact (ih _).trans (ih' _)

/-- Jobs finishing in any order still produce the sequential bytes. -/
theorem pack_jobs {fragments : List Bits} {jobs : List (Nat × Bits)}
    (perm : jobs.Perm (offsets 0 fragments)) :
    (jobs.map fun x => embed x.1 x.2).foldl orBytes [] = pack fragments.flatten := by
  rw [pack_all]
  exact any_order (perm.map _)

/-- At most one byte of the left buffer holds the joint. -/
theorem joint_length (as : Bits) : ((pack as).drop (as.length/8)).length ≤ 1 := by
  rw [List.length_drop, pack_length]
  omega

/-- One joint: the left buffer keeps its whole bytes and only the byte holding the
    joint is combined with the right fragment written at phase `as.length % 8`. -/
theorem pack_joint (as bs : Bits) :
    pack (as ++ bs) =
      (pack as).take (as.length/8) ++
        orBytes ((pack as).drop (as.length/8))
          (pack (List.replicate (as.length%8) false ++ bs)) := by
  have len : (as.take (8*(as.length/8))).length = 8*(as.length/8) := by
    rw [List.length_take]; omega
  have whole := unpack_groups (as.take (8*(as.length/8))) (by omega)
  have count := unpack_length (groups (as.take (8*(as.length/8))))
  rw [whole, len] at count
  have split := List.take_append_drop (8*(as.length/8)) as
  have phase : (as.drop (8*(as.length/8))).length = as.length%8 := by
    rw [List.length_drop]; omega
  rw [← whole] at split
  generalize groups (as.take (8*(as.length/8))) = front at split count
  generalize as.drop (8*(as.length/8)) = rest at split phase
  have size : as.length/8 = front.length := by omega
  rw [← phase, size, ← split, List.append_assoc, pack_append, pack_append, List.take_left,
    List.drop_left, pack_or, embed]

end RCompress.Wire
