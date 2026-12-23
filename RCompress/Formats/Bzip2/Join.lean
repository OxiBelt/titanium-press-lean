import RCompress.Core.PackMerge
import RCompress.Core.TreeScan
import RCompress.Formats.Bzip2.Stream

/-!
Blocks of any number of bits as one stream.

A worker compresses its block from bit 0 of a buffer of its own. The block belongs at
the sum of the lengths in front of it, which is almost never a multiple of eight. The
worker shifts its bytes to that phase, and the one byte that two neighbours share is
combined. bzip2 fills bytes from the most significant bit on, which is the mirror image
of the order in `PackMerge`, so its theorem carries over.

The checksum of a stream rotates after every block. The checksums of some neighbouring
blocks and their number are enough to compute it in any tree.
-/
namespace RCompress.Bzip2
open Wire

/-! ## Most significant bit first -/

/-- The same byte with its bits in the opposite order. -/
def flip (x : UInt8) : UInt8 := UInt8.ofNat (value (octet x).reverse)

theorem octet_flip (x : UInt8) : octet (flip x) = (octet x).reverse :=
  octet_inverse (by simp)

theorem octet_injective {x y : UInt8} (eq : octet x = octet y) : x = y := by
  have := congrArg value eq
  rw [octet_value,octet_value] at this
  exact UInt8.toNat_inj.mp this

@[simp] theorem flip_flip (x : UInt8) : flip (flip x) = x :=
  octet_injective (by rw [octet_flip,octet_flip,List.reverse_reverse])

/-- The bytes of a bit string, first bit most significant, zeros at the end. -/
def packHigh (bs : Bits) : List UInt8 := (pack bs).map flip

/-- The bits of some bytes, most significant first. -/
def unpackHigh (xs : List UInt8) : Bits := xs.flatMap fun x => (octet x).reverse

theorem unpack_flip (xs : List UInt8) : unpack (xs.map flip) = unpackHigh xs := by
  rw [unpack,List.flatMap_map,unpackHigh]
  simp only [octet_flip]

theorem unpackHigh_pack (bs : Bits) : unpackHigh (packHigh bs) = align bs := by
  rw [packHigh,← unpack_flip,List.map_map,← unpack_pack]
  congr 1
  exact List.map_id'' (fun x => flip_flip x) _

/-- A buffer that starts at bit 0 and the number of its bits hold the whole block. -/
theorem packHigh_take (bs : Bits) : (unpackHigh (packHigh bs)).take bs.length = bs := by
  rw [unpackHigh_pack,align,List.take_left]

theorem orBits_reverse {as bs : Bits} (len : as.length = bs.length) :
    (orBits as bs).reverse = orBits as.reverse bs.reverse := by
  induction as generalizing bs with
  | nil => cases List.length_eq_zero_iff.mp len.symm;rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have same := Nat.succ.inj len
      rw [orBits,List.reverse_cons,List.reverse_cons,List.reverse_cons,ih same,
        orBits_append (by simpa using same)]
      rfl

theorem flip_or (x y : UInt8) : flip (x ||| y) = flip x ||| flip y := by
  have split (x y : UInt8) : octet (x ||| y) = orBits (octet x) (octet y) := by
    rw [octet,UInt8.toNat_or,low_or]
    rfl
  apply octet_injective
  rw [octet_flip,split,split,octet_flip,octet_flip,orBits_reverse (by simp)]

theorem orBytes_flip (xs ys : List UInt8) :
    (orBytes xs ys).map flip = orBytes (xs.map flip) (ys.map flip) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [orBytes,flip_or,ih]

/-- A block at a bit position of an otherwise empty stream. -/
def embedHigh (offset : Nat) (bs : Bits) : List UInt8 := (embed offset bs).map flip

/-- Only the phase of the position matters for the bytes of a worker. -/
theorem embedHigh_eq (offset : Nat) (bs : Bits) :
    embedHigh offset bs = List.replicate (offset/8) 0++
      packHigh (List.replicate (offset%8) false++bs) := by
  rw [embedHigh,embed_eq,List.map_append,List.map_replicate,packHigh]
  rfl

/-- **Workers write one stream.** `fragments` are the header, the blocks and the trailer.
    Every worker shifts its fragment to the sum of the lengths in front of it. In any
    order the combined buffers are the bytes of the serial encoder. -/
theorem join_fragments {fragments : List Bits} {jobs : List (Nat × Bits)}
    (perm : jobs.Perm (offsets 0 fragments)) :
    (jobs.map fun x => embedHigh x.1 x.2).foldl orBytes [] = packHigh fragments.flatten := by
  have all (xs : List (List UInt8)) (acc : List UInt8) :
      (xs.map (·.map flip)).foldl orBytes (acc.map flip) = (xs.foldl orBytes acc).map flip := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.foldl_cons,← orBytes_flip,ih,List.foldl_cons]
  have maps := all (jobs.map fun x => embed x.1 x.2) []
  rw [pack_jobs perm,List.map_map] at maps
  exact maps

/-! ## The checksum of a stream -/

/-- Rotate a checksum once for every one of n blocks. -/
def spin : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | n+1, c => spin n (c.rotateLeft 1)

theorem spin_bit (n : Nat) (c : BitVec 32) (i : Nat) (lt : i < 32) :
    (spin n c).getLsbD i = c.getLsbD ((i+31*n)%32) := by
  induction n generalizing c with
  | zero => rw [spin,show (i+31*0)%32 = i by omega]
  | succ n ih =>
    rw [spin,ih,BitVec.getLsbD_rotateLeft]
    have : (i+31*(n+1))%32 = ((i+31*n)%32+31)%32 := by omega
    rw [this]
    simp only [show 1%32 = 1 from rfl]
    have low : (i+31*n)%32 < 32 := Nat.mod_lt _ (by omega)
    generalize (i+31*n)%32 = k at low ⊢
    by_cases zero : k < 1
    · rw [ite_eq_left zero]
      congr 1
      omega
    · rw [ite_eq_right zero]
      simp only [low,decide_true,Bool.true_and]
      congr 1
      omega

theorem word_ext {a b : BitVec 32} (same : ∀ i < 32, a.getLsbD i = b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i lt => same i lt

theorem spin_xor (n : Nat) (a b : BitVec 32) : spin n (a^^^b) = spin n a^^^spin n b := by
  refine word_ext fun i lt => ?_
  rw [BitVec.getLsbD_xor,spin_bit n _ i lt,spin_bit n _ i lt,spin_bit n _ i lt,
    BitVec.getLsbD_xor]

theorem spin_add (m n : Nat) (c : BitVec 32) : spin (m+n) c = spin n (spin m c) := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,spin,ih,spin]

/-- One rotation by n mod 32 is enough. -/
theorem spin_mod (n : Nat) (c : BitVec 32) : spin (n%32) c = spin n c := by
  refine word_ext fun i lt => ?_
  rw [spin_bit _ _ i lt,spin_bit _ _ i lt]
  congr 1
  omega

/-- The checksums of some neighbouring blocks in one word, and their number. -/
structure Sum where
  blocks : Nat
  word : BitVec 32
  deriving Repr, DecidableEq

def Sum.join (a b : Sum) : Sum := ⟨a.blocks+b.blocks,spin b.blocks a.word^^^b.word⟩

theorem Sum.join_assoc (a b c : Sum) : (a.join b).join c = a.join (b.join c) := by
  simp only [join,Nat.add_assoc,Sum.mk.injEq,true_and]
  rw [spin_xor,← spin_add,BitVec.xor_assoc]

theorem spin_zero (n : Nat) : spin n 0#32 = 0#32 := by
  refine word_ext fun i lt => ?_
  rw [spin_bit n _ i lt,BitVec.getLsbD_zero,BitVec.getLsbD_zero]

theorem Sum.empty_join (a : Sum) : Sum.join ⟨0,0#32⟩ a = a := by
  simp [join,spin_zero]

/-- The checksum that the serial encoder and the walk compute. -/
def streamSum (sums : List (BitVec 32)) : BitVec 32 :=
  sums.foldl (fun c b => c.rotateLeft 1^^^b) 0#32

theorem streamSum_merge (sums : List (BitVec 32)) :
    (streamSum sums).toNat = (sums.map BitVec.toNat).foldl merge 0 := by
  have go (c : BitVec 32) : (sums.foldl (fun c b => c.rotateLeft 1^^^b) c).toNat =
      (sums.map BitVec.toNat).foldl merge c.toNat := by
    induction sums generalizing c with
    | nil => rfl
    | cons b sums ih =>
      rw [List.foldl_cons,ih,List.map_cons,List.foldl_cons,merge]
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact go 0#32

/-- **Any tree of block checksums gives the checksum of the stream.** -/
theorem streamSum_tree (t : TreeScan.Bracket Sum) (sums : List (BitVec 32))
    (leaves : t.leaves = sums.map fun b => ⟨1,b⟩) : (t.fold Sum.join).word = streamSum sums := by
  rw [TreeScan.fold_leaves Sum.join_assoc Sum.empty_join,leaves,streamSum]
  have go (c : Sum) : ((sums.map fun b => (⟨1,b⟩ : Sum)).foldl Sum.join c).word =
      sums.foldl (fun c b => c.rotateLeft 1^^^b) c.word := by
    clear leaves
    induction sums generalizing c with
    | nil => rfl
    | cons b sums ih => rw [List.map_cons,List.foldl_cons,ih];rfl
  exact go _

end RCompress.Bzip2
