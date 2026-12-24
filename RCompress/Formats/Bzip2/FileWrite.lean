import RCompress.Formats.Bzip2.BlockWrite
import RCompress.Formats.Bzip2.RunParts

/-!
Whole files.

The input is divided into tokens and blocks, every block is written with choices of its
own, and the fragments are joined at any bit. The module proves that the reader gets
the input back, with workers on both sides.
-/
namespace RCompress.Bzip2
open Wire

/-- A block that is ready to be written: its text behind the first step and the choices. -/
abbrev Ready := List UInt8 × Choice

/-- The checksum of the bytes that a text stands for. -/
def sumOf (x : List UInt8) : Nat := checksum (expandAll x).1

def fragmentOf (b : Ready) : Bits := digits 48 blockMark++blockBits b.1 (sumOf b.1) b.2

/-- The end of a stream, with the checksum of its blocks. -/
def trailer (sum : Nat) : Bits := digits 48 endMark++digits 32 sum

/-- The letters BZh and the digit of the size. -/
def fileHeader (level : Nat) : Bits := digits 32 (0x425a6830+level)

/-- What the jobs of an encoder write. -/
def fragments (level : Nat) (bs : List Ready) : List Bits :=
  fileHeader level::(bs.map fragmentOf++[trailer ((bs.map fun b => sumOf b.1).foldl merge 0)])

variable {input : ByteArray} {multi : Bool} {gaps : List Nat} {limit sum pos : Nat}
  {bs : List Ready}

theorem checksum_small (xs : List UInt8) : checksum xs < 2^32 := BitVec.isLt _

theorem merge_small (a b : Nat) : merge a b < 2^32 := BitVec.isLt _

/-- The walk over the blocks that a writer has made. -/
theorem walk_back (fits : limit ≤ largest)
    (ok : ∀ b ∈ bs, b.2.Valid b.1 ∧ b.1.length ≤ limit ∧ (expandAll b.1).2 = true)
    (word : sum < 2^32) (all : At input pos ((bs.map fragmentOf).flatten++
      trailer ((bs.map fun b => sumOf b.1).foldl merge sum)))
    (end_ : (pos+((bs.map fragmentOf).flatten++
      trailer ((bs.map fun b => sumOf b.1).foldl merge sum)).length+7)/8 = input.size) :
    ∃ out, walk input multi (readBlock gaps input) none limit sum pos = .ok out ∧
      out.map Block.piece = bs.map fun b => (expandAll b.1).1 := by
  induction bs generalizing sum pos with
  | nil =>
    simp only [List.map_nil,List.flatten_nil,List.nil_append,List.foldl_nil] at all end_
    obtain ⟨mark,rest⟩ := at_append.mp all
    rw [digits_length] at rest
    have found := field_digits mark (by omega) (show endMark < 2^48 by decide)
    have stored := field_digits rest (by omega) word
    have other : ¬endMark = blockMark := by decide
    refine ⟨[],?_,rfl⟩
    rw [walk,turn,found]
    simp only [other,↓reduceIte,stored,ne_eq,not_true_eq_false]
    rw [trailer,List.length_append,digits_length,digits_length] at end_
    rw [ite_eq_left (by omega)]
  | cons b bs ih =>
    obtain ⟨valid,small,whole⟩ := ok b List.mem_cons_self
    simp only [List.map_cons,List.flatten_cons,List.foldl_cons,List.append_assoc] at all end_ ⊢
    obtain ⟨here,later⟩ := at_append.mp all
    obtain ⟨mark,body⟩ := at_append.mp here
    rw [digits_length] at body
    have found := field_digits mark (by omega) (show blockMark < 2^48 by decide)
    have length : (fragmentOf b).length = 48+(blockBits b.1 (sumOf b.1) b.2).length := by
      rw [fragmentOf,List.length_append,digits_length]
    obtain ⟨r,got,piece,complete,stored,actual,next⟩ : ∃ r : Block (List UInt8),
        readBlock gaps input limit (pos+48) = .ok r ∧ r.piece = (expandAll b.1).1 ∧
          r.whole = true ∧ r.stored = sumOf b.1 ∧ r.actual = sumOf b.1 ∧
            r.next = pos+(fragmentOf b).length :=
      ⟨_,block_read gaps valid (checksum_small _) small (by omega) body,rfl,whole,rfl,rfl,by
        rw [length,Nat.add_assoc]
        rfl⟩
    have room := at_end here (by
      intro nil
      rw [nil,List.length_nil] at length
      omega)
    obtain ⟨out,rest,pieces⟩ := ih (fun c mem => ok c (List.mem_cons_of_mem b mem))
      (merge_small sum (sumOf b.1)) later (by
        simp only [List.length_append] at end_ ⊢
        omega)
    have fine : check none r = .ok () := by simp [check,complete,stored,actual]
    refine ⟨r::out,?_,by rw [List.map_cons,piece,pieces]⟩
    rw [walk,turn,found]
    simp only [↓reduceIte,got,fine,Option.map_none]
    rw [stored,next,rest,dite_eq_left (by omega)]
    rfl

/-! ## The header -/

theorem packHigh_append (xs : List UInt8) (bs : Bits) :
    packHigh (unpackHigh xs++bs) = xs++packHigh bs := by
  rw [packHigh,← unpack_flip,pack_append,List.map_append,List.map_map]
  congr 1
  exact List.map_id'' (fun x => flip_flip x) _

theorem fileHeader_bytes {level : Nat} (low : 1 ≤ level) (high : level ≤ 9) :
    fileHeader level = unpackHigh [0x42,0x5a,0x68,UInt8.ofNat (0x30+level)] := by
  have : level = 1 ∨ level = 2 ∨ level = 3 ∨ level = 4 ∨ level = 5 ∨ level = 6 ∨ level = 7 ∨
    level = 8 ∨ level = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem header_read {level : Nat} (low : 1 ≤ level) (high : level ≤ 9) (wrong : Fault)
    (rest : List UInt8) :
    header ⟨([0x42,0x5a,0x68,UInt8.ofNat (0x30+level)]++rest).toArray⟩ wrong 0 =
      .ok (100000*level) := by
  have : level = 1 ∨ level = 2 ∨ level = 3 ∨ level = 4 ∨ level = 5 ∨ level = 6 ∨ level = 7 ∨
    level = 8 ∨ level = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The reader gets every file back**, for every division into blocks and every choice
    of an encoder. -/
theorem file_back {level : Nat} (low : 1 ≤ level) (high : level ≤ 9)
    (ok : ∀ b ∈ bs, b.2.Valid b.1 ∧ b.1.length ≤ 100000*level ∧ (expandAll b.1).2 = true)
    (made : input = ⟨(packHigh (fragments level bs).flatten).toArray⟩) :
    decode input multi (readBlock gaps input) none =
      .ok (bs.map fun b => (expandAll b.1).1).flatten := by
  have whole := at_packHigh (fragments level bs).flatten
  have size : input.size = ((fragments level bs).flatten.length+7)/8 := by
    rw [made]
    change (packHigh (fragments level bs).flatten).toArray.size = _
    rw [List.size_toArray,packHigh,List.length_map,pack_length]
  rw [← made] at whole
  have shape : (fragments level bs).flatten = fileHeader level++((bs.map fragmentOf).flatten++
      trailer ((bs.map fun b => sumOf b.1).foldl merge 0)) := by
    simp [fragments]
  have head : header input .header 0 = .ok (100000*level) := by
    rw [made,shape,fileHeader_bytes low high,packHigh_append]
    exact header_read low high _ _
  rw [shape] at whole size
  have length : (fileHeader level).length = 32 := digits_length ..
  have body := (at_append.mp whole).2
  rw [length,Nat.zero_add] at body
  rw [List.length_append,length] at size
  have cap : 100000*level ≤ largest := by
    have : largest = 900000 := rfl
    omega
  obtain ⟨out,walked,pieces⟩ := walk_back (multi := multi) (gaps := gaps) cap ok
    (by decide) body size.symm
  rw [decode,blocks,head]
  simp only
  rw [walked]
  change Except.ok (out.map Block.piece).flatten = _
  rw [pieces]

/-! ## Workers on both sides -/

/-- The blocks of an encoder: the text of every part of the tokens, with choices. -/
def ready (xs : List UInt8) (M K : Nat) (choice : Nat → Choice) : List Ready :=
  (List.range K).map fun k => (text (block (k*M) ((k+1)*M) (tokens xs)),choice k)

/-- **One writer and one reader.** Every choice that the format allows is allowed here. -/
theorem serial_back {xs : List UInt8} {M K level : Nat} {choice : Nat → Choice}
    (low : 1 ≤ level) (high : level ≤ 9) (fit : M+4 ≤ 100000*level)
    (all : ∀ t ∈ tokens xs, t.offset < K*M)
    (ok : ∀ k < K, (choice k).Valid (text (block (k*M) ((k+1)*M) (tokens xs))))
    (made : input = ⟨(packHigh (fragments level (ready xs M K choice)).flatten).toArray⟩) :
    decode input multi (readBlock gaps input) none = .ok xs := by
  have back (k : Nat) : expandAll (text (block (k*M) ((k+1)*M) (tokens xs))) =
      (Bzip2.bytes (block (k*M) ((k+1)*M) (tokens xs)),true) := by
    have one := expand_all (text (block (k*M) ((k+1)*M) (tokens xs)))
    rw [expand_block] at one
    split at one
    next whole => exact Prod.ext (Option.some.inj one).symm whole
    next => contradiction
  rw [file_back low high (fun b mem => ?_) made]
  · congr 1
    rw [ready,List.map_map]
    refine Eq.trans (congrArg List.flatten (List.map_congr_left fun k _ => ?_))
      (blocks_bytes M K xs all)
    change (expandAll (text (block (k*M) ((k+1)*M) (tokens xs)))).1 = _
    rw [back]
  · obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mem
    refine ⟨ok k (List.mem_range.mp mk),?_,by rw [back]⟩
    have := block_length (tokens_chained xs) (k*M) ((k+1)*M)
    rw [Nat.succ_mul] at this
    change (text (block (k*M) ((k+1)*M) (tokens xs))).length ≤ _
    rw [Nat.succ_mul]
    omega

/-- **Many workers write a file, many workers read it, and the input comes back.** The
    writers put their fragments to the sums of the lengths in front of them, in any order.
    The readers start behind any marks and give any part of what they find. -/
theorem workers_back {xs : List UInt8} {M K level : Nat} {choice : Nat → Choice}
    (low : 1 ≤ level) (high : level ≤ 9) (fit : M+4 ≤ 100000*level)
    (all : ∀ t ∈ tokens xs, t.offset < K*M)
    (ok : ∀ k < K, (choice k).Valid (text (block (k*M) ((k+1)*M) (tokens xs))))
    {jobs : List (Nat × Bits)}
    (perm : jobs.Perm (offsets 0 (fragments level (ready xs M K choice))))
    (made : input = ⟨((jobs.map fun x => embedHigh x.1 x.2).foldl orBytes []).toArray⟩)
    (answers : Nat → Option (Block (List UInt8)))
    (honest : ∀ pos b, field input pos 48 = some blockMark →
      answers (pos+48) = some b → readBlock gaps input largest (pos+48) = .ok b) :
    decode input multi (ahead answers largest (readBlock gaps input)) none = .ok xs := by
  rw [decode,blocks_ahead (readBlock_fair gaps input) answers honest,← decode]
  rw [join_fragments perm] at made
  exact serial_back low high fit all ok made

end RCompress.Bzip2
