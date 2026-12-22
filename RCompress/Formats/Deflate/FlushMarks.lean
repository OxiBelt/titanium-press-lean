import RCompress.Formats.Deflate.ParallelRead

/-!
Where the workers of the parallel DEFLATE reader start.

An empty stored block ends with the bytes 00 00 FF FF at a byte boundary. A
search for these bytes finds the end of every such block. The same bytes inside
other blocks give wrong positions, which the parallel reader drops. A worker at
a byte boundary needs only the bytes from there on and counts from bit zero.
-/
namespace RCompress.Deflate.Parallel
open Wire LZ BlockWalk

variable {r : Dynamic.Rule} {pos : Nat} {raw : Bytes}

/-! ## Workers at byte boundaries -/

theorem padding_shift (i pos : Nat) : padding (8*i+pos) = padding pos := by
  unfold padding
  omega

/-- The bits of a block depend on its position modulo eight only. -/
theorem unit_shift {last : Bool} {ts : List Token} {bs : Bits} (i pos : Nat) :
    Live.UnitBlock r (8*i+pos) last ts bs ↔ Live.UnitBlock r pos last ts bs := by
  have same : padding (8*i+pos+3) = padding (pos+3) := by
    rw [Nat.add_assoc,padding_shift]
  constructor
  · intro unit
    cases unit with
    | stored spec => exact .stored (same ▸ spec)
    | fixed body => exact .fixed body
    | dynamic head body => exact .dynamic head body
  · intro unit
    cases unit with
    | stored spec => exact .stored (same.symm ▸ spec)
    | fixed body => exact .fixed body
    | dynamic head body => exact .dynamic head body

theorem unpack_drop (xs : Bytes) (i : Nat) : unpack (xs.drop i) = (unpack xs).drop (8*i) := by
  by_cases inside : i ≤ xs.length
  · have len : (unpack (xs.take i)).length = 8*i := by
      rw [unpack_length,List.length_take]
      omega
    have whole : unpack xs = unpack (xs.take i) ++ unpack (xs.drop i) := by
      rw [← unpack_append,List.take_append_drop]
    rw [whole,← len,List.drop_left]
  · rw [List.drop_of_length_le (by omega),List.drop_of_length_le (by rw [unpack_length];omega)]
    rfl

/-- Count the end of a run from n bits earlier. -/
def shift (n : Nat) (c : Extent Token) : Extent Token := ⟨c.last,c.data,n+c.next⟩

/-- A block behind i bytes is the block of the input without these bytes. -/
theorem source_shift (r : Dynamic.Rule) (raw : Bytes) (i pos : Nat) :
    source r raw (8*i+pos) = (source r (raw.drop i) pos).map (shift (8*i)) := by
  apply Option.ext
  intro b
  rw [source_iff,Option.map_eq_some_iff]
  simp only [source_iff,unit_shift]
  constructor
  · rintro ⟨front,tail,eq,unit,next⟩
    refine ⟨⟨b.last,b.data,pos+front.length⟩,⟨front,tail,?_,unit,rfl⟩,?_⟩
    · rw [unpack_drop,List.drop_drop,eq]
    · obtain ⟨last,data,next⟩ := b
      simp_all [shift,Nat.add_assoc]
  · rintro ⟨c,⟨front,tail,eq,unit,next⟩,rfl⟩
    refine ⟨front,tail,?_,unit,?_⟩
    · rw [← eq,unpack_drop,List.drop_drop]
    · simp [shift,next,Nat.add_assoc]

/-- **A worker at a byte boundary reads the remaining bytes as a stream of its own.** -/
theorem work_shift (r : Dynamic.Rule) (raw : Bytes) (cut : Nat → Bool) (i pos : Nat) :
    work (8*raw.length) (source r raw) cut (8*i+pos) =
      (work (8*(raw.drop i).length) (source r (raw.drop i)) (fun q => cut (8*i+q)) pos).map
        (shift (8*i)) := by
  induction pos using work.induct (size := 8*(raw.drop i).length) (src := source r (raw.drop i))
    (cut := fun q => cut (8*i+q)) with
  | case1 pos none =>
    rw [BlockWalk.work,source_shift,none,BlockWalk.work,none]
    rfl
  | case2 pos b found ok closed =>
    have here := source_shift r raw i pos
    rw [found] at here
    have same : ((shift (8*i) b).last || cut (shift (8*i) b).next) = true := closed
    rw [work_step here (source_step here),work_step found ok,ite_eq_left closed,
      ite_eq_left same]
    rfl
  | case3 pos b found ok more ih =>
    have here := source_shift r raw i pos
    rw [found] at here
    have same : ¬((shift (8*i) b).last || cut (shift (8*i) b).next) = true := more
    have next : (shift (8*i) b).next = 8*i+b.next := rfl
    rw [work_step here (source_step here),work_step found ok,ite_eq_right more,
      ite_eq_right same,next,ih,Option.map_map,Option.map_map]
    rfl
  | case4 pos b found bad => exact absurd (source_step found) bad

/-! ## Marks -/

/-- The length and its complement of an empty stored block. -/
def mark : Bytes := [0,0,255,255]

/-- Byte boundaries directly behind a mark. -/
def marked (raw : Bytes) (pos : Nat) : Bool :=
  pos%8 == 0 && mark.isSuffixOf (raw.take (pos/8))

/-- **The search misses no empty stored block.** -/
theorem flush_marked {last : Bool} {front tail : Bits}
    (eq : (unpack raw).drop pos = last::false::false::(front++tail))
    (empty : Stored.Spec (padding (pos+3)) [] front) :
    marked raw (pos+3+front.length) = true := by
  cases empty with
  | @block gap len check inv pad a b sum =>
    obtain ⟨_,rfl⟩ := field_iff.mp a
    obtain ⟨_,rfl⟩ := field_iff.mp b
    simp only [List.length_nil,Nat.zero_add] at sum
    subst sum
    let m := (pos+3+padding (pos+3))/8
    have at_ : pos+3+padding (pos+3) = 8*m := by
      unfold m padding
      omega
    have bits : low 16 0 ++ low 16 65535 = unpack mark := by decide
    have here : unpack (raw.drop m) = unpack mark ++ tail := by
      rw [unpack_drop,← at_,Nat.add_assoc,← List.drop_drop,eq,← pad,← bits,Nat.add_comm 3]
      simp only [List.drop_succ_cons,List.append_assoc,List.drop_left,unpack_nil,List.nil_append]
      rfl
    have size := congrArg List.length here
    rw [List.length_append,unpack_length,unpack_length,show mark.length = 4 from rfl] at size
    have four : ((raw.drop m).take 4).length = 4 := by
      rw [List.length_take]
      omega
    have found : (raw.drop m).take 4 = mark := by
      apply unpack_injective
      rw [← List.take_append_drop 4 (raw.drop m),unpack_append] at here
      exact List.append_inj_left here (by rw [unpack_length,four];rfl)
    have place : pos+3+(gap++low 16 0++low 16 65535++unpack []).length = 8*(m+4) := by
      simp only [List.length_append,low_length,unpack_nil,List.length_nil,pad]
      omega
    have split : raw.take (m+4) = raw.take m ++ mark := by rw [List.take_add,found]
    rw [List.length_nil,place,marked,Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_mod_right,split]
    simp

end RCompress.Deflate.Parallel
