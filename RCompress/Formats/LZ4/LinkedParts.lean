import RCompress.Algorithms.ThirdPlane

/-!
Linked LZ4 blocks as parts of one stream.

A copy of an LZ4 block may reach 65535 bytes back, across the starts of blocks.
That is 255 more than two byte planes can name. The numbers of this module are
those of the format. A worker takes a run of blocks as one part and decodes it
without the bytes in front of it. Names for 65280 of these bytes are enough when
no copy breaks the rule d ≤ 65280 + q, where q counts the bytes since the start.
Only a copy in the first 255 bytes can break it.

Two methods cover the other parts. The worker starts again behind the last copy
that is too far, and the tokens in front of the new start wait for the window. Or
it continues with a third plane, and then no token waits.
-/
namespace RCompress.LZ4
open LZ LZ.Provenance

variable {size : Nat} {h x a : Bytes} {ts us : List Token}

/-- Copies of the block format in a block of at most `size` bytes. -/
def limits (size : Nat) : Limits := ⟨65535,4,size⟩

/-- The names that two byte planes have for the unknown window. -/
def positions : Nat := 65280

/-- **Two planes cannot name the whole window**, and `positions` is the largest number of
    positions that they can name. -/
theorem window_cut : (¬∃ code : Sym (limits size).window → UInt8 × UInt8,
      ∀ x y, code x = code y → x = y) ∧
    (∃ code : Sym positions → UInt8 × UInt8, ∀ x y, code x = code y → x = y) ∧
    ¬∃ code : Sym (positions+1) → UInt8 × UInt8, ∀ x y, code x = code y → x = y := by
  refine ⟨fun some => ?_,pairs_iff.mpr (Nat.le_refl _),fun some => ?_⟩
  · have := pairs_iff.mp some
    simp [limits] at this
  · have := pairs_iff.mp some
    simp [positions] at this

/-- A copy that starts q bytes behind the start of a part names no byte that lies more than
    65535 - q bytes in front of it. -/
theorem front_reach {d l q : Nat} (ok : Legal (limits size) (.copy d l)) :
    d-q ≤ 65535-q := Nat.sub_le_sub_right ok.1.1 q

/-- **The first 255 bytes decide.** Whatever legal tokens follow, the part needs 65280
    positions exactly when its first tokens do. -/
theorem part_first (enough : 255 ≤ span ts) (legal : ∀ t ∈ us, Legal (limits size) t) :
    Near positions 0 (ts++us) ↔ Near positions 0 ts :=
  near_first (show 65535 ≤ 65280+span ts by omega) legal

/-- **A part without far copies.** `h` is all output in front of the part, short or long.
    Two byte expansions with fixed dummy windows, one test and one lookup per byte in the
    last 65280 bytes of `h` give the serial expansion. The part is accepted exactly when no
    pair names a missing position. -/
theorem part_exact (near : Near positions 0 ts) :
    Expands (limits size) h ts a ↔ ∃ low high,
      Expands (limits size) (lowWindow positions).toList ts low ∧
      Expands (limits size) (pageWindow positions).toList (ts.map blank) high ∧
      (∀ k ∈ List.zipWith word low high, k < 256 ∨ 256+(positions-h.length) ≤ k) ∧
      a = List.zipWith (find (frame positions h)) low high :=
  expands_pages (Nat.le_refl _) near

/-- **A start behind known bytes.** When the first 255 bytes `x` of a part are known before
    the planes begin, every legal continuation is exact. The bytes enter the low plane as
    they are and the high plane as zeros. The positions still count from the start of the
    part. -/
theorem part_later (enough : 255 ≤ x.length) (legal : ∀ t ∈ ts, Legal (limits size) t)
    (h : Bytes) : decode (limits size) (h++x) ts =
      (pagesFrom (limits size) positions x ts).bind fun c =>
        if present (positions-h.length) c then some (fillIn (frame positions h) c) else none :=
  pages_from (Nat.le_refl _) (near_behind (show 65535 ≤ 65280+x.length by omega) legal) h

/-- **Linked blocks on many workers.** Each list holds the tokens of one run of blocks. A
    worker starts behind the last copy that is too far for its start. The chain decodes the
    tokens in front of that start and resolves the planes behind it. The result is the
    serial decoder, for every division and with the same rejected streams. -/
theorem linked_exact (h : Bytes) (runs : List (List Token)) :
    linked (limits size) positions h (runs.map (divide positions)) =
      decode (limits size) h runs.flatten :=
  linked_restart (Nat.le_refl _) h runs

/-- **No token has to wait with three planes.** Every legal list of tokens can be decoded without
    its history. `h` is all output in front of the part. The third plane marks the 255 oldest
    positions. -/
theorem part_full : Expands (limits size) h ts a ↔ ∃ vs, ranks (limits size) 65535 ts = some vs ∧
    vs.all (spare 65535 (65535-h.length)) = true ∧ a = vs.map (seek (frame 65535 h)) :=
  expands_ranks (by decide) (Nat.le_refl _)

/-- A part whose copies stay near never sets the third plane, and its other planes are those of
    65280 positions. So a worker can add the third plane at the first copy that is too far. -/
theorem part_two (near : Near positions 0 ts) : ranks (limits size) 65535 ts =
    (pages (limits size) positions ts).map fun c => List.zipWith word c.1 c.2 :=
  ranks_near (k := 255) (by decide) near

/-- **The third plane can be added late.** The copy at the head of `us` may be too far, and `ts`
    are the tokens in front of it. The third plane is the one byte expansion with 255 ones and
    65280 zeros as its window. Up to that copy it is zero, so a worker writes the zeros when it
    meets the copy and goes on from there. -/
theorem part_late (near : Near positions 0 ts) (legal : ∀ t ∈ ts, Legal (limits size) t) :
    let dummy := List.replicate 255 1++List.replicate positions 0
    decode (limits size) dummy ((ts++us).map blank) =
      (decode (limits size) (dummy++List.replicate (span ts) 0) (us.map blank)).map
        (List.replicate (span ts) 0++·) := by
  have late := third_late (k := 255) (us := us) near legal
  rwa [third_window (k := 255) (by decide) (m := 65280) rfl] at late

/-- An encoder that uses no distance above 65280 makes every token boundary a good start. -/
theorem short_starts (short : ∀ t ∈ ts, reach t ≤ positions) :
    divide positions ts = ⟨[],ts⟩ := by
  have all := restart_first positions ts
  have least := all.2.2 [] ts rfl (near_short short 0)
  have none : (restart positions ts).1 = [] := List.eq_nil_of_length_eq_zero (by simpa using least)
  have eq := all.1
  rw [none,List.nil_append] at eq
  rw [divide,none,eq]

/-- **A stream without any good start for two planes.** Copies of four bytes at the distance
    65535 are legal, and in front of each of them a worker needs more than 65280 positions. -/
theorem far_stream (k : Nat) (four : 4 ≤ size) :
    (∀ t ∈ List.replicate k (Token.copy 65535 4), Legal (limits size) t) ∧
      ∀ ts us, ts++us = List.replicate k (.copy 65535 4) → us ≠ [] →
        ¬Near positions 0 us := by
  refine ⟨fun t mem => ?_,fun ts us eq some => never_near (by decide) eq some⟩
  rw [(List.mem_replicate.mp mem).2]
  exact ⟨⟨Nat.le_refl _,by decide,Nat.le_refl _,four⟩,by decide⟩

end RCompress.LZ4
