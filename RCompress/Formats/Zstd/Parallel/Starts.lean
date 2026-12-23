import RCompress.Algorithms.BlockWalk
import RCompress.Formats.Zstd.Parallel.Tables

/-!
Block lists from stored starts.

The walk over the block headers of a frame is serial, because only the header of a block
tells where the next one starts. A stream may store the starts of some blocks, for example
in a skippable frame. Several workers can then walk at the same time. Stored starts may be
wrong, so they are hints. A worker reads headers from its hint up to a block boundary
that is a hint as well. The runs on the chain from the first block are accepted.

For every set of hints these runs are the serial blocks, divided at the hints that are
block boundaries. Wrong hints cost time and change nothing.
-/
namespace RCompress.Zstd.Parallel
open Wire LZ.Shared BlockWalk

variable {w pos stop : Nat} {raw front tail : Bytes} {bs : List Block}

/-- The block at byte `pos`. Only its header is needed to find the next one. -/
def blockAt (w : Nat) (raw : Bytes) : Source Block := fun pos =>
  (Block.read w (raw.drop pos)).map fun x => ⟨x.1.last,[x.1],pos+x.1.bytes.length⟩

theorem blockAt_iff {e : Extent Block} : blockAt w raw pos = some e ↔ ∃ b tail,
    b.Valid w ∧ raw.drop pos = b.bytes++tail ∧ e = ⟨b.last,[b],pos+b.bytes.length⟩ := by
  constructor
  · intro got
    obtain ⟨⟨b,tail⟩,read,rfl⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨ok,eq⟩ := Block.read_iff.mp read
    exact ⟨b,tail,ok,eq,rfl⟩
  · rintro ⟨b,tail,ok,eq,rfl⟩
    rw [blockAt,eq,Block.read_emit ok]
    rfl

/-- A block has a header of three bytes and stays in the input. -/
theorem blockAt_step {e : Extent Block} (found : blockAt w raw pos = some e) :
    pos+3 ≤ e.next ∧ e.next ≤ raw.length := by
  obtain ⟨b,tail,_,eq,rfl⟩ := blockAt_iff.mp found
  have len := congrArg List.length eq
  have head := Block.length b
  rw [List.length_drop,List.length_append] at len
  simp only
  omega

/-- The serial walk spells the blocks of the format. -/
theorem read_stream (eq : raw.drop pos = front++tail) (spec : BlockStream w bs front) :
    BlockWalk.read raw.length (blockAt w raw) pos = some (bs,pos+front.length) := by
  induction spec generalizing pos with
  | last shape flag =>
    obtain ⟨ok,rfl⟩ := Block.shape_iff.mp shape
    have found := blockAt_iff.mpr ⟨_,_,ok,eq,rfl⟩
    have step := blockAt_step found
    rw [read_step found ⟨by omega,step.2⟩]
    simp [flag]
  | @more b _ bs rest shape flag _ ih =>
    obtain ⟨ok,rfl⟩ := Block.shape_iff.mp shape
    rw [List.append_assoc] at eq
    have found := blockAt_iff.mpr ⟨_,_,ok,eq,rfl⟩
    have step := blockAt_step found
    have next : raw.drop (pos+b.bytes.length) = rest++tail := by
      rw [← List.drop_drop,eq,List.drop_left]
    rw [read_step found ⟨by omega,step.2⟩]
    simp only [flag,Bool.false_eq_true,↓reduceIte,ih next,Option.map_some,List.cons_append,
      List.nil_append,List.length_append,Nat.add_assoc]

theorem stream_read (got : BlockWalk.read raw.length (blockAt w raw) pos = some (bs,stop)) :
    ∃ front tail, raw.drop pos = front++tail ∧ BlockStream w bs front ∧
      stop = pos+front.length := by
  induction pos using walk.induct (size := raw.length) (src := blockAt w raw)
    generalizing bs with
  | case1 pos none => rw [BlockWalk.read,walk,none] at got;contradiction
  | case2 pos e found ok final =>
    rw [read_step found ok,ite_eq_left final] at got
    cases got
    obtain ⟨b,tail,valid,eq,rfl⟩ := blockAt_iff.mp found
    exact ⟨_,tail,eq,.last (Block.shape_iff.mpr ⟨valid,rfl⟩) final,rfl⟩
  | case3 pos e found ok onward ih =>
    rw [read_step found ok,ite_eq_right onward] at got
    obtain ⟨⟨cs,_⟩,later,done⟩ := Option.map_eq_some_iff.mp got
    cases done
    obtain ⟨b,tail,valid,eq,rfl⟩ := blockAt_iff.mp found
    obtain ⟨back,rest,more,spec,rfl⟩ := ih later
    have next : raw.drop (pos+b.bytes.length) = tail := by
      rw [← List.drop_drop,eq,List.drop_left]
    refine ⟨b.bytes++back,rest,?_,.more (Block.shape_iff.mpr ⟨valid,rfl⟩)
      (by simpa using onward) spec,?_⟩
    · rw [eq,← next,more,List.append_assoc]
    · simp only [List.length_append,Nat.add_assoc]
  | case4 pos e found bad =>
    have := blockAt_step found
    exact absurd ⟨by omega,this.2⟩ bad

/-- The serial walk is the block reader of this repository. -/
theorem read_blocks (w : Nat) (raw : Bytes) :
    ((BlockWalk.read raw.length (blockAt w raw) 0).map fun r => (r.1,raw.drop r.2)) =
      readBlocks w (raw.length/3) raw := by
  apply Option.ext
  rintro ⟨bs,tail⟩
  rw [blocks_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨cs,stop⟩,got,eq⟩
    obtain ⟨front,rest,split,spec,rfl⟩ := stream_read got
    rw [List.drop_zero] at split
    cases eq
    refine ⟨front,spec,?_⟩
    rw [Nat.zero_add,split,List.drop_left]
  · rintro ⟨front,spec,eq⟩
    refine ⟨_,read_stream (pos := 0) (by rw [List.drop_zero];exact eq) spec,?_⟩
    rw [Nat.zero_add,eq,List.drop_left]

/-! ## Several workers -/

/-- Workers start at the first block and at the hints. Their accepted runs are groups of
    blocks. The bytes behind the last block are returned as well. -/
def startGroups (w : Nat) (hint : Nat → Bool) (raw : Bytes) :
    Option (List (List Block) × Bytes) :=
  (walk raw.length (jobs raw.length (blockAt w raw) hint 0) 0).map fun runs =>
    (runs.map Extent.data,raw.drop (behind runs))

/-- **Stored starts are hints.** For every set of hints the groups contain the blocks of the
    serial reader, and one side fails exactly when the other does. -/
theorem startGroups_blocks (w : Nat) (hint : Nat → Bool) (raw : Bytes) :
    ((startGroups w hint raw).map fun x => (x.1.flatten,x.2)) =
      readBlocks w (raw.length/3) raw := by
  rw [← read_blocks,← read_jobs (blockAt w raw) hint 0,startGroups,BlockWalk.read]
  simp only [Option.map_map]
  rfl

/-- **Any other workers.** They may stop at any block boundary, give up or skip a hint. If
    the chain of their runs reaches the last block, its blocks are the serial ones. -/
theorem starts_honest {seg : Source Block}
    (honest : ∀ i e, seg i = some e → Run raw.length (blockAt w raw) i e)
    (got : BlockWalk.read raw.length seg 0 = some (bs,stop)) :
    readBlocks w (raw.length/3) raw = some (bs,raw.drop stop) := by
  rw [← read_blocks,read_honest honest got]
  rfl

/-- A worker that gives up when it passes the next hint `stop`. No two such workers read the
    same header. -/
def limited (size : Nat) (src : Source Block) (stop pos : Nat) : Option (Extent Block) :=
  match src pos with
  | none => none
  | some b =>
    if _ok : pos < b.next ∧ b.next ≤ size then
      if b.last || b.next = stop then some b
      else if b.next < stop then (limited size src stop b.next).map (glue b) else none
    else none
termination_by size-pos

/-- Its reports are honest, so `starts_honest` applies to it. -/
theorem limited_run {size : Nat} {src : Source Block} {e : Extent Block}
    (got : limited size src stop pos = some e) : Run size src pos e := by
  induction pos using limited.induct (size := size) (src := src) (stop := stop)
    generalizing e with
  | case1 pos none => rw [limited,none] at got;contradiction
  | case2 pos b found ok closed =>
    rw [limited,found] at got
    simp only [ok,and_self,↓reduceDIte,closed,↓reduceIte] at got
    cases got
    exact .one found ok.1 ok.2
  | case3 pos b found ok more before ih =>
    rw [limited,found] at got
    simp only [ok,and_self,↓reduceDIte,more,before,↓reduceIte] at got
    obtain ⟨d,later,rfl⟩ := Option.map_eq_some_iff.mp got
    exact .more found ok.1 ok.2 (by cases eq : b.last <;> simp_all) (ih later)
  | case4 pos b found ok more past =>
    rw [limited,found] at got
    simp [ok,more,past] at got
  | case5 pos b found bad =>
    rw [limited,found] at got
    simp [bad] at got

/-- **From the bytes of the blocks to the output.** Workers find the blocks from the hints,
    and their runs are the groups. The result is that of the serial reader and the serial
    decoder for every set of hints. -/
theorem hinted_blocks {scan : Scan} (exactly : ∀ x ms, scan x ms = places x ms)
    (f : Nat → Nat → Nat) (c : Context) (s : Tracks) (h : Bytes) (k : Nat)
    (hint : Nat → Bool) (raw : Bytes) :
    ((startGroups w hint raw).bind fun x =>
      (decodeApart commit scan f c s h k x.1).map fun y => (y,x.2)) =
        (readBlocks w (raw.length/3) raw).bind fun x =>
          (blocks c s h k x.1).map fun y => (y,x.2) := by
  rw [← startGroups_blocks w hint raw]
  cases startGroups w hint raw with
  | none => rfl
  | some x => simp only [Option.bind_some,Option.map_some,blocks_apart exactly]

end RCompress.Zstd.Parallel
