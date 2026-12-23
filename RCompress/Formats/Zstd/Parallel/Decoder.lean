import RCompress.Formats.Zstd.Parallel.Drafts
import RCompress.Formats.Zstd.Decoder

/-!
The blocks of one Zstandard frame decoded by many workers.

Block sizes are stored, so the starts of all blocks are known before a block is read. A
group of neighbouring blocks needs the entropy tables in front of it to undo its entropy
coding, and nothing else. The rest is the decoder on opened blocks: a draft of every
group, one scan and execution against the shared output.

`blocks_groups` proves equality with the serial block decoder of this repository,
`frame_groups` with its frame decoder and `stream_groups` with its decoder for complete
inputs. All of them include the inputs that the serial decoder rejects.
-/
namespace RCompress.Zstd.Parallel
open Wire LZ LZ.Shared

variable {c : Context} {old new : Tracks} {h out : Bytes} {b : Block} {bs : List Block}
  {k : Nat}

/-- The entropy tables in front of a block. A block may use them again. -/
structure Books where
  tree : Option Huffman.Book := none
  tables : Option Seq.Tables := none

def books (s : Tracks) : Books := ⟨s.tree,s.tables⟩

def Books.tracks (s : Books) (r : Repeats) : Tracks := ⟨r,s.tree,s.tables⟩

/-- Undo the entropy coding of one block. The result is its literals and its sequences. -/
def openBlock (c : Context) (s : Books) (b : Block) : Option (Body × Books) :=
  if b.kind = 2 then do
    let (pool,tree,rest) ← Literals.read s.tree (blockLimit c.window) b.payload
    let (seqs,tables) ← Seq.readSection s.tables rest
    return (⟨pool,seqs⟩,⟨tree,tables⟩)
  else (plainBlock (blockLimit c.window) b).map fun out => (⟨out,[]⟩,s)

/-- Entropy decoding and execution are two separate steps of the serial decoder. -/
theorem part_open : Part c old h b out new ↔ ∃ x t, openBlock c (books old) b = some x ∧
    execute c old.repeats h x.1.pool (blockLimit c.window) x.1.seqs = some (out,t) ∧
      new = x.2.tracks t := by
  constructor
  · intro run
    cases run with
    | raw plain le =>
      have kind : b.kind ≠ 2 := by cases plain <;> simp
      refine ⟨(⟨out,[]⟩,books old),old.repeats,?_,by simp [execute,le],rfl⟩
      rw [openBlock,ite_eq_right kind,(plain_exact ..).mpr ⟨plain,le⟩]
      rfl
    | @coded a z pool book qs tables out r kind eq lit codes run le =>
      have room : pool.length ≤ blockLimit c.window := by
        have := run.account
        omega
      have first := (Literals.exact_read (xs := b.payload) (tail := z)).mpr ⟨room,a,lit,eq⟩
      refine ⟨(⟨pool,qs⟩,⟨book,tables⟩),r,?_,run.complete le,rfl⟩
      simp only [openBlock,kind,↓reduceIte,books,first,Option.bind_eq_bind,Option.bind_some,
        Seq.section_exact.mpr codes,Option.pure_def]
  · rintro ⟨⟨body,after⟩,t,opened,run,rfl⟩
    obtain ⟨run,le⟩ := execute_iff.mp run
    rw [openBlock] at opened
    split at opened
    next kind =>
      obtain ⟨⟨pool,tree,rest⟩,lit,more⟩ := Option.bind_eq_some_iff.mp opened
      obtain ⟨⟨seqs,tables⟩,codes,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      obtain ⟨_,a,book,eq⟩ := Literals.exact_read.mp lit
      exact .coded kind eq book (Seq.section_exact.mp codes) run le
    next =>
      obtain ⟨data,plain,eq⟩ := Option.map_eq_some_iff.mp opened
      cases eq
      cases run
      exact .raw ((plain_exact ..).mp plain).1 le

/-- Undo the entropy coding of neighbouring blocks. -/
def openAll (c : Context) (s : Books) : List Block → Option (List Body × Books)
  | [] => some ([],s)
  | b::bs => (openBlock c s b).bind fun x => (openAll c x.2 bs).map fun y => (x.1::y.1,y.2)

theorem decoded_open : Decoded c old h bs out new ↔ ∃ x t, openAll c (books old) bs = some x ∧
    perform c (blockLimit c.window) old.repeats h x.1 = some (out,t) ∧ new = x.2.tracks t := by
  induction bs generalizing old h out new with
  | nil =>
    constructor
    · intro run
      cases run
      exact ⟨_,_,rfl,rfl,rfl⟩
    · rintro ⟨_,_,eq,run,rfl⟩
      cases eq
      cases run
      exact .nil ..
  | cons b bs ih =>
    constructor
    · intro run
      cases run with
      | cons first rest =>
        obtain ⟨⟨body,after⟩,t,opened,run,rfl⟩ := part_open.mp first
        obtain ⟨⟨more,last⟩,u,others,runs,rfl⟩ := ih.mp rest
        change openAll c after bs = _ at others
        change perform c _ t _ more = _ at runs
        refine ⟨(body::more,last),u,?_,?_,rfl⟩
        · simp only [openAll,opened,Option.bind_some,others,Option.map_some]
        · simp only [perform,run,Option.bind_some,runs,Option.map_some]
    · rintro ⟨x,u,opened,run,rfl⟩
      obtain ⟨⟨body,after⟩,one,more⟩ := Option.bind_eq_some_iff.mp opened
      obtain ⟨⟨bodies,last⟩,others,eq⟩ := Option.map_eq_some_iff.mp more
      cases eq
      obtain ⟨⟨a,t⟩,first,rest⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨z,v⟩,runs,eq⟩ := Option.map_eq_some_iff.mp rest
      cases eq
      exact .cons (part_open.mpr ⟨_,t,one,first,rfl⟩)
        (ih.mpr ⟨(bodies,last),v,others,runs,rfl⟩)

/-- The serial block decoder in two passes: entropy coding first, copies later. -/
theorem blocks_open (c : Context) (s : Tracks) (h : Bytes) (k : Nat) (bs : List Block) :
    blocks c s h k bs = (openAll c (books s) bs).bind fun x =>
      (perform c (blockLimit c.window) s.repeats h x.1).bind fun y =>
        if y.1.length ≤ k then some (y.1,x.2.tracks y.2) else none := by
  apply Option.ext
  rintro ⟨out,new⟩
  rw [blocks_exact,decoded_open]
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨x,t,opened,run,rfl⟩,le⟩
    exact ⟨x,opened,_,run,ite_eq_left le⟩
  · rintro ⟨x,opened,y,run,last⟩
    split at last
    next le => cases last;exact ⟨⟨x,y.2,opened,run,rfl⟩,le⟩
    next => contradiction

/-! ## Groups of blocks -/

/-- Every group is opened with the tables in front of it. -/
def openGroups (c : Context) (s : Books) : List (List Block) → Option (List (List Body) × Books)
  | [] => some ([],s)
  | g::gs => (openAll c s g).bind fun x => (openGroups c x.2 gs).map fun y => (x.1::y.1,y.2)

theorem openAll_append (c : Context) (s : Books) (as bs : List Block) :
    openAll c s (as++bs) = (openAll c s as).bind fun x =>
      (openAll c x.2 bs).map fun y => (x.1++y.1,y.2) := by
  induction as generalizing s with
  | nil => simp [openAll]
  | cons a as ih =>
    rw [List.cons_append,openAll,openAll]
    cases openBlock c s a with
    | none => rfl
    | some x =>
      simp only [Option.bind_some,ih]
      cases openAll c x.2 as with
      | none => rfl
      | some y =>
        simp only [Option.bind_some,Option.map_some]
        cases openAll c y.2 bs <;> rfl

theorem openGroups_flatten (c : Context) (s : Books) (gs : List (List Block)) :
    openAll c s gs.flatten = (openGroups c s gs).map fun x => (x.1.flatten,x.2) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatten_cons,openAll_append,openGroups]
    cases openAll c s g with
    | none => rfl
    | some x =>
      simp only [Option.bind_some,ih]
      cases openGroups c x.2 gs <;> rfl

/-- How the opened groups are executed: on symbols or on planes. -/
abbrev Exec := Bytes → List ((Nat → Nat) × List (Item Nat)) → Bytes

/-- How the places are found. -/
abbrev Scan := Option Place → List (Option Summary) → List (Option Place) × Option Place

/-- The parallel decoder of the blocks of a frame. The limit k on the output is tested with
    the length that the scan yields. -/
def decodeGroups (exec : Exec) (scan : Scan) (f : Nat → Nat → Nat) (c : Context) (s : Tracks)
    (h : Bytes) (k : Nat) (groups : List (List Block)) : Option (Bytes × Tracks) :=
  (openGroups c (books s) groups).bind fun x =>
    (assembleWith exec scan f c (blockLimit c.window) s.repeats h x.1).bind fun y =>
      if y.2.position ≤ h.length+k then some (y.1,x.2.tracks y.2.repeats) else none

/-- **The parallel block decoder is the serial block decoder.** This holds for every
    division of the blocks into groups, every scan that yields the serial places and all
    frontiers, and it includes the rejected inputs. -/
theorem blocks_groups {scan : Scan} (exactly : ∀ x ms, scan x ms = places x ms)
    (f : Nat → Nat → Nat) (c : Context) (s : Tracks) (h : Bytes) (k : Nat)
    (groups : List (List Block)) :
    decodeGroups commit scan f c s h k groups = blocks c s h k groups.flatten := by
  rw [blocks_open,openGroups_flatten,decodeGroups]
  cases openGroups c (books s) groups with
  | none => rfl
  | some x =>
    simp only [Option.bind_some,Option.map_some]
    change (assemble scan f c _ s.repeats h x.1).bind _ = _
    rw [assemble_perform exactly]
    cases perform c (blockLimit c.window) s.repeats h x.1.flatten with
    | none => rfl
    | some y =>
      simp only [Option.map_some,Option.bind_some,Place.behind,Nat.add_le_add_iff_left]

/-- **The same on two planes.** The window and the dictionary have at most 254 pieces of
    65536 bytes together. -/
theorem blocks_planes {scan : Scan} (exactly : ∀ x ms, scan x ms = places x ms)
    (f : Nat → Nat → Nat) {c : Context} (small : c.window+c.dictionary.length ≤ 254*65536)
    (s : Tracks) (h : Bytes) (k : Nat) (groups : List (List Block)) :
    decodeGroups (commitPlanes (c.window+c.dictionary.length)) scan f c s h k groups =
      blocks c s h k groups.flatten := by
  rw [← blocks_groups exactly f]
  simp only [decodeGroups]
  congr 1
  funext x
  rw [planes_assemble small]
  rfl

/-! ## Frames and complete inputs -/

/-- The frame decoder with a parallel block decoder. `cut` divides the blocks. -/
def frameGroups (cut : List Block → List (List Block)) (scan : Scan) (f : Nat → Nat → Nat)
    (p : Policy) (k : Nat) : Frame → Option Bytes
  | .skip .. => some []
  | .standard h bs cs => do
    if h.window ≤ p.maxWindow then
      let d ← chooseDictionary p h.dictionary
      let (out,_) ← decodeGroups commit scan f (context p h d) d.tracks [] k (cut bs)
      if lengthOK h.content out.length ∧ check out h.checksum cs then some out else none
    else none

variable {cut : List Block → List (List Block)} {scan : Scan}

theorem frame_groups (whole : ∀ bs, (cut bs).flatten = bs)
    (exactly : ∀ x ms, scan x ms = places x ms) (f : Nat → Nat → Nat) (p : Policy) :
    frameGroups cut scan f p = decodeFrame p := by
  funext k frame
  cases frame with
  | skip => rfl
  | standard h bs cs =>
    simp only [frameGroups,decodeFrame,bounded_blocks_eq,blocks_groups exactly,whole]

/-- A complete input of any number of frames. -/
def streamGroups (cut : List Block → List (List Block)) (scan : Scan) (f : Nat → Nat → Nat)
    (p : Policy) (k : Nat) (xs : Bytes) : Option Bytes := do
  if xs = [] then none else
    let fs ← readSeries (xs.length/8) xs
    concatenate (frameGroups cut scan f p) k fs

/-- **The parallel decoder is the decoder of this repository** for every input, every
    policy and every output limit. -/
theorem stream_groups (whole : ∀ bs, (cut bs).flatten = bs)
    (exactly : ∀ x ms, scan x ms = places x ms) (f : Nat → Nat → Nat) (p : Policy) :
    streamGroups cut scan f p = decode p := by
  funext k xs
  simp only [streamGroups,decode,frame_groups whole exactly]

/-- An accepted output is an output of the frame format, and every valid input within the
    limit is accepted. -/
theorem stream_exact (whole : ∀ bs, (cut bs).flatten = bs)
    (exactly : ∀ x ms, scan x ms = places x ms) (f : Nat → Nat → Nat) (p : Policy) :
    Bounded (streamGroups cut scan f p) (Stream p) := by
  rw [stream_groups whole exactly]
  exact decode_iff p

end RCompress.Zstd.Parallel
