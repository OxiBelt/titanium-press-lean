import RCompress.Core.PlaceBytes

/-!
The blocks of a bzip2 file, read by one front with the help of workers.

A file is one stream after another. A stream has a header with the size of its blocks,
then blocks, which start at any bit behind a mark of 48 bits, then another mark and the
combined checksum of the blocks. Where a block ends is known only once it has been read.

A worker can search for the mark and read the block behind it before anyone knows that
a block starts there. The mark can also occur inside a block by chance, and the worker
does not know the size that the stream allows. The front walks along the true blocks.
It takes the answer of a worker if there is one and the size is right, and reads the
block itself otherwise.

The module proves that this front returns what the serial one returns: the same blocks
or the same fault, for every set of answers, the output limit and the bytes behind the
last stream included. The reader of a block is a parameter.
-/
namespace RCompress.Bzip2

/-! ## The file -/

/-- Why a file is refused. -/
inductive Fault where
  | truncated
  /-- The file does not start with a stream. -/
  | header
  /-- Something else follows a stream. -/
  | trailing
  /-- Neither a block nor the end of the stream. -/
  | mark
  | symbols
  | tables
  | selector
  | codeLength
  | overfull
  | code
  | long
  | origin
  | count
  | output
  | checksum (expected actual : Nat)
  deriving Repr, DecidableEq

/-- Bit i of a file. The most significant bit of a byte comes first. -/
def bit (input : ByteArray) (i : Nat) : Bool := (input.get! (i/8)).toNat.testBit (7-i%8)

/-- The n bits at a position as a number. -/
def field (input : ByteArray) (pos n : Nat) : Option Nat :=
  if pos+n ≤ 8*input.size then
    some ((List.range n).foldl (fun v i => 2*v+(bit input (pos+i)).toNat) 0)
  else none

/-- The first digits of pi stand in front of a block. -/
def blockMark : Nat := 0x314159265359

/-- The first digits of its square root stand in front of the end of a stream. -/
def endMark : Nat := 0x177245385090

/-- One byte of a header. -/
def letter (input : ByteArray) (wrong : Fault) (at_ : Nat) (ok : UInt8 → Bool) :
    Except Fault UInt8 :=
  if h : at_ < input.size then if ok input[at_] then .ok input[at_] else .error wrong
  else .error .truncated

/-- Read the four bytes of a header. They hold the size of the blocks. -/
def header (input : ByteArray) (wrong : Fault) (at_ : Nat) : Except Fault Nat := do
  discard <| letter input wrong at_ (· == 0x42)
  discard <| letter input wrong (at_+1) (· == 0x5a)
  discard <| letter input wrong (at_+2) (· == 0x68)
  let digit ← letter input wrong (at_+3) fun d => 0x31 ≤ d && d ≤ 0x39
  return 100000*(digit.toNat-0x30)

/-- The checksum of a stream after one more block. -/
def merge (sum block : Nat) : Nat :=
  ((BitVec.ofNat 32 sum).rotateLeft 1 ^^^ BitVec.ofNat 32 block).toNat

/-- What a reader says about a block. `piece` stands for its bytes. Only these numbers
    are used to go on. -/
structure Block (T : Type) where
  piece : T
  /-- Bytes in front of the run-length step, which the size of the stream limits. -/
  length : Nat
  /-- Bytes of output. -/
  size : Nat
  /-- No count is missing at the end. -/
  whole : Bool
  /-- The checksum in the file. -/
  stored : Nat
  /-- The checksum of the bytes. -/
  actual : Nat
  /-- The position behind the block. -/
  next : Nat
  deriving Repr, DecidableEq

/-- A reader gets the largest length and a position. -/
abbrev Reader (T : Type) := Nat → Nat → Except Fault (Block T)

/-- The checks of the front, in this order. -/
def check {T : Type} (room : Option Nat) (b : Block T) : Except Fault Unit :=
  if room.any (· < b.size) then .error .output
  else if b.whole = false then .error .count
  else if b.stored ≠ b.actual then .error (.checksum b.stored b.actual)
  else .ok ()

/-- What the front does at a position. -/
inductive Turn (T : Type) where
  /-- The file ends here, or it is refused. -/
  | stop (fault : Option Fault)
  /-- A block that passed all checks. -/
  | take (block : Block T)
  /-- Another stream starts, with this limit and its first mark at this position. -/
  | restart (limit pos : Nat)
  deriving Repr, DecidableEq

variable {T U : Type}

/-- One turn. `room` is the output that may still follow, `limit` the size of the blocks
    and `sum` the checksum of the blocks of the stream so far. `multi` says whether
    another stream may follow the first one. -/
def turn (input : ByteArray) (multi : Bool) (read : Reader T) (room : Option Nat)
    (limit sum pos : Nat) : Turn T :=
  match field input pos 48 with
  | none => .stop (some .truncated)
  | some m =>
    if m = blockMark then
      match read limit (pos+48) with
      | .error e => .stop (some e)
      | .ok b =>
        match check room b with
        | .error e => .stop (some e)
        | .ok _ => .take b
    else if m = endMark then
      match field input (pos+48) 32 with
      | none => .stop (some .truncated)
      | some stored =>
        if stored ≠ sum then .stop (some (.checksum stored sum))
        else if (pos+80+7)/8 = input.size then .stop none
        else if multi then
          match header input .trailing ((pos+80+7)/8) with
          | .error e => .stop (some e)
          | .ok limit => .restart limit (8*((pos+80+7)/8)+32)
        else .stop (some .trailing)
    else .stop (some .mark)

/-- Walk over the blocks from a position where a mark has to stand. A turn that does not
    advance inside the file is refused. No reader of real blocks gives one. -/
def walk (input : ByteArray) (multi : Bool) (read : Reader T) (room : Option Nat)
    (limit sum pos : Nat) : Except Fault (List (Block T)) :=
  match turn input multi read room limit sum pos with
  | .stop none => .ok []
  | .stop (some e) => .error e
  | .take b =>
    if _ok : pos < b.next ∧ pos < 8*input.size then
      (walk input multi read (room.map (·-b.size)) limit (merge sum b.stored) b.next).map (b::·)
    else .error .mark
  | .restart limit next =>
    if _ok : pos < next ∧ pos < 8*input.size then walk input multi read room limit 0 next
    else .error .mark
termination_by 8*input.size-pos

/-- Read a whole file. -/
def blocks (input : ByteArray) (multi : Bool) (read : Reader T) (room : Option Nat) :
    Except Fault (List (Block T)) :=
  match header input .header 0 with
  | .error e => .error e
  | .ok limit => walk input multi read room limit 0 32

/-! ## Two readers -/

variable {input : ByteArray} {multi : Bool} {read other : Reader T} {room : Option Nat}
  {limit sum pos top : Nat}

theorem walk_congr (same : ∀ room limit sum pos,
    turn input multi read room limit sum pos = turn input multi other room limit sum pos) :
    walk input multi read room limit sum pos = walk input multi other room limit sum pos := by
  induction room, limit, sum, pos using walk.induct (input := input) (multi := multi)
      (read := read) with
  | case1 room limit sum pos found =>
    rw [walk,found,walk,← same,found]
  | case2 room limit sum pos e found =>
    rw [walk,found,walk,← same,found]
  | case3 room limit sum pos b found ok ih =>
    rw [walk,found,walk,← same,found]
    simp only [ok,and_self,↓reduceDIte,ih]
  | case4 room limit sum pos b found bad =>
    rw [walk,found,walk,← same,found]
    simp only [bad,↓reduceDIte]
  | case5 room limit sum pos later next found ok ih =>
    rw [walk,found,walk,← same,found]
    simp only [ok,and_self,↓reduceDIte,ih]
  | case6 room limit sum pos later next found bad =>
    rw [walk,found,walk,← same,found]
    simp only [bad,↓reduceDIte]

/-- **The front asks only behind marks.** What a reader says about any other position has
    no influence. -/
theorem blocks_marked (same : ∀ limit pos, field input pos 48 = some blockMark →
    read limit (pos+48) = other limit (pos+48)) :
    blocks input multi read room = blocks input multi other room := by
  unfold blocks
  split
  · rfl
  · refine walk_congr fun room limit sum pos => ?_
    unfold turn
    cases found : field input pos 48 with
    | none => rfl
    | some m =>
      by_cases mark : m = blockMark
      · subst mark
        simp only [↓reduceIte,same limit pos found]
      · simp only [mark,↓reduceIte]

/-! ## Answers in advance -/

/-- The limit of a reader only decides which blocks are too long. -/
def Fair (read : Reader T) (top : Nat) : Prop :=
  ∀ limit ≤ top, ∀ pos b, read top pos = .ok b → b.length ≤ limit → read limit pos = .ok b

/-- Take the answer of a worker if the block is not too long. Read it otherwise. -/
def ahead (answers : Nat → Option (Block T)) (top : Nat) (read : Reader T) : Reader T :=
  fun limit pos =>
    match answers pos with
    | some b => if limit ≤ top ∧ b.length ≤ limit then .ok b else read limit pos
    | none => read limit pos

/-- **Workers do not change the result.** They read behind positions with a mark, before
    anyone knows the limit or whether a block starts there. `answers` holds any part of
    what they found. The front returns the serial blocks or the serial fault. -/
theorem blocks_ahead (fair : Fair read top) (answers : Nat → Option (Block T))
    (honest : ∀ pos b, field input pos 48 = some blockMark →
      answers (pos+48) = some b → read top (pos+48) = .ok b) :
    blocks input multi (ahead answers top read) room = blocks input multi read room := by
  refine blocks_marked fun limit pos mark => ?_
  unfold ahead
  cases got : answers (pos+48) with
  | none => rfl
  | some b =>
    simp only
    split
    next ok => exact (fair limit ok.1 _ b (honest pos b mark got) ok.2).symm
    next => rfl

/-! ## The front does not look at the bytes -/

/-- The same block with something else in place of its bytes. -/
def Block.map (f : T → U) (b : Block T) : Block U :=
  ⟨f b.piece,b.length,b.size,b.whole,b.stored,b.actual,b.next⟩

/-- The same reader with something else in place of the bytes. -/
def Reader.map (f : T → U) (read : Reader T) : Reader U :=
  fun limit pos => (read limit pos).map (Block.map f)

theorem turn_map (f : T → U) (room : Option Nat) (limit sum pos : Nat) :
    turn input multi (Reader.map f read) room limit sum pos =
      match turn input multi read room limit sum pos with
      | .stop e => .stop e
      | .take b => .take (b.map f)
      | .restart limit pos => .restart limit pos := by
  unfold turn
  cases field input pos 48 with
  | none => rfl
  | some m =>
    simp only
    split
    · unfold Reader.map
      cases read limit (pos+48) with
      | error e => rfl
      | ok b =>
        have : check room (b.map f) = check room b := rfl
        simp only [Except.map,this]
        cases check room b <;> rfl
    · repeat' split
      all_goals first | rfl | simp_all

/-- **The serial part works on seven numbers per block.** Replacing the bytes of every
    block by anything else, for example by nothing, replaces them in the result. -/
theorem blocks_map (f : T → U) :
    blocks input multi (Reader.map f read) room =
      (blocks input multi read room).map (List.map (Block.map f)) := by
  have go (room : Option Nat) (limit sum pos : Nat) :
      walk input multi (Reader.map f read) room limit sum pos =
        (walk input multi read room limit sum pos).map (List.map (Block.map f)) := by
    induction room, limit, sum, pos using walk.induct (input := input) (multi := multi)
        (read := read) with
    | case1 room limit sum pos found =>
      rw [walk,turn_map,found,walk,found]
      rfl
    | case2 room limit sum pos e found =>
      rw [walk,turn_map,found,walk,found]
      rfl
    | case3 room limit sum pos b found ok ih =>
      rw [walk,turn_map,found,walk,found]
      have next : (b.map f).next = b.next := rfl
      have size : (b.map f).size = b.size := rfl
      have stored : (b.map f).stored = b.stored := rfl
      simp only [next,size,stored,ok,and_self,↓reduceDIte,ih]
      cases walk input multi read (room.map (·-b.size)) limit (merge sum b.stored) b.next <;> rfl
    | case4 room limit sum pos b found bad =>
      rw [walk,turn_map,found,walk,found]
      have next : (b.map f).next = b.next := rfl
      simp only [next,bad,↓reduceDIte]
      rfl
    | case5 room limit sum pos later next found ok ih =>
      rw [walk,turn_map,found,walk,found]
      simp only [ok,and_self,↓reduceDIte,ih]
    | case6 room limit sum pos later next found bad =>
      rw [walk,turn_map,found,walk,found]
      simp only [bad,↓reduceDIte]
      rfl
  unfold blocks
  split
  · rfl
  · exact go ..

/-! ## The output -/

/-- Bytes of output of some blocks. -/
def sizes (bs : List (Block T)) : Nat := (bs.map Block.size).sum

/-- A limit only refuses blocks that are longer than the rest of it. -/
theorem turn_room (fine : ∀ e, turn input multi read none limit sum pos ≠ .stop (some e))
    (c : Nat) : turn input multi read (some c) limit sum pos =
      match turn input multi read none limit sum pos with
      | .take b => if c < b.size then .stop (some .output) else .take b
      | t => t := by
  unfold turn at fine ⊢
  cases found : field input pos 48 with
  | none => rfl
  | some m =>
    rw [found] at fine
    by_cases mark : m = blockMark
    · simp only [mark,↓reduceIte] at fine ⊢
      cases got : read limit (pos+48) with
      | error e => rfl
      | ok b =>
        rw [got] at fine
        simp only at fine ⊢
        cases verdict : check none b with
        | error e =>
          rw [verdict] at fine
          exact absurd rfl (fine e)
        | ok _ =>
          simp only
          unfold check at verdict ⊢
          simp only [Option.any_none,Bool.false_eq_true,↓reduceIte,Option.any_some,
            decide_eq_true_eq] at verdict ⊢
          by_cases more : c < b.size
          · simp only [more,↓reduceIte]
          · simp only [more,↓reduceIte,verdict]
    · simp only [mark,↓reduceIte]
      repeat' split
      all_goals first | rfl | simp_all

/-- **The output limit refuses exactly the files that are too long.** A block that would
    exceed it is refused as a whole. -/
theorem blocks_limit {bs : List (Block T)} (ok : blocks input multi read none = .ok bs) (c : Nat) :
    blocks input multi read (some c) =
      if sizes bs ≤ c then .ok bs else .error .output := by
  have go (limit sum pos : Nat) (c : Nat) (bs : List (Block T))
      (ok : walk input multi read none limit sum pos = .ok bs) :
      walk input multi read (some c) limit sum pos =
        if sizes bs ≤ c then .ok bs else .error .output := by
    generalize none_ : (none : Option Nat) = room at ok
    have fine : ∀ e, turn input multi read none limit sum pos ≠ .stop (some e) := by
      intro e stop
      rw [walk,← none_,stop] at ok
      contradiction
    induction room, limit, sum, pos using walk.induct (input := input) (multi := multi)
        (read := read) generalizing c bs with
    | case1 room limit sum pos found =>
      subst none_
      rw [walk,found] at ok
      cases ok
      rw [walk,turn_room fine,found]
      simp [sizes]
    | case2 room limit sum pos e found =>
      subst none_
      exact absurd found (fine e)
    | case3 room limit sum pos b found inside ih =>
      subst none_
      rw [walk,found] at ok
      simp only [inside,and_self,↓reduceDIte,Option.map_none] at ok ih
      rw [walk,turn_room fine,found]
      cases later : walk input multi read none limit (merge sum b.stored) b.next with
      | error e => rw [later] at ok;contradiction
      | ok cs =>
        rw [later] at ok
        cases ok
        have cost : sizes (b::cs) = b.size+sizes cs := rfl
        by_cases more : c < b.size
        · simp only [more,↓reduceIte]
          rw [ite_eq_right (by omega)]
        · simp only [more,↓reduceIte,inside,and_self,↓reduceDIte,Option.map_some]
          have open_ : ∀ e, turn input multi read none limit (merge sum b.stored) b.next ≠
              .stop (some e) := by
            intro e stop
            rw [walk,stop] at later
            contradiction
          rw [ih (c-b.size) cs trivial later open_]
          by_cases fits : sizes cs ≤ c-b.size
          · rw [ite_eq_left fits,ite_eq_left (by omega)]
            rfl
          · rw [ite_eq_right fits,ite_eq_right (by omega)]
            rfl
    | case4 room limit sum pos b found bad =>
      subst none_
      rw [walk,found] at ok
      simp only [bad,↓reduceDIte] at ok
      contradiction
    | case5 room limit sum pos later next found inside ih =>
      subst none_
      rw [walk,found] at ok
      simp only [inside,and_self,↓reduceDIte] at ok
      rw [walk,turn_room fine,found]
      simp only [inside,and_self,↓reduceDIte]
      refine ih c bs rfl ok fun e stop => ?_
      rw [walk,stop] at ok
      contradiction
    | case6 room limit sum pos later next found bad =>
      subst none_
      rw [walk,found] at ok
      simp only [bad,↓reduceDIte] at ok
      contradiction
  unfold blocks at ok ⊢
  split at ok
  · contradiction
  next limit eq => exact go _ _ _ _ _ ok

/-- The serial decoder. -/
def decode (input : ByteArray) (multi : Bool) (read : Reader (List UInt8)) (room : Option Nat) :
    Except Fault (List UInt8) :=
  (blocks input multi read room).map fun bs => (bs.map Block.piece).flatten

/-- **Many workers write the serial output.** The front accepts blocks, partly from
    answers. Every piece goes to the sum of the sizes in front of it, in any order. -/
theorem decode_workers {read : Reader (List UInt8)} (fair : Fair read top)
    (answers : Nat → Option (Block (List UInt8)))
    (honest : ∀ pos b, field input pos 48 = some blockMark →
      answers (pos+48) = some b → read top (pos+48) = .ok b)
    {bs : List (Block (List UInt8))}
    (got : blocks input multi (ahead answers top read) room = .ok bs)
    {jobs : List (Nat × (List UInt8))} (perm : jobs.Perm (Wire.starts 0 (bs.map Block.piece)))
    {buffer : List UInt8} (size : buffer.length = (bs.map Block.piece).flatten.length) :
    decode input multi read room = .ok (Wire.placeAll buffer jobs) := by
  rw [blocks_ahead fair answers honest] at got
  rw [decode,got,Wire.place_exact perm size]
  rfl

end RCompress.Bzip2
