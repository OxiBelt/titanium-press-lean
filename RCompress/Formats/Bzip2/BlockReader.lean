import RCompress.Formats.Bzip2.RunTokens
import RCompress.Formats.Bzip2.Stream
import RCompress.Algorithms.MarkedWalk

/-!
A reader of one bzip2 block.

It is a direct transcription of the format: the bytes in use, two to six Huffman
codes, a selector for every 50 symbols, runs of the front byte as numbers with the
digits 1 and 2, a move-to-front list, the sorted rows and the runs of the first step.
It is written for small inputs and for proofs.

The size that a stream allows is used in one loop only. The module proves that a reader
with a larger one finds the same block, so that a worker does not have to know it.
-/
namespace RCompress.Bzip2

/-- The symbols that share one selector. -/
def groupSize : Nat := 50

/-- The longest code. -/
def longest : Nat := 20

/-- The selectors that a block can use. More of them may be present. -/
def mostSelectors : Nat := 18002

/-- The largest block, before the first step is undone. -/
def largest : Nat := 900000

def need (input : ByteArray) (pos n : Nat) : Except Fault Nat :=
  match field input pos n with
  | none => .error .truncated
  | some v => .ok v

/-! ## The front of a block -/

/-- The bytes in use: 16 bits for the ranges, 16 bits for every range in use. -/
def bytesUsed (input : ByteArray) (pos : Nat) : Except Fault (List UInt8 × Nat) := do
  let ranges ← need input pos 16
  (List.range 16).foldlM (init := ([],pos+16)) fun (found,pos) high => do
    if ranges.testBit (15-high) then
      let present ← need input pos 16
      let more := (List.range 16).filter fun low => present.testBit (15-low)
      return (found++more.map fun low => UInt8.ofNat (16*high+low),pos+16)
    else return (found,pos)

/-- Take element i to the front. -/
def pick {T : Type} (i : Nat) (xs : List T) : Option (T × List T) :=
  xs[i]?.map fun x => (x,x::(xs.take i++xs.drop (i+1)))

/-- Ones in front of a zero, fewer than `bound`. -/
def ones (input : ByteArray) (bound : Nat) (pos : Nat) : Nat → Except Fault (Nat × Nat)
  | 0 => .error .selector
  | left+1 => do
    let one ← need input pos 1
    if one = 0 then return (bound-(left+1),pos+1)
    else ones input bound (pos+1) left

def selectorList (input : ByteArray) (tables count pos : Nat) : Except Fault (List Nat × Nat) := do
  let start : List Nat × List Nat × Nat := (List.range tables,[],pos)
  let (_,chosen,pos) ← (List.range count).foldlM (init := start) fun (order,chosen,pos) _ => do
    let (i,pos) ← ones input tables pos tables
    match pick i order with
    | none => throw .selector
    | some (t,order) => return (order,t::chosen,pos)
  return (chosen.reverse,pos)

/-- One code length as steps from the one in front of it. -/
def codeLength (input : ByteArray) : Nat → Nat → Nat → Except Fault (Nat × Nat)
  | 0, _, _ => .error .truncated
  | fuel+1, now, pos => do
    if now < 1 || longest < now then throw .codeLength
    if (← need input pos 1) = 0 then return (now,pos+1)
    if (← need input (pos+1) 1) = 0 then codeLength input fuel (now+1) (pos+2)
    else codeLength input fuel (now-1) (pos+2)

/-- The code lengths of one table. -/
def codeLengths (input : ByteArray) (count pos : Nat) : Except Fault (List Nat × Nat) := do
  let first ← need input pos 5
  let start : List Nat × Nat × Nat := ([],first,pos+5)
  let (lengths,_,pos) ← (List.range count).foldlM (init := start) fun (lengths,now,pos) _ => do
    let (now,pos) ← codeLength input (8*input.size) now pos
    return (now::lengths,now,pos)
  return (lengths.reverse,pos)

/-! ## Symbols -/

/-- The symbols of a code in the order of their code words, and how many have each length. -/
structure Code where
  symbols : List Nat
  counts : List Nat
  deriving Repr

def Code.make (lengths : List Nat) : Code where
  symbols := (List.range (longest+1)).flatMap fun l =>
    if l = 0 then [] else (List.range lengths.length).filter fun s => lengths[s]? = some l
  counts := (List.range (longest+1)).map fun l => if l = 0 then 0 else lengths.count l

/-- There are more code words than fit. -/
def Code.overfull (c : Code) : Bool :=
  2^longest < (c.counts.zipIdx.map fun (n,l) => n*2^(longest-l)).sum

/-- Read a code word bit by bit. `word` is what has been read, `first` the first word of
    this length and `index` the number of the symbol that has it. -/
def Code.read (c : Code) (input : ByteArray) (pos : Nat) :
    List Nat → Nat → Nat → Nat → Except Fault (Nat × Nat)
  | [], _, _, _ => .error .code
  | n::rest, word, first, index => do
    if word < first+n then
      match c.symbols[index+(word-first)]? with
      | none => throw .code
      | some s => return (s,pos)
    let b ← need input pos 1
    c.read input (pos+1) rest (2*word+b) (2*(first+n)) (index+n)

/-- Where the reader of the symbols stands. -/
structure Cursor where
  /-- The selectors of the later groups. -/
  later : List Nat
  code : Code
  /-- Symbols left in this group. -/
  left : Nat
  pos : Nat

/-- The next symbol. -/
def nextSymbol (input : ByteArray) (codes : List Code) (c : Cursor) :
    Except Fault (Nat × Cursor) := do
  let c ← if c.left = 0 then
      match c.later with
      | [] => throw .selector
      | t::later => match codes[t]? with
        | none => throw .selector
        | some code => if code.overfull then throw .overfull else pure ⟨later,code,groupSize,c.pos⟩
    else pure c
  let (s,pos) ← c.code.read input c.pos c.code.counts 0 0 0
  return (s,{c with left := c.left-1,pos})

/-- The last column of the sorted rows. `order` is the move-to-front list. A run of the
    front byte is a number with the digits 1 and 2, `run` its value so far and `unit` the
    value of its next digit. `out` is the column in reverse. -/
def column {S : Type} (symbol : S → Except Fault (Nat × S)) (last limit : Nat) :
    Nat → S → List UInt8 → Nat → Nat → List UInt8 → Except Fault (List UInt8 × S)
  | 0, _, _, _, _, _ => .error .truncated
  | fuel+1, s, order, run, unit, out =>
    match symbol s with
    | .error e => .error e
    | .ok (v,s) =>
      if v < 2 then
        if limit < out.length+(run+(v+1)*unit) then .error .long
        else column symbol last limit fuel s order (run+(v+1)*unit) (2*unit) out
      else if v = last then .ok ((List.replicate run (order.headD 0)++out).reverse,s)
      else match pick (v-1) order with
        | none => .error .code
        | some (b,next) =>
          if limit < out.length+run+1 then .error .long
          else column symbol last limit fuel s next 0 1
            (b::(List.replicate run (order.headD 0)++out))

/-! ## Rows -/

/-- Rows by their first byte. Entry j is the row whose last byte is the first byte of
    row j. -/
def rowOrder (last : List UInt8) : List Nat :=
  (List.range 256).flatMap fun c =>
    (List.range last.length).filter fun i => last[i]? = some (UInt8.ofNat c)

/-- The text of a block from the last column of its sorted rows. -/
def unsort (last : List UInt8) (origin : Nat) : List UInt8 :=
  let next := (rowOrder last).toArray
  let bytes := last.toArray
  MarkedWalk.serial (fun r => next[r]?.getD 0) (fun r => bytes[next[r]?.getD 0]?.getD 0)
    last.length origin

/-- Undo the first step also if a count is missing at the end. -/
def expandAll : List UInt8 → List UInt8 × Bool
  | a::b::c::d::rest =>
    if b = a ∧ c = a ∧ d = a then
      match rest with
      | [] => ([a,a,a,a],false)
      | n::more => (List.replicate (n.toNat+4) a++(expandAll more).1,(expandAll more).2)
    else (a::(expandAll (b::c::d::rest)).1,(expandAll (b::c::d::rest)).2)
  | xs => (xs,true)
termination_by xs => xs.length

/-- Positions whose last bit is changed in a block that is marked as random. The numbers
    in `gaps` are part of the format. The bytes in front of the last one of every gap
    are changed. -/
def flips (gaps : List Nat) (n : Nat) : List Nat :=
  let rounds := if gaps.sum = 0 then 0 else n/gaps.sum+1
  ((List.replicate rounds gaps).flatten.foldl (fun (at_,out) g => (at_+g,(at_+g-2)::out)) (0,[])).2

def unmask (gaps : List Nat) (xs : List UInt8) : List UInt8 :=
  let at_ := flips gaps xs.length
  xs.mapIdx fun i x => if i ∈ at_ then x^^^1 else x

/-- The checksum of a block: polynomial 0x04c11db7, the first bit of a byte is the most
    significant one. -/
def checksum (xs : List UInt8) : Nat :=
  (xs.foldl (fun (c : BitVec 32) x =>
    (List.range 8).foldl (fun c _ => (c <<< 1) ^^^ if c.msb then 0x04c11db7#32 else 0#32)
      (c ^^^ (BitVec.ofNat 32 x.toNat <<< 24))) 0xffffffff#32 ^^^ 0xffffffff#32).toNat

/-! ## The block -/

/-- What stands in front of the symbols. -/
structure Front where
  stored : Nat
  random : Nat
  origin : Nat
  bytes : List UInt8
  codes : List Code
  selectors : List Nat
  pos : Nat

def readFront (input : ByteArray) (pos : Nat) : Except Fault Front := do
  let stored ← need input pos 32
  let random ← need input (pos+32) 1
  let origin ← need input (pos+33) 24
  let (bytes,pos) ← bytesUsed input (pos+57)
  if bytes.isEmpty then throw .symbols
  let tables ← need input pos 3
  let count ← need input (pos+3) 15
  if tables < 2 || 6 < tables then throw .tables
  if count = 0 then throw .selector
  let (selectors,pos) ← selectorList input tables count (pos+18)
  let start : List Code × Nat := ([],pos)
  let (codes,pos) ← (List.range tables).foldlM (init := start) fun (codes,pos) _ => do
    let (lengths,pos) ← codeLengths input (bytes.length+2) pos
    return (codes++[Code.make lengths],pos)
  return ⟨stored,random,origin,bytes,codes,selectors.take mostSelectors,pos⟩

/-- What the column gives, together with what stands in front of it. -/
def finish (gaps : List Nat) (f : Front) (last : List UInt8) (next : Nat) :
    Except Fault (Block (List UInt8)) :=
  if last.length ≤ f.origin then .error .origin
  else
    let sorted := unsort last f.origin
    let text := if f.random = 0 then sorted else unmask gaps sorted
    let out := expandAll text
    .ok ⟨out.1,last.length,out.1.length,out.2,f.stored,checksum out.1,next⟩

/-- Read the block behind a mark. -/
def readBlock (gaps : List Nat) (input : ByteArray) : Reader (List UInt8) := fun limit pos =>
  match readFront input pos with
  | .error e => .error e
  | .ok f =>
    match column (nextSymbol input f.codes) (f.bytes.length+1) limit (8*input.size+1)
        ⟨f.selectors,⟨[],[]⟩,0,f.pos⟩ f.bytes 0 1 [] with
    | .error e => .error e
    | .ok (last,c) => finish gaps f last c.pos

/-! ## Any limit will do -/

section Limit
variable {S : Type} {symbol : S → Except Fault (Nat × S)} {last limit top fuel : Nat}
  {s t : S} {order out text : List UInt8} {run unit : Nat}

/-- The column only grows. -/
theorem column_grows (got : column symbol last limit fuel s order run unit out = .ok (text,t)) :
    out.length+run ≤ text.length := by
  induction fuel generalizing s order run unit out with
  | zero => contradiction
  | succ fuel ih =>
    rw [column] at got
    split at got
    · contradiction
    · split at got
      · split at got
        · contradiction
        · have := ih got
          omega
      · split at got
        · cases got
          simp [Nat.add_comm]
        · split at got
          · contradiction
          · split at got
            · contradiction
            · have := ih got
              simp at this
              omega

/-- **A larger limit finds the same column.** -/
theorem column_fair (got : column symbol last top fuel s order run unit out = .ok (text,t))
    (fits : text.length ≤ limit) :
    column symbol last limit fuel s order run unit out = .ok (text,t) := by
  induction fuel generalizing s order run unit out with
  | zero => contradiction
  | succ fuel ih =>
    rw [column] at got ⊢
    split at got
    · contradiction
    next v s' _ =>
      split at got
      next digit =>
        split at got
        · contradiction
        · have := column_grows got
          simp only [digit,↓reduceIte]
          rw [ite_eq_right (by omega)]
          exact ih got
      next value =>
        simp only [value,↓reduceIte]
        split at got
        next done =>
          simp only [done,↓reduceIte]
          exact got
        next more =>
          simp only [more,↓reduceIte]
          split at got
          · contradiction
          next b next _ =>
            split at got
            · contradiction
            · have := column_grows got
              simp at this
              rw [ite_eq_right (by omega)]
              exact ih got

end Limit

/-- **The reader of blocks is fair.** A worker may use the largest limit of the format. -/
theorem readBlock_fair (gaps : List Nat) (input : ByteArray) :
    Fair (readBlock gaps input) largest := by
  intro limit _ pos b got fits
  unfold readBlock at got ⊢
  split at got
  · contradiction
  next f _ =>
    split at got
    · contradiction
    next last c col =>
      have length : b.length = last.length := by
        unfold finish at got
        split at got
        · contradiction
        · cases got
          rfl
      rw [column_fair col (by omega)]
      exact got

end RCompress.Bzip2
