import Checks.ParallelDecoding

/-! Runs, reports, sorted rows, marked walks, joined blocks and damaged bzip2 files. -/

namespace Checks.ParallelBzip2
open RCompress Bzip2
open ParallelDecoding (roll simulate lawful rightTree)

/-- All strings of a length over the first k byte values. -/
def strings (k : Nat) : Nat → List (List UInt8)
  | 0 => [[]]
  | n+1 => (strings k n).flatMap fun xs => (List.range k).map fun c => UInt8.ofNat c::xs

/-- The balanced tree and the two trees that hang to one side. -/
def trees {M : Type} (e : M) : List M → List (TreeScan.Bracket M)
  | [] => [.leaf e]
  | a::as => [TreeScan.balance a as,rightTree a as,
      as.foldl (fun t b => .node t (.leaf b)) (.leaf a)]

/-! ## The first step -/

/-- The first step as a program on arrays. It shares no definition with the model. -/
def shorten (xs : Array UInt8) : Array UInt8 := Id.run do
  let mut out := #[]
  let mut i := 0
  while i < xs.size do
    let mut n := 1
    while i+n < xs.size && n < 255 && xs[i+n]! == xs[i]! do n := n+1
    for _ in [:min n 4] do out := out.push xs[i]!
    if 4 ≤ n then out := out.push (UInt8.ofNat (n-4))
    i := i+n
  return out

/-- Runs of random lengths over three letters. -/
def mixed (seed : Nat) : List UInt8 :=
  (List.range 160).flatMap fun k =>
    let r := roll (roll (seed*1009+k))/65536
    List.replicate ([1,1,2,3,4,5,255,256,300][r%9]!) (UInt8.ofNat (r/9%3))

/-- Short strings and strings with runs around the lengths where the text changes. -/
def inputs : List (List UInt8) :=
  let lengths := [1,3,4,5,254,255,256,258,259,260,510,511,514]
  (List.range 9).flatMap (strings 2) ++ (List.range 12).map mixed ++
    lengths.flatMap fun a => lengths.flatMap fun b =>
      [List.replicate a 7++List.replicate b 0,
        List.replicate a 1++List.replicate ((a+b)%6) 0++List.replicate b 1]

instance : Inhabited Part := ⟨.empty⟩

/-- Read on from a state until a token starts at `hi` or behind it. -/
def readTo (hi : Nat) (s : Option Token) : List UInt8 → List UInt8
  | [] => []
  | b::rest => if hi ≤ front s then [] else b::readTo hi (step s b) rest

/-- The encoder, its blocks and the workers that start in the middle. -/
def runs : IO (Nat × Nat × Nat) := do
  let mut blocks := 0
  let mut crossing := 0
  let xss := inputs
  for xs in xss do
    let ts := tokens xs
    let n := xs.length
    verify "text" (text ts == (shorten xs.toArray).toList)
    verify "runs come back" (expand (text ts) == some xs && expandAll (text ts) == (xs,true))
    let mut offset := 0
    for t in ts do
      verify "offsets" (t.offset == offset)
      offset := offset+t.spell.length
    -- The report of the input in front of every place.
    let mut reports := #[Part.empty]
    for b in xs do reports := reports.push (reports.back!.join (.one b 1))
    let whole := part xs
    verify "report of the whole" (whole == reports.back!)
    let sizes := if n < 9 then [1,2,3,5,7] else [100,255,256,511]
    for M in sizes do
      let K := front whole.enter/M+1
      let bs := (List.range K).map fun k => block (k*M) ((k+1)*M) ts
      verify "blocks" (bs.flatten == ts)
      verify "size of a block" (bs.all fun b => (text b).length ≤ M+4)
      verify "a block decodes alone" (bs.all fun b => expand (text b) == some (Bzip2.bytes b))
      let mut last := 0
      for (b,k) in bs.zipIdx do
        -- The latest place that the reports in front of it allow, and one before it.
        while last < n && front reports[last+1]!.enter ≤ k*M do last := last+1
        for i in [last,last/2] do
          let s := reports[i]!.enter
          verify "a worker finds the serial block"
            (block (k*M) ((k+1)*M) (resume s (readTo ((k+1)*M) s (xs.drop i))) == b)
          if 0 < i && i < n && xs[i-1]! == xs[i]! then crossing := crossing+1
        blocks := blocks+1
    -- Reports of three parts in every tree.
    let cuts := if n < 9 then List.range (n+1) else [1,4,n/3,min 255 n,n-1]
    for i in cuts do
      verify "state" (reports[i]!.enter == state (xs.take i))
      for j in cuts do
        let parts := [xs.take i,(xs.drop i).take (j-i),xs.drop (max i j)]
        verify "reports" ((trees Part.empty (parts.map part)).all (·.fold Part.join == whole))
  -- Four equal bytes at the end lack their count.
  for m in [:600] do
    let xs := (List.range m).map fun i => UInt8.ofNat (i*i/7%2)
    let (out,ok) := expandAll xs
    verify "a missing count" (expand xs == if ok then some out else none)
  return (xss.length,blocks,crossing)

/-! ## Rows -/

/-- Every order of a list. -/
def orders {T : Type} : List T → List (List T)
  | [] => [[]]
  | x::xs => (orders xs).flatMap fun ys =>
      (List.range (ys.length+1)).map fun i => ys.take i++x::ys.drop i

/-- All permutations of a few rows with all marks. -/
def walks : IO (Nat × Nat) := do
  let mut count := 0
  let mut short := 0
  for n in [1,2,3,4,5,6] do
    for order in orders (List.range n) do
      let next (r : Nat) : Nat := order[r]!
      for origin in if n < 6 then List.range n else [0,3] do
        let serial := MarkedWalk.serial next id n origin
        if !serial.Nodup then short := short+1
        for mask in [:2^n] do
          if mask.testBit origin then
            let mark (r : Nat) : Bool := mask.testBit r
            verify "chains" (MarkedWalk.turns n
              (MarkedWalk.join next id mark n origin n origin) == serial)
            let seen := ((List.range n).filter mark).flatMap (MarkedWalk.visits next mark n)
            verify "one visit for a row" (decide seen.Nodup)
            count := count+1
  return (count,short)

/-- Back from the sorted rows by counting. It shares no definition with the reader. -/
def countBack (last : Array UInt8) (origin : Nat) : List UInt8 := Id.run do
  let mut first := Array.replicate 257 0
  for b in last do first := first.modify (b.toNat+1) (·+1)
  for c in [:256] do first := first.modify (c+1) (·+first[c]!)
  let mut link := Array.replicate last.size 0
  for i in [:last.size] do
    let b := last[i]!.toNat
    link := link.set! first[b]! i
    first := first.modify b (·+1)
  let mut out := #[]
  let mut r := origin
  for _ in [:last.size] do
    r := link[r]!
    out := out.push last[r]!
  return out.toList

/-- Sorted rotations with the ties in two orders, and columns that nobody has sorted. -/
def rows : IO (Nat × Nat × Nat) := do
  let mut texts := 0
  let mut ties := 0
  let mut columns := 0
  for x in (List.range 9).flatMap (strings 2) ++ (List.range 6).flatMap (strings 3) do
    let n := x.length
    let le (i j : Nat) : Bool := decide (rotation x i ≤ rotation x j)
    let up := (List.range n).mergeSort le
    let down := (List.range n).reverse.mergeSort le
    verify "one column" (lastColumn x up == lastColumn x down)
    texts := texts+1
    if up != down then ties := ties+1
    for order in [up,down] do
      let last := lastColumn x order
      for o in [:n] do
        if rotation x order[o]! == x then
          verify "a text comes back" (unsort last o == x && countBack last.toArray o == x)
  for last in (List.range 6).flatMap (strings 3) do
    let n := last.length
    let order := (rowOrder last).toArray
    let bytes := last.toArray
    let next (r : Nat) : Nat := order[r]!
    let byte (r : Nat) : UInt8 := bytes[order[r]!]!
    for o in [:n] do
      let serial := unsort last o
      verify "any column" (serial == countBack bytes o)
      for mask in [:2^n] do
        if mask.testBit o then
          verify "chains of any column" (MarkedWalk.turns n
            (MarkedWalk.join next byte (fun r => mask.testBit r) n o n o) == serial)
      columns := columns+1
  return (texts,ties,columns)

/-! ## Joined blocks -/

/-- Fragments of any length in any order, and checksums in any tree. -/
def joins : IO Nat := do
  let mut count := 0
  for seed in [:40] do
    let size (k : Nat) : Nat := [0,1,7,8,9,15,48,80][(roll (seed*31+k))/65536%8]!
    let fragments : List Wire.Bits := (List.range 4).map fun k =>
      (List.range (size k)).map fun i => (roll (seed+97*k+i))/1024%2 == 0
    let whole := packHigh fragments.flatten
    verify "a buffer holds its block" (fragments.all fun bs =>
      (unpackHigh (packHigh bs)).take bs.length == bs)
    for jobs in orders (Wire.offsets 0 fragments) do
      verify "fragments in any order"
        ((jobs.map fun x => embedHigh x.1 x.2).foldl Wire.orBytes [] == whole)
      count := count+1
    let sums := (List.range (seed%7)).map fun k => BitVec.ofNat 32 (roll (roll (seed*41+k))*3)
    verify "checksums in any tree" ((trees ⟨0,0#32⟩ (sums.map (⟨1,·⟩))).all fun t =>
      (t.fold Bzip2.Sum.join).word == streamSum sums &&
        (streamSum sums).toNat == (sums.map BitVec.toNat).foldl merge 0)
    verify "one rotation" (spin seed 0x9e3779b9#32 == (0x9e3779b9#32).rotateLeft (seed%32))
  return count

/-! ## Files -/

/-- Files from the reference program with the texts that they hold. -/
def files : List (String × List UInt8) := [
  ("with many workers",[66,90,104,57,49,65,89,38,83,89,30,127,4,138,0,0,7,17,128,64,0,34,107,156,
    160,32,0,34,154,98,122,77,60,132,0,0,116,1,68,83,155,159,160,176,93,201,20,225,66,64,121,252,
    18,40]),
  ("aaaabbbbbbbbbbbbbccc",[66,90,104,57,49,65,89,38,83,89,82,17,110,109,0,0,2,193,0,64,32,56,0,32,
    0,48,205,0,198,129,99,195,162,220,93,201,20,225,66,65,72,69,185,180]),
  ("abababababababababababab",[66,90,104,57,49,65,89,38,83,89,224,150,10,158,0,0,5,129,0,48,0,32,
    0,32,169,160,130,52,110,46,228,138,112,161,33,193,44,21,60]),
  ("",[66,90,104,57,23,114,69,56,80,144,0,0,0,0]),
  ("a",[66,90,104,57,49,65,89,38,83,89,25,147,155,107,0,0,0,1,0,32,0,32,0,33,24,70,130,238,72,167,
    10,18,3,50,115,109,96])]

/-- A file whose block has no six ones in a row. -/
def quiet : List UInt8 := [66,90,104,57,49,65,89,38,83,89,240,90,50,47,0,0,2,17,128,64,0,35,4,28,0,
  32,0,34,26,104,218,132,48,35,24,46,169,52,241,119,36,83,133,9,15,5,163,34,240]

def bytesOf (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

def read (xs : List UInt8) : Reader (List UInt8) := readBlock [] (bytesOf xs)

/-- The bits of the only block of a file with its mark, and its checksum. -/
def blockOf (xs : List UInt8) : IO (Wire.Bits × Nat) := do
  let .ok [b] := blocks (bytesOf xs) false (read xs) none | throw <| IO.userError "one block"
  return (((unpackHigh xs).take b.next).drop 32,b.stored)

/-- Blocks as one stream. Their buffers are combined in reverse order. -/
def stream (level : Nat) (parts : List (Wire.Bits × Nat)) : List UInt8 :=
  let fragments := [fileHeader level]++parts.map Prod.fst++
    [trailer ((parts.map Prod.snd).foldl merge 0)]
  ((Wire.offsets 0 fragments).reverse.map fun x => embedHigh x.1 x.2).foldl Wire.orBytes []

/-- Hide some bits in a block. Six tables allow selectors with up to five ones, and a
    block may hold more selectors than it uses. -/
def hide (xs : List UInt8) (inner : Wire.Bits) : Except Fault (Wire.Bits × Nat) := do
  let input := bytesOf xs
  let all := unpackHigh xs
  let (used,a) ← bytesUsed input (80+57)
  let tables ← need input a 3
  let count ← need input (a+3) 15
  let (_,b) ← selectorList input tables count (a+18)
  let mut c := b
  let mut last := b
  for _ in [:tables] do
    last := c
    c := (← codeLengths input (used.length+2) c).2
  let some block := (blocks input false (read xs) none).toOption.bind (·.head?) | throw .count
  let more := inner++[false]
  return ((all.take a).drop 32 ++ digits 3 6 ++
    digits 15 (count+more.countP (!·)) ++ (all.take b).drop (a+18) ++ more ++
    (all.take c).drop b ++ (List.replicate (6-tables) ((all.take c).drop last)).flatten ++
    (all.take block.next).drop c,block.stored)

/-- What workers find that start behind every mark. -/
def search (xs : List UInt8) : List (Nat × Option (Block (List UInt8))) :=
  (marks (bytesOf xs)).map fun i => (i+48,(read xs largest (i+48)).toOption)

/-- Some answers of workers, and nonsense at every position that has no mark in front. -/
def pool (found : List (Nat × Option (Block (List UInt8)))) (keep : Nat → Bool) (pos : Nat) :
    Option (Block (List UInt8)) :=
  match found.zipIdx.find? fun x => x.1.1 == pos with
  | some ((_,b),k) => if keep k then b else none
  | none => some ⟨[1,2,3],3,3,true,0,0,pos+1⟩

structure Tally where
  reads : Nat := 0
  refused : Nat := 0
  marks : Nat := 0
  chance : Nat := 0

/-- The walk with all answers against the serial one, and whether the file is refused. -/
def same (xs : List UInt8) (multi : Bool) : Bool × Bool :=
  let input := bytesOf xs
  let serial := decode input multi (read xs) none
  let found := search xs
  (serial == decode input multi (ahead (pool found fun _ => true) largest (read xs)) none,
    serial.toOption.isNone)

/-- Whole, damaged, shortened and extended files. -/
def archives : IO Tally := do
  let mut tally : Tally := {}
  for (words,xs) in files do
    verify "a file of the reference program"
      (decode (bytesOf xs) false (read xs) none == .ok words.toUTF8.toList)
  let parts ← files.filterMapM fun (words,xs) =>
    if words.isEmpty then return none else return some (← blockOf xs)
  let some plain := files.head? | throw <| IO.userError "files"
  let bait ← blockOf quiet
  let trap ← match hide plain.2 bait.1 with
    | .ok t => pure t
    | .error _ => throw <| IO.userError "hide"
  let text := (files.map fun x => x.1.toUTF8.toList).flatten
  let one := stream 9 parts
  let two := stream 1 (trap::parts.drop 1)
  verify "joined blocks" (decode (bytesOf one) false (read one) none == .ok text)
  verify "a hidden block changes nothing" (decode (bytesOf two) false (read two) none == .ok text)
  let hidden := search two
  verify "a worker reads the hidden block" (hidden.length == parts.length+1 &&
    hidden.any fun x => x.2.any fun b => b.piece == "false start".toUTF8.toList &&
      b.stored == b.actual && b.whole)
  let long := one++stream 9 []++two
  let input := bytesOf long
  let some serial := (blocks input true (read long) none).toOption
    | throw <| IO.userError "three streams"
  let found := search long
  tally := {tally with marks := serial.length,chance := found.length-serial.length}
  verify "few marks" (45*found.length ≤ 8*long.length)
  -- The front needs no bytes.
  verify "a front without bytes"
    ((blocks input true (Reader.map (fun _ => ()) (read long)) none).toOption ==
      some (serial.map (Block.map fun _ => ())))
  -- Any set of answers, any limit of the output.
  let size := 2*text.length
  for room in [none,some size,some (size-1),some text.length,some 17,some 16,some 0] do
    for multi in [false,true] do
      let out := decode input multi (read long) room
      verify "output limit" (!multi || out.toOption ==
        if room.all (size ≤ ·) then some (text++text) else none)
      for mask in [0,1,2,5,85,170,341,511,2^found.length-1] do
        verify "any answers"
          (decode input multi (ahead (pool found mask.testBit) largest (read long)) room == out)
        tally := {tally with reads := tally.reads+1}
  -- Pieces are written in reverse order.
  verify "pieces in any order" (Wire.placeAll (List.replicate size 255)
    (Wire.starts 0 (serial.map Block.piece)).reverse == text++text)
  -- Cut files, changed bits and more bytes behind the stream.
  let mut damaged : List (List UInt8 × Bool) := []
  for i in [:two.length] do
    damaged := (two.take i,false)::(two.modify i fun b => b^^^UInt8.ofNat (2^((i*5)%8)),true)::
      (one++two.take (i+1),true)::damaged
  for tail in [[0],[66],[66,90,104,48],[1,2,3,4,5]] do
    damaged := (two++tail,true)::(two++tail,false)::damaged
  for (xs,multi) in damaged do
    let (ok,refused) := same xs multi
    verify "damaged file" ok
    tally := {tally with reads := tally.reads+1}
    if refused then tally := {tally with refused := tally.refused+1}
  return tally

/-! ## Written files -/

/-- Legal lengths for a few symbols: even ones, the largest ones and two chains. -/
def shapes (n : Nat) : List (List Nat) :=
  let chain := (List.range n).map fun i => min (i+1) (n-1)
  [List.replicate n 8,List.replicate n longest,chain,chain.reverse]

/-- Two to six tables in turn, and up to two groups that nothing uses. -/
def choice (x : List UInt8) (rows : List Nat) (origin seed : Nat) : Choice :=
  let size := (usedList (uses x)).length+2
  let tables := (List.range (2+seed%5)).map fun t => (shapes size)[(seed+t)%4]!
  let need := ((symbolsOf x rows).length+groupSize-1)/groupSize
  ⟨rows,origin,tables,(List.range (need+seed%3)).map fun g => (g+seed)%tables.length⟩

/-- Files with every row that holds a text, and with one block for a text. -/
def variety : List (List Ready) := Id.run do
  let mut out := []
  let mut seed := 0
  for x in (List.range 7).flatMap (strings 2)++(List.range 5).flatMap (strings 3)++
      [text (tokens (mixed 3))] do
    let n := x.length
    let le (i j : Nat) : Bool := decide (rotation x i ≤ rotation x j)
    let mut bs := []
    for rows in [(List.range n).mergeSort le,(List.range n).reverse.mergeSort le] do
      for o in [:n] do
        if rows[o]! = 0 || (n < 9 && rotation x rows[o]! == x) then
          for _ in [:2] do
            bs := (x,choice x rows o seed)::bs
            seed := seed+1
    if (expandAll x).2 && !bs.isEmpty then out := bs::out
  return out

/-- Inputs of the encoder with the sizes of its parts. -/
def sources : List (List UInt8 × List Nat) :=
  let lengths := [1,4,5,255,256,259,260,511]
  ((List.range 8).flatMap (strings 2)).map (·,[5,6,8])++
    (lengths.flatMap fun a => lengths.map fun b =>
      (List.replicate a 0++List.replicate b 255,[5,7]))++
    [(mixed 1,[60,600]),((List.range 400).map fun i => UInt8.ofNat (i*i+i/7),[90,2000])]

/-- Written files give their input back, to one reader and to many. -/
def written : IO (Nat × Nat) := do
  let mut blocks := 0
  let mut files := 0
  for bs in variety do
    let file := packHigh (fragments 1 bs).flatten
    verify "every choice comes back" (decode (bytesOf file) false (read file) none ==
      .ok (bs.flatMap fun b => (expandAll b.1).1))
    verify "workers read every choice" (same file false).1
    blocks := blocks+bs.length
  for (xs,sizes) in sources do
    for M in sizes do
      let file := encode 1 M xs
      verify "a file comes back" (decode (bytesOf file) false (read file) none == .ok xs)
      verify "workers read a file" (same file false).1
      files := files+1
  return (blocks,files)

/-! ## Sizes that no small file has -/

/-- A reader of invented blocks. Each block names its length, its size and what is wrong
    with it. -/
def invented (table : List (Nat × Block Nat)) : Reader Nat := fun limit pos =>
  match table.lookup pos with
  | none => .error .code
  | some b => if limit < b.length then .error .long else .ok b

/-- Every set of answers for streams whose blocks are partly too long for them. -/
def limits : IO (Nat × Nat) := do
  let mut count := 0
  let mut needed := 0
  for seed in [:24] do
    let blockAt (k pos : Nat) : Block Nat :=
      let r := roll (roll (seed*131+k))/4096
      let length := [5,100000,100001,200000,900000][if seed%3 = 0 then 0 else r%5]!
      let bad := seed%4 = 3 && r%7 = 0
      ⟨k,length,r%50,r%11 != 0 || !bad,r,if bad && r%2 = 0 then r+1 else r,pos+r%20⟩
    let mut bits : Wire.Bits := []
    let mut table : List (Nat × Block Nat) := []
    let mut k := 0
    for (level,n) in [(1+seed%2,2),(9,2),(1,1)] do
      bits := bits++fileHeader level
      let mut sums := []
      for _ in [:n] do
        bits := bits++digits 48 blockMark
        let b := blockAt k bits.length
        table := table++[(bits.length,b)]
        bits := bits++digits (b.next-bits.length) 0
        sums := sums++[b.stored]
        k := k+1
      bits := bits++trailer (sums.foldl merge 0)
      bits := bits++digits ((8-bits.length%8)%8) 0
    let input := bytesOf (packHigh bits)
    let read := invented table
    for room in [none,some 60,some 20] do
      let serial := blocks input true read room
      for mask in [:2^table.length] do
        let answers (pos : Nat) : Option (Block Nat) :=
          (table.zipIdx.find? fun x => x.1.1 == pos && mask.testBit x.2).map (·.1.2)
        verify "answers beyond the limit" (blocks input true (ahead answers largest read) room ==
          serial)
        count := count+1
      -- A front that forgets the limit of the stream accepts too much.
      let loose := blocks input true (fun _ => read largest) room
      if (serial matches .error .long) && !(loose matches .error .long) then
        needed := needed+1
  return (count,needed)

/-! ## Time -/

open Workers in
/-- Simulated schedules of blocks against the bound. -/
def speeds : IO Nat := do
  let mut count := 0
  let start (xs : List (Step × Nat)) (j : Step) : Nat := (xs.lookup j).getD 0
  for p in [1,2,3,5] do
    for m in [1,2] do
      for (dc,rc,tau) in [(2,1,1),(3,0,1),(1,1,2)] do
        let c := dc+rc
        let S := max 1 ((2*(m*p*tau)+c-1)/c)
        let K := 2*m*p
        let size (k : Nat) : Nat := if k%2 = 0 then S else (S+1)/2
        let N := total size K
        let P := bytePlan K tau dc rc size
        let s := start (simulate P p P.jobs)
        verify "blocks count" (m*p*S ≤ N && K*S ≤ 2*N && 2*(m*p*tau) ≤ c*S && lawful P p s &&
          m*p*P.makespan s ≤ (m+2)*c*N)
        count := count+1
  return count

end Checks.ParallelBzip2

namespace Checks
open ParallelBzip2

def parallelBzip2 : IO Unit := do
  let (texts,blocks,crossing) ← runs
  let (chains,short) ← walks
  let (sorted,ties,columns) ← rows
  let orders ← joins
  let t ← archives
  let (choices,encoded) ← written
  let (subsets,needed) ← limits
  let count ← speeds
  verify "all cases occur" (crossing > 0 && short > 0 && ties > 0 && t.refused > 0 &&
    t.reads > t.refused && t.chance > 0 && needed > 0)
  IO.println s!"checked {texts} inputs in {blocks} blocks ({crossing} starts inside a run), \
    {chains} sets of chains ({short} short cycles), {sorted} sorted texts ({ties} with ties), \
    {columns} columns, {orders} orders of fragments, {t.reads} reads with answers \
    ({t.refused} refused, {t.marks} right marks, {t.chance} hidden), {choices} blocks with \
    chosen codes, {encoded} encoded files, {subsets} sets of invented answers ({needed} streams \
    depend on the limit) and {count} schedules"

end Checks
