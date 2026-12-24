import Checks.ParallelDecoding

/-! Tree finders in lanes, carried probabilities, the range coder, LZMA2 units, cuts within a
    budget and the cost model. The array programs share no definition with the proved ones. -/

namespace Checks.ParallelLZMA
open RCompress Wire LZMA TreeFinder
open Checks.ParallelDecoding (roll simulate lawful rightTree)

/-- A tree that hangs to the left. -/
def leftTree {M : Type} (a : M) (as : List M) : TreeScan.Bracket M :=
  as.foldl (fun t b => .node t (.leaf b)) (.leaf a)

/-- Random bytes from a small alphabet with copies of earlier parts and runs. -/
def sampleData (size letters seed : Nat) : ByteArray := Id.run do
  let mut s := roll (seed*7919+letters)
  let mut out := ByteArray.empty
  while out.size < size do
    s := roll s
    let pick := s/65536%8
    s := roll s
    if pick < 3 || out.size == 0 then out := out.push (UInt8.ofNat (97+s/65536%letters))
    else if pick < 7 then
      let d := s/4096%out.size+1
      s := roll s
      for _ in [:s/65536%20+1] do out := out.push (out.get! (out.size-d))
    else
      let b := out.get! (out.size-1)
      for _ in [:s/65536%12] do out := out.push b
  return out.extract 0 size

/-! ## The tree finder of LZMA on arrays -/

/-- The class of a position is a hash of its first bytes. Positions with fewer bytes have
    classes of their own, so nothing is found there. -/
def classOf (data : ByteArray) (width classes p : Nat) : Nat := Id.run do
  if p+width > data.size then return classes+p
  let mut h := 0
  for i in [:width] do h := 31*h+(data.get! (p+i)).toNat
  return h%classes

/-- The trees of LZMA with their cyclic array of sons. An entry holds a position plus one, and
    zero is empty. The positions come in the given order. `first` is the length that is known
    before the descent. The result has pairs of length and distance for every position. -/
def sons (data : ByteArray) (kind first : Nat → Nat) (classes window size nice depth : Nat)
    (order : List Nat) : Array (List (Nat × Nat)) := Id.run do
  let mut head := Array.replicate classes 0
  let mut son := Array.replicate (2*size) 0
  let mut out := Array.replicate data.size []
  for p in order do
    let k := kind p
    if k < classes then
      let limit := min nice (data.size-p)
      let mut cur := head[k]!
      head := head.set! k (p+1)
      let mut greater := 2*(p%size)+1
      let mut smaller := 2*(p%size)
      let mut len0 := 0
      let mut len1 := 0
      let mut best := first p
      let mut found : Array (Nat × Nat) := #[]
      let mut left := depth
      let mut busy := true
      while busy do
        if cur == 0 || left == 0 || p+1-cur > window then
          son := (son.set! greater 0).set! smaller 0
          busy := false
        else
          left := left-1
          let q := cur-1
          let pair := 2*(q%size)
          let mut len := min len0 len1
          while len < limit && data.get! (q+len) == data.get! (p+len) do len := len+1
          if best < len then
            best := len
            found := found.push (len,p-q)
          if len == limit then
            son := (son.set! smaller son[pair]!).set! greater son[pair+1]!
            busy := false
          else if data.get! (q+len) < data.get! (p+len) then
            son := son.set! smaller cur
            smaller := pair+1
            cur := son[smaller]!
            len1 := len
          else
            son := son.set! greater cur
            greater := pair
            cur := son[greater]!
            len0 := len
      out := out.set! p found.toList
  return out

/-- One kind of tree for all positions with at least `width` bytes. -/
def arrays (data : ByteArray) (width classes window size nice depth : Nat) (order : List Nat) :
    Array (List (Nat × Nat)) :=
  sons data (classOf data width classes) (fun _ => width-1) classes window size nice depth order

/-- Reports of a proved finder as an array. -/
def reports (F : Finder) (kind : Nat → Nat) (size window : Nat) (order : List Nat) :
    Array (List (Nat × Nat)) :=
  ((forest F kind window).log (fun _ => .nil) order).foldl (fun out x => out.set! x.1 x.2)
    (Array.replicate size [])

def proved (data : ByteArray) (width classes window nice depth : Nat) (order : List Nat) :
    Array (List (Nat × Nat)) :=
  reports (bytes data.data nice depth (width-1)) (classOf data width classes) data.size window
    order

/-! ## Three finders next to each other -/

/-- The table of CRC-32, which mixes the first byte in the hashes of LZMA. -/
def mixed : Array Nat := (Array.range 256).map fun b =>
  Nat.fold 8 (fun _ _ r => if r%2 == 1 then r/2 ^^^ 0xEDB88320 else r/2) b

/-- The classes of a position by two, three and four bytes. The last three positions of the
    input have classes of their own. -/
def hashOf (data : ByteArray) (mask : Nat) (i : Fin 3) (p : Nat) : Nat :=
  if p+4 > data.size then 2^32+p
  else
    let at_ (j : Nat) := (data.get! (p+j)).toNat
    let two := mixed[at_ 0]! ^^^ at_ 1
    let three := two ^^^ at_ 2 <<< 8
    match i with
    | 0 => two &&& 1023
    | 1 => three &&& 65535
    | 2 => (three ^^^ mixed[at_ 3]! <<< 5) &&& mask

/-- The finders of BT4: tables of newest positions for two and three bytes, trees for four. -/
def bt4 (data : ByteArray) (nice depth : Nat) (i : Fin 3) : Finder :=
  bytes data.data nice (if i == 2 then depth else 1) (i.val+1)

/-- One list of matches from the three reports. -/
def joined (found : Fin 3 → List (Nat × Nat)) : List (Nat × Nat) :=
  records 1 (found 0++(found 1++found 2))

/-- The same finder as a program of LZMA. The tables come first. The trees go on from the length
    that the tables have found. -/
def bt4Arrays (data : ByteArray) (mask window nice depth : Nat) :
    Array (List (Nat × Nat)) := Id.run do
  let mut short := Array.replicate 1024 0
  let mut long := Array.replicate 65536 0
  let mut found : Array (List (Nat × Nat)) := Array.replicate data.size []
  let mut best := Array.replicate data.size 3
  for p in [:data.size-3] do
    let (two,three) := (hashOf data mask 0 p,hashOf data mask 1 p)
    let same (entry : Nat) : Bool := entry > 0 && p+1-entry ≤ window &&
      data.get! p == data.get! (entry-1)
    let mut list : List (Nat × Nat) := []
    if same short[two]! then list := [(2,p+1-short[two]!)]
    if long[three]! != short[two]! && same long[three]! then
      list := list++[(3,p+1-long[three]!)]
    if let some (length,distance) := list.getLast? then
      let mut l := length
      while l < min nice (data.size-p) && data.get! (p+l) == data.get! (p+l-distance) do
        l := l+1
      list := list.dropLast++[(l,distance)]
      best := best.set! p (max 3 l)
    found := found.set! p list
    short := short.set! two (p+1)
    long := long.set! three (p+1)
  let trees := sons data (hashOf data mask 2) (best[·]!) (mask+1) window (window+1) nice depth
    (List.range data.size)
  return found.zipWith (·++·) trees

structure Found where
  inputs : Nat := 0
  matched : Nat := 0
  lanes : Nat := 0
  schedules : Nat := 0
  cuts : Nat := 0
  /-- Positions with a wrong result when threads share one short cyclic array. -/
  spoiled : Nat := 0
  /-- Matches of the three finders of BT4, and those of them that a table has found. -/
  joined : Nat := 0
  short : Nat := 0

/-- Take the positions of every group in turn, in portions of `step`. -/
def weave (groups : Nat) (group : Nat → Nat) (step : Nat) (ps : List Nat) : List Nat := Id.run do
  let mut rest := (List.range groups).map fun g => ps.filter fun p => group p == g
  let mut out : Array Nat := #[]
  while rest.any (!·.isEmpty) do
    for part in rest do out := out ++ (part.take step).toArray
    rest := rest.map (·.drop step)
  return out.toList

def finders : IO Found := do
  let mut tally : Found := {}
  for (size,letters) in [(1,1),(5,1),(60,1),(120,2),(150,3),(150,5)] do
    for (width,classes) in [(1,3),(2,5),(2,64),(3,64),(4,7)] do
      for (window,nice,depth) in [(1,8,8),(2,5,1),(7,5,3),(16,8,2),(16,40,48),(33,6,0),
          (200,5,48),(200,64,4),(200,300,48)] do
        let seed := size+width*100+window
        let data := sampleData size letters seed
        let all := List.range data.size
        let kind := classOf data width classes
        let serial := arrays data width classes window (window+1) nice depth all
        let count := (serial.toList.map List.length).sum
        tally := {tally with inputs := tally.inputs+1,matched := tally.matched+count}
        verify "tree finder" (proved data width classes window nice depth all == serial)
        verify "arrays of another size"
          (arrays data width classes window (data.size+3) nice depth all == serial)
        verify "answers" (all.all fun p =>
          answer (bytes data.data nice depth (width-1)) kind window p == serial[p]!)
        -- Threads that divide the classes, in even and in very uneven interleavings.
        for groups in [2,3] do
          for step in [1,4,data.size] do
            let order := weave groups (kind · % groups) step all
            verify "a permutation" (order.length == all.length)
            verify "classes in any order" (proved data width classes window nice depth order ==
              serial && arrays data width classes window data.size nice depth order == serial)
            let shared := arrays data width classes window (window+1) nice depth order
            let wrong := all.countP fun p => shared[p]! != serial[p]!
            tally := {tally with schedules := tally.schedules+1,spoiled := tally.spoiled+wrong}
        -- Lanes that start one window earlier with their own arrays.
        for lane in [1,10,40] do
          for a in all.filter (· % lane == 0) do
            if a%(3*lane) == 0 || a+lane ≥ data.size then
              let s := a-window
              let own := List.range' s (min lane (data.size-a)+(a-s))
              let order := weave 2 (kind · % 2) 5 own
              let result := arrays data width classes window (own.length+1) nice depth order
              verify "lane" ((List.range' a (min lane (data.size-a))).all fun p =>
                result[p]! == serial[p]!)
              if a%(9*lane) == 0 then
                verify "proved lane" (proved data width classes window nice depth order == result)
              tally := {tally with lanes := tally.lanes+1}
        -- Cuts that are chosen after the search, and smaller windows.
        for u in [1,size/3,size/2] do
          for less in [window/2,window] do
            let fresh := arrays data width classes less (less+1) nice depth
              (List.range' u (data.size-u))
            verify "late cut" ((List.range' u (data.size-u)).all fun p =>
              fresh[p]! == serial[p]!.filter fun x => decide (x.2 ≤ min less (p-u)))
            tally := {tally with cuts := tally.cuts+1}
  -- Trees with two tables against the program that carries the best length along.
  for (size,letters) in [(3,1),(40,1),(200,2),(400,3),(700,6)] do
    for (mask,window) in [(3,30),(63,90),(65535,5000)] do
      for (nice,depth) in [(4,1),(6,3),(32,48),(273,8)] do
        let data := sampleData size letters (size+mask+window+nice)
        let all := List.range data.size
        let own (i : Fin 3) := reports (bt4 data nice depth i) (hashOf data mask i) data.size
          window all
        let (two,three,four) := (own 0,own 1,own 2)
        let program := bt4Arrays data mask window nice depth
        verify "BT4" (all.all fun p =>
          program[p]! == joined fun i => (match i with | 0 => two | 1 => three | 2 => four)[p]!)
        -- A unit that starts in the middle gets what is left of the same lists.
        let u := size/2
        let late := bt4Arrays (data.extract u size) mask window nice depth
        verify "a late unit of BT4" (all.all fun p =>
          p < u || late[p-u]! == program[p]!.filter fun x => decide (x.2 ≤ p-u))
        let count (xs : Array (List (Nat × Nat))) := (xs.toList.map List.length).sum
        tally := {tally with
          joined := tally.joined+count program
          short := tally.short+count program-count (program.zipWith
            (fun xs ys => xs.filter fun x => ys.contains x) four)}
  return tally

/-! ## The range coder with machine words -/

/-- The encoder of LZMA: a low end of 64 bits, a range of 32 bits, one cached byte and the
    number of bytes that wait for a carry. -/
structure Coder where
  low : UInt64 := 0
  range : UInt32 := 0xFFFFFFFF
  cache : UInt8 := 0
  waiting : Nat := 1
  out : ByteArray := .empty
  /-- The longest run of waiting bytes that a carry has changed. -/
  carried : Nat := 0

def Coder.shift (c : Coder) : Coder := Id.run do
  let mut c := c
  if c.low.toUInt32 < 0xFF000000 || c.low >>> 32 != 0 then
    let carry := (c.low >>> 32).toUInt8
    if carry != 0 then c := {c with carried := max c.carried c.waiting}
    let mut out := c.out.push (c.cache+carry)
    for _ in [1:c.waiting] do out := out.push (0xFF+carry)
    c := {c with out,waiting := 0,cache := (c.low.toUInt32 >>> 24).toUInt8}
  return {c with waiting := c.waiting+1,low := (c.low.toUInt32 <<< 8).toUInt64}

/-- One bit with the probability of a zero, or with equal parts if there is none. -/
def Coder.put (c : Coder) (p : Option UInt32) (bit : Bool) : Coder := Id.run do
  let mut c := c
  match p with
  | some p =>
    let bound := (c.range >>> 11)*p
    if bit then c := {c with low := c.low+bound.toUInt64,range := c.range-bound}
      else c := {c with range := bound}
  | none =>
    c := {c with range := c.range >>> 1}
    if bit then c := {c with low := c.low+c.range.toUInt64}
  while c.range < 0x1000000 do c := {c with range := c.range <<< 8}.shift
  return c

def Coder.close (c : Coder) : Coder := c.shift.shift.shift.shift.shift

/-- The probability behind a bit as LZMA computes it. -/
def moved (p : UInt32) (bit : Bool) : UInt32 :=
  if bit then p-(p >>> 5) else p+((2048-p) >>> 5)

/-- One serial encoder with an array of probabilities. The coder starts afresh with every
    segment. Events of context 0 have equal parts. The results are the bytes and the
    probabilities in front of every segment. -/
def wordEncoder (contexts : Nat) (segs : List (List (Nat × Bool))) :
    List ByteArray × List (Array UInt32) × Nat := Id.run do
  let mut probs := Array.replicate contexts (1024 : UInt32)
  let mut out : Array ByteArray := #[]
  let mut starts : Array (Array UInt32) := #[]
  let mut longest := 0
  for seg in segs do
    starts := starts.push probs
    let mut c : Coder := {}
    for (i,bit) in seg do
      if i == 0 then c := c.put none bit
      else
        let p := probs[i]!
        c := c.put (some p) bit
        probs := probs.set! i (moved p bit)
    c := c.close
    longest := max longest c.carried
    out := out.push c.out
  return (out.toList,starts.toList,longest)

/-- Context 0 becomes the context with equal parts. -/
def named (e : Nat × Bool) : Option Nat × Bool := (if e.1 == 0 then none else some e.1,e.2)

/-- Random events. Contexts have different biases, and some alternate. -/
def sampleEvents (count contexts seed : Nat) : List (Nat × Bool) := Id.run do
  let mut s := roll (seed+17)
  let mut last := Array.replicate contexts false
  let mut out : Array (Nat × Bool) := #[]
  for _ in [:count] do
    s := roll s
    let i := min (s/65536%contexts) (s/4096%contexts)
    s := roll s
    let bit := match i%4 with
      | 0 => !last[i]!
      | 1 => s/65536%64 == 0
      | 2 => s/65536%64 != 0
      | _ => s/65536%2 == 0
    last := last.set! i bit
    out := out.push (i,bit)
  return out.toList

structure Carry where
  segments : Nat := 0
  events : Nat := 0
  known : Nat := 0
  open_ : Nat := 0
  bytes : Nat := 0

open Carried in
def carried : IO Carry := do
  let mut tally : Carry := {}
  for (contexts,sizes) in [(4,[300,0,700,1,40,900]),(9,[500,500,500,500]),(40,[1200]),
      (40,[250,250,250,250,250,250,250]),(3,[2000,2000]),(6,[4000,0,3000]),
      (200,[600,900,0,0,700])] do
    let segs := sizes.zipIdx.map fun (n,i) => sampleEvents n contexts (contexts*100+i)
    let events := segs.map (·.map named)
    let (bytes,starts,_) := wordEncoder contexts segs
    let all : List (Option Nat) := (List.range contexts).tail.map some
    let summaries := events.map summarize
    let serial := serialStarts (fun _ => fresh) events
    let some first := summaries.head? | throw <| IO.userError "segments"
    for tree in [TreeScan.balance first summaries.tail,leftTree first summaries.tail,
        rightTree first summaries.tail] do
      let found := tree.scan Summary.mul Summary.act (fun _ => fresh)
      verify "scan of probabilities" ((found.zip starts).all fun (st,array) =>
        all.all fun c => (st c).1 == array[c.getD 0]!.toNat)
      verify "encoder behind a scan" (separate (fun es => [chunk es]) found events ==
        bytes.map (·.toList))
    verify "serial probabilities" ((serial.zip starts).all fun (st,array) =>
      all.all fun c => (st c).1 == array[c.getD 0]!.toNat)
    verify "serial encoder" (Carried.serial chunk (fun _ => fresh) events ==
      (bytes.map (·.toList)).flatten)
    -- The same scan with effects of bounded size.
    let small := events.map condense
    let some first := small.head? | throw <| IO.userError "segments"
    let mul (a b : Option Nat → Sealed) (c : Option Nat) : Sealed := (a c).mul (b c)
    for tree in [TreeScan.balance first small.tail,leftTree first small.tail,
        rightTree first small.tail] do
      let found := tree.scan mul (fun a st c => (a c).act (st c)) (fun _ => fresh)
      verify "bounded scan" ((found.zip starts).all fun (st,array) =>
        all.all fun c => (st c).1 == array[c.getD 0]!.toNat)
      let whole := tree.fold mul
      verify "bounded effects" (all.all fun c => (whole c).1.size ≤ 180)
    for (seg,a) in events.zip summaries do
      for c in all do
        match a c with
        | .known _ => tally := {tally with known := tally.known+1}
        | .replay _ => tally := {tally with open_ := tally.open_+1}
        -- The table of constant size answers for all starts.
        let bits := bitsOf c seg
        if 148 ≤ bits.length then
          let table := tabulate bits
          verify "bounded summary" ((List.range' 31 1987).all fun p => table.act p == drive bits p)
          verify "extended summary" ((tabulate (bits.take 160)).extend (bits.drop 160) == table ||
            bits.length < 160)
    tally := {tally with
      segments := tally.segments+sizes.length
      events := tally.events+sizes.sum
      bytes := tally.bytes+(bytes.map (·.size)).sum}
  return tally

/-- The numbers of random bits after which both ends of the range have met, for several
    biases. The result has the least and the greatest number. -/
def meetings : IO (Nat × Nat) := do
  let mut least := 1000000
  let mut most := 0
  for bias in [1,4,8,16,24,32] do
    for seed in [:200] do
      let mut s := roll (seed*64+bias)
      let mut low := 31
      let mut high := 2017
      let mut n := 0
      while low != high do
        s := roll s
        let bit := s/65536%64 < bias
        low := Carried.adapt bit low
        high := Carried.adapt bit high
        n := n+1
        if n ≥ 148 then verify "close ends" (high ≤ low+31)
      least := min least n
      most := max most n
  return (least,most)

/-! ## Carries -/

/-- Bits that lead the range coder as close as possible to a given code. -/
def follow (weights : List Weight) (code : Bytes) : List (Weight × Bool) := Id.run do
  let some r := Reader.start code | return []
  let mut r := r
  let mut out : Array (Weight × Bool) := #[]
  for w in weights do
    match r.read w with
    | none => return out.toList
    | some (b,next) =>
      out := out.push (w,b)
      r := next
  return out.toList

/-- The three encoders and the decoder on codes with long runs of 255. The result is the
    number of cases and the longest run that a carry has changed. -/
def carries : IO (Nat × Nat) := do
  let mut cases := 0
  let mut longest := 0
  for seed in [:12] do
    let weights := (List.range 700).map fun i =>
      let r := roll (seed*1009+i)/65536
      if r%5 == 0 then Weight.direct else Weight.adaptive (31+r%1987)
    for run in [0,1,2,5,20] do
      for lead in [0,127,255] do
        let near := follow weights (0::lead::List.replicate run 255++List.replicate 40 255)
        for stay in [near.length,near.length/2,(run+1)*8] do
          -- Ones at the end push the low end over the run.
          let es := near.take stay++(weights.drop stay).map fun w => (w,true)
          let bytes := write es
          verify "encoder on unbounded numbers" (encode es == bytes)
          let words := (es.foldl (fun (c : Coder) (w,b) => match w with
            | .adaptive p => c.put (some p.toUInt32) b
            | .direct => c.put none b) {}).close
          verify "encoder with machine words" (words.out.toList == bytes)
          longest := max longest words.carried
          let some r := Reader.start (bytes++[1,2,3]) | throw <| IO.userError "start"
          let source : Source (List Weight) := ⟨fun s => s.headD .direct,fun s _ => s.tail⟩
          let some (bits,_,r) := source.readMany es.length (es.map (·.1)) r
            | throw <| IO.userError "read"
          verify "bits come back" (bits == es.map (·.2) && r.code == 0 && r.rest == [1,2,3])
          cases := cases+1
  return (cases,longest)

/-! ## The decoder of LZMA on arrays -/

/-- What an LZMA decoder keeps between two chunks. -/
structure Memory where
  lc : Nat
  lp : Nat
  pb : Nat
  probs : Array UInt32
  state : Nat
  reps : Array Nat

def Memory.reset (m : Memory) : Memory :=
  {m with probs := Array.replicate (1847+0x300*2^(m.lc+m.lp)) 1024,state := 0,
          reps := #[1,1,1,1]}

/-- Read the properties byte. LZMA2 allows lc + lp up to 4. -/
def Memory.fresh (b : UInt8) : Option Memory :=
  let d := b.toNat
  let (lc,lp,pb) := (d%9,d/9%5,d/45)
  if d ≥ 225 || lc+lp > 4 then none else some (Memory.reset ⟨lc,lp,pb,#[],0,#[]⟩)

/-- A range decoder that normalizes in front of a bit. -/
structure Decoder where
  range : UInt32
  code : UInt32
  input : ByteArray
  next : Nat
  short : Bool
  probs : Array UInt32

def Decoder.fill (d : Decoder) : Decoder :=
  if d.range < 0x1000000 then
    if d.next < d.input.size then
      {d with range := d.range <<< 8,code := (d.code <<< 8)+(d.input.get! d.next).toUInt32,
              next := d.next+1}
    else {d with range := d.range <<< 8,short := true}
  else d

def bitAt (i : Nat) : StateM Decoder Nat := modifyGet fun (d : Decoder) =>
  let d := d.fill
  let p := d.probs[i]!
  let bound := (d.range >>> 11)*p
  if d.code < bound then (0,{d with range := bound,probs := d.probs.set! i (moved p false)})
  else (1,{d with range := d.range-bound,code := d.code-bound,
                  probs := d.probs.set! i (moved p true)})

def evenBit : StateM Decoder Nat := modifyGet fun (d : Decoder) =>
  let d := d.fill
  let half := d.range >>> 1
  if d.code < half then (0,{d with range := half})
  else (1,{d with range := half,code := d.code-half})

/-- A bit tree. The result has a one in front of the bits. -/
def treeAt (base bits : Nat) : StateM Decoder Nat := do
  let mut node := 1
  for _ in [:bits] do node := 2*node+(← bitAt (base+node))
  return node-2^bits

def backTreeAt (base bits : Nat) : StateM Decoder Nat := do
  let mut node := 1
  let mut value := 0
  for i in [:bits] do
    let b ← bitAt (base+node)
    node := 2*node+b
    value := value+b*2^i
  return value

def lengthAt (base pos : Nat) : StateM Decoder Nat := do
  if (← bitAt base) == 0 then return 2+(← treeAt (base+2+8*pos) 3)
  if (← bitAt (base+1)) == 0 then return 10+(← treeAt (base+130+8*pos) 3)
  return 18+(← treeAt (base+258) 8)

def distanceAt (length : Nat) : StateM Decoder Nat := do
  let slot ← treeAt (432+64*min (length-2) 3) 6
  if slot < 4 then return slot+1
  let bits := slot/2-1
  let base := (2+slot%2)*2^bits
  if slot < 14 then return base+(← backTreeAt (688+base-slot) bits)+1
  let mut high := 0
  for _ in [:bits-4] do high := 2*high+(← evenBit)
  return base+16*high+(← backTreeAt 803 4)+1

/-- The decoder of one chunk. The dictionary holds all bytes since the last reset. -/
def decodeBody (window : Nat) (m : Memory) (dictionary body : Bytes) (size : Nat) :
    Option (Bytes × Memory) := Id.run do
  let input : ByteArray := ⟨body.toArray⟩
  if input.size < 5 || input.get! 0 != 0 then return none
  let word : UInt32 :=
    (List.range' 1 4).foldl (fun n i => (n <<< 8)+(input.get! i).toUInt32) 0
  let mut d : Decoder := ⟨0xFFFFFFFF,word,input,5,false,m.probs⟩
  let mut out : ByteArray := ⟨dictionary.toArray⟩
  let goal := out.size+size
  let mut state := m.state
  let mut reps := m.reps
  while out.size < goal do
    let pos := out.size%2^m.pb
    let (b,d') := (bitAt (16*state+pos)).run d
    d := d'
    if b == 0 then
      let last := if out.size == 0 then 0 else (out.get! (out.size-1)).toNat
      let group := out.size%2^m.lp*2^m.lc+last/2^(8-m.lc)
      let base := 1847+0x300*group
      let mut node := 1
      if state ≥ 7 then
        if reps[0]! > out.size then return none
        let mut known := (out.get! (out.size-reps[0]!)).toNat
        let mut offset := 0x100
        while node < 0x100 do
          known := 2*known
          let side := known &&& offset
          let (b,d') := (bitAt (base+offset+side+node)).run d
          d := d'
          node := 2*node+b
          offset := if b == 1 then side else offset-side
      else
        while node < 0x100 do
          let (b,d') := (bitAt (base+node)).run d
          d := d'
          node := 2*node+b
      out := out.push (UInt8.ofNat node)
      state := #[0,0,0,0,1,2,3,4,5,6,4,5][state]!
    else
      let (rep,d') := (bitAt (192+state)).run d
      d := d'
      let mut length := 1
      if rep == 0 then
        let (l,d') := (lengthAt 819 pos).run d
        let (far,d') := (distanceAt l).run d'
        d := d'
        length := l
        reps := #[far,reps[0]!,reps[1]!,reps[2]!]
        state := if state < 7 then 7 else 10
      else
        let (g0,d') := (bitAt (204+state)).run d
        d := d'
        let mut brief := false
        if g0 == 0 then
          let (long,d') := (bitAt (240+16*state+pos)).run d
          d := d'
          brief := long == 0
        else
          let (g1,d') := (bitAt (216+state)).run d
          d := d'
          if g1 == 0 then reps := #[reps[1]!,reps[0]!,reps[2]!,reps[3]!]
          else
            let (g2,d') := (bitAt (228+state)).run d
            d := d'
            reps := if g2 == 0 then #[reps[2]!,reps[0]!,reps[1]!,reps[3]!]
              else #[reps[3]!,reps[0]!,reps[1]!,reps[2]!]
        if brief then state := if state < 7 then 9 else 11
        else
          let (l,d') := (lengthAt 1333 pos).run d
          d := d'
          length := l
          state := if state < 7 then 8 else 11
      let far := reps[0]!
      if far > out.size || far > window || out.size+length > goal then return none
      for _ in [:length] do out := out.push (out.get! (out.size-far))
    if d.short then return none
  d := d.fill
  if d.short || d.code != 0 || d.next != input.size then return none
  return some ((out.extract dictionary.length out.size).toList,
    {m with probs := d.probs,state,reps})

def lzma (window : Nat) : Units.Codec Memory := ⟨Memory.fresh,Memory.reset,decodeBody window⟩

/-! ## The tokens of LZMA as events -/

inductive Op where
  | literal (byte : UInt8)
  | copy (distance length : Nat)
  | repeated (slot : Fin 4) (length : Nat)
  | short
  /-- A byte of a segment that is stored. -/
  | raw (byte : UInt8)
  deriving Repr, BEq

/-- Stored bytes leave the state and the distances alone. -/
def Op.move : Op → Option Move
  | .literal _ => some .literal
  | .copy d _ => some (.copy d)
  | .repeated i _ => some (.repeated i)
  | .short => some .short
  | .raw _ => none

def Op.size : Op → Nat
  | .literal _ | .short | .raw _ => 1
  | .copy _ l | .repeated _ l => l

/-- Contexts by name. -/
inductive Context where
  | copies (state pos : Nat)
  | repeats (state : Nat)
  | later (which state : Nat)
  | long (state pos : Nat)
  | literal (group node : Nat)
  | choice (repeated : Bool) (which : Nat)
  | length (repeated : Bool) (part pos node : Nat)
  | slot (group node : Nat)
  | special (slot node : Nat)
  | align (node : Nat)
  /-- Bits that are stored and not coded. -/
  | stored
  deriving Repr, DecidableEq

abbrev Event := Option Context × Bool

/-- What the tokens carry. -/
structure Spot where
  state : Fin 12
  recent : Recent Nat
  position : Nat
  deriving Repr, DecidableEq

def Spot.first : Spot := ⟨0,⟨1,1,1,1⟩,0⟩

def Spot.move (q : Spot) (t : Op) : Spot :=
  match t.move with
  | none => {q with position := q.position+t.size}
  | some m => ⟨next q.state m.kind,q.recent.push id m,q.position+t.size⟩

def treeEvents (name : Nat → Context) (bits value : Nat) : List Event :=
  (List.range bits).map fun i =>
    (some (name (2^i+value/2^(bits-i))),value.testBit (bits-1-i))

def backEvents (name : Nat → Context) (bits value : Nat) : List Event := Id.run do
  let mut node := 1
  let mut out : Array Event := #[]
  for i in [:bits] do
    out := out.push (some (name node),value.testBit i)
    node := 2*node+(value.testBit i).toNat
  return out.toList

def lengthEvents (repeated : Bool) (pos length : Nat) : List Event :=
  let l := length-2
  if l < 8 then (some (.choice repeated 0),false)::treeEvents (.length repeated 0 pos) 3 l
  else if l < 16 then (some (.choice repeated 0),true)::(some (.choice repeated 1),false)::
    treeEvents (.length repeated 1 pos) 3 (l-8)
  else (some (.choice repeated 0),true)::(some (.choice repeated 1),true)::
    treeEvents (.length repeated 2 0) 8 (l-16)

def distanceEvents (distance length : Nat) : List Event :=
  let d := distance-1
  let slot := if d < 4 then d else 2*d.log2+(d >>> (d.log2-1))%2
  let head := treeEvents (.slot (min (length-2) 3)) 6 slot
  if slot < 4 then head
  else
    let bits := slot/2-1
    let rest := d-(2+slot%2)*2^bits
    if slot < 14 then head++backEvents (.special slot) bits rest
    else head++(List.range (bits-4)).map (fun i => (none,rest.testBit (bits-1-i)))++
      backEvents .align 4 (rest%16)

/-- Contexts and bits of a token with lc = 3, lp = 0 and pb = 2. -/
def opEvents (data : ByteArray) (q : Spot) (t : Op) : List Event :=
  let s := q.state.val
  let pos := q.position%4
  let copies (b : Bool) : Event := (some (.copies s pos),b)
  let again (which : Nat) (b : Bool) : Event := (some (.later which s),b)
  match t with
  | .literal x =>
    let last := if q.position == 0 then 0 else (data.get! (q.position-1)).toNat
    let name := Context.literal (last/32)
    let plain := treeEvents name 8 x.toNat
    copies false::match q.recent.peek q.state .literal with
      | none => plain
      | some d => Id.run do
        -- The byte at the last distance selects the contexts up to the first difference.
        let y := (data.get! (q.position-d)).toNat
        let mut same := true
        let mut out : Array Event := #[]
        for i in [:8] do
          let node := 2^i+x.toNat/2^(8-i)
          let side := (y.testBit (7-i)).toNat
          let b := x.toNat.testBit (7-i)
          out := out.push (some (name (if same then 0x100*(1+side)+node else node)),b)
          same := same && y.testBit (7-i) == b
        return out.toList
  | .copy d l => copies true::(some (.repeats s),false)::
    (lengthEvents false pos l++distanceEvents d l)
  | .repeated i l => copies true::(some (.repeats s),true)::(match i with
      | 0 => [again 0 false,(some (.long s pos),true)]
      | 1 => [again 0 true,again 1 false]
      | 2 => [again 0 true,again 1 true,again 2 false]
      | 3 => [again 0 true,again 1 true,again 2 true])++lengthEvents true pos l
  | .short => [copies true,(some (.repeats s),true),again 0 false,(some (.long s pos),false)]
  | .raw x => treeEvents (fun _ => .stored) 8 x.toNat

/-! ## Streams from another encoder -/

/-- Bytes that do not compress. -/
def noise (size seed : Nat) : ByteArray := Id.run do
  let mut s := roll (seed+99)
  let mut out := ByteArray.empty
  for _ in [:size] do
    s := roll s
    out := out.push (UInt8.ofNat (s/65536))
  return out

/-- Three inputs. Each one was compressed on its own and starts with a dictionary reset. -/
def inputs : List ByteArray :=
  [noise 30 1++sampleData 260 5 2++noise 25 3++⟨Array.replicate 600 120⟩++sampleData 150 3 4,
    sampleData 400 4 9,sampleData 300 2 6]

/-- The three streams behind each other as liblzma 5.4.5 wrote them. They have raw chunks with
    and without a reset, coded chunks of all four levels and three sets of properties. -/
def fixture : Bytes :=
  let digits := (
    "01001d6021eeaa3181c808ef44abc86e2c962f054fd787d56e38e3da16e88fb379c0008100145d00326e4261" ++
    "da59ced1d9d3ebc1e66d264b4da67a40800081001d00af9620aad5649fd9aaa7f645e8f4fef08c69faceb941" ++
    "7e7b633cfdcb00020018a51dfbedeaec84fc28f411896b317f5192d99914bb5c69ef6da000b80006003c6f48" ++
    "00000080019e000700dfff69893d8c0080009500150031e9e3f979aeb251a08dc1efa38769694964637600e0" ++
    "00630019120031ee941ea2ceb243c61461453c6929887d6874d6b6720c5e00800095002100a50adf5c38c3e4" ++
    "a2128a7999c07bd5054febff24a708d3ccbc8142c0972091bda68000950024009ac27107d1fbe23fe52c1ba3" ++
    "c38a3027448e0aea5203cedfd88789bc3f3f0d025ca74e20e000c70022b800316d883504d5fc8d4c727093d3" ++
    "3600f8dc12539d378b78269f3173d8f290f165475a800063001100dc1a54f03fdd7249b0fadeda5802742fc0" ++
    "00").toList
  let value (c : Char) : Nat := if c.isDigit then c.toNat-48 else c.toNat-87
  (List.range (digits.length/2)).map fun i =>
    UInt8.ofNat (16*value digits[2*i]!+value digits[2*i+1]!)

/-- The units of a stream decoded on their own. The last one is written first. -/
def unitDecoder (k : Units.Codec Memory) (stream : Bytes) : Option (Bytes × Bytes × Nat) := do
  let (cs,rest) ← Units.walk (stream.length+1) stream
  let us := Units.units cs
  let outs ← us.mapM (k.output Units.start)
  let jobs := ((Units.offsets 0 us).zip outs).reverse
  return (placeAll (List.replicate (Units.total cs) 255) jobs,rest,us.length)

/-- Serial and parallel decoding of whole, short and damaged streams. -/
def streams : IO (Nat × Nat × Nat) := do
  let k := lzma 65536
  let serial (x : Bytes) := k.stream (x.length+1) Units.start x
  let same (x : Bytes) : Bool := (unitDecoder k x).map (fun (a,b,_) => (a,b)) == serial x
  let expected := (inputs.map (·.toList)).flatten
  verify "stream of liblzma" (serial (fixture++[1,2,3]) == some (expected,[1,2,3]))
  verify "three units" ((unitDecoder k fixture).map (·.2.2) == some 3)
  verify "units with a tail" (same (fixture++[1,2,3]))
  let mut accepted := 0
  let mut rejected := 0
  for i in [:fixture.length] do
    for x in [fixture.take i,fixture.modify i fun b => b ^^^ UInt8.ofNat (2^(i*5%8))] do
      verify "damaged stream" (same x)
      if (serial x).isSome then accepted := accepted+1 else rejected := rejected+1
  return (Units.units ((Units.walk 100 fixture).getD ([],[])).1 |>.length,accepted,rejected)

/-! ## One chunk behind different windows -/

/-- The chunks of the proof, decoded by the array program and by the proved decoder for every
    lc of LZMA2. The result is the number of windows and the largest number of different outputs
    of one chunk. -/
def windows : IO (Nat × Nat) := do
  let mut most := 0
  let mut count := 0
  for lc in [:5] do
    let some m := Memory.fresh (UInt8.ofNat (90+lc)) | throw <| IO.userError "properties"
    let (chunk,n) := if lc == 0 then (flat,3) else (sample,2)
    let mut seen : List Bytes := []
    for length in [1,2,3,4,5,40] do
      for last in [:256] do
        let window : Bytes := (List.range (length-1)).map (fun i => UInt8.ofNat (i*i+last))++
          [UInt8.ofNat last]
        let out := (decodeBody 65536 m window chunk n).map (·.1)
        verify "literals behind a window" (behind lc window n chunk == out)
        if let some out := out then
          if !seen.contains out.tail then seen := out.tail::seen
        count := count+1
    verify "the example" (if lc == 0 then seen.contains [0,32] && seen.contains [0,33]
      else seen.contains [128] && seen.contains [132])
    most := max most seen.length
  return (count,most)

/-! ## Token states and distances -/

/-- Tables of the format against the automaton, and all short lists of tokens. The result is
    the number of lists of one, two, three and four tokens whose end depends on the start. -/
def states : IO (List Nat) := do
  let kinds := [Kind.literal,.copy,.repeated,.short]
  let tables : List (List Nat) := [[0,0,0,0,1,2,3,4,5,6,4,5],[7,7,7,7,7,7,7,10,10,10,10,10],
    [8,8,8,8,8,8,8,11,11,11,11,11],[9,9,9,9,9,9,9,11,11,11,11,11]]
  for (k,table) in kinds.zip tables do
    verify "table of the format" ((List.finRange 12).map (fun s => (next s k).val) == table)
  let mut words : List (List Kind) := [[]]
  let mut counts : Array Nat := #[]
  for _ in [:4] do
    words := words.flatMap fun w => kinds.map (·::w)
    counts := counts.push <| words.countP fun w =>
      !(List.finRange 12).all fun s => walk s w == walk 0 w
  return counts.toList

/-! ## The whole encoder -/

/-- A parser that uses all kinds of tokens. Repeats use distances of their own segment. -/
def parseSegment (data : ByteArray) (first : Nat) (found : Fin 3 → List (List (Nat × Nat))) :
    List Op := Id.run do
  let (two,three,four) := (found 0,found 1,found 2)
  let found := ((two.zip (three.zip four)).map fun (a,b,c) => records 1 (a++(b++c))).toArray
  let last := first+found.size
  -- A long segment with few matches is stored. This is known before any probability is.
  if found.size > 50 && 10*(found.countP (!·.isEmpty)) < found.size then
    return (List.range' first found.size).map fun p => .raw (data.get! p)
  let mut p := first
  let mut known : Array Nat := #[]
  let mut out : Array Op := #[]
  while p < last do
    let common (d : Nat) : Nat := Id.run do
      let mut l := 0
      while l < min 273 (last-p) && data.get! (p+l) == data.get! (p+l-d) do l := l+1
      return l
    let pick := roll p/65536%8
    let mut slot := 0
    let mut size := 0
    for i in [:known.size] do
      if common known[i]! > size then
        slot := i
        size := common known[i]!
    let (l,d) := (found[p-first]!.getLast?).getD (0,0)
    let l := min (min l 273) (last-p)
    let token : Op :=
      if size ≥ 2 && size+1 ≥ l && pick != 0 then .repeated (Fin.ofNat 4 slot) size
      else if pick%4 == 1 && known.size > 0 && common known[0]! ≥ 1 then .short
      else if l ≥ 2 then .copy d l
      else .literal (data.get! p)
    known := match token with
      | .repeated _ _ => #[known[slot]!]++known.eraseIdx! slot
      | .copy d _ => (#[d]++known).extract 0 4
      | _ => known
    out := out.push token
    p := p+token.size
  return out.toList

/-- An event that begins a token. -/
def begins (e : Event) : Bool := e.1 matches some (.copies _ _)

/-- Divide a segment into chunks. A chunk ends in front of the first token behind `limit`
    bytes, so the places depend on the probabilities. -/
def divide (limit : Nat) (es : List (Event × Carried.Prob)) :
    List (List (Event × Carried.Prob)) := Id.run do
  let mut out : Array (List (Event × Carried.Prob)) := #[]
  let mut own : Array (Event × Carried.Prob) := #[]
  for e in es do
    if begins e.1 && own.size > 0 && (chunk own.toList).length ≥ limit then
      out := out.push own.toList
      own := #[]
    own := own.push e
  return (if own.isEmpty then out else out.push own.toList).toList

/-- The bits of a stored segment as bytes. Other segments go through the range coder. -/
def pack (es : List (Event × Carried.Prob)) : Bytes :=
  if es.any (·.1.1 == some .stored) then
    (List.range (es.length/8)).map fun i =>
      UInt8.ofNat (((es.drop (8*i)).take 8).foldl (fun n e => 2*n+e.1.2.toNat) 0)
  else chunk es

/-- The encoder on real bytes with the finders of BT4. A segment gives the bodies of its
    chunks. The contexts read the bytes of a unit that starts at u. -/
def encoder (data : ByteArray) (u window nice depth limit : Nat) :
    Encoder (Fin 3) Nat Op Spot (Option Context) Bytes :=
  let own := data.extract u data.size
  { finder := bt4 data nice depth
    kind := hashOf data 255
    window := window
    parse := parseSegment data
    move := Spot.move
    events := opEvents own
    coder := fun es => (divide limit es).map pack }

/-- A chunk of an LZMA2 stream with its header. Only the first one of a unit resets, and it is
    not stored. -/
def framed (first stored : Bool) (size : Nat) (body : Bytes) : Bytes :=
  if stored then [2,(size-1)/256,size-1].map UInt8.ofNat++body else
  let n := body.length-1
  [(if first then 224 else 128)+(size-1)/65536,(size-1)/256,size-1,n/256,n].map UInt8.ofNat++
    (if first then [93] else [])++body

structure Whole where
  bytes : Nat := 0
  segments : Nat := 0
  chunks : Nat := 0
  stored : Nat := 0
  units : Nat := 0
  packed : Nat := 0
  tokens : List Nat := [0,0,0,0]
  stream : Bytes := []

/-- The input is divided into units, and every unit into segments. The lanes do not know the
    units. The scans have trees of several shapes. The result is compared with a serial encoder
    whose finders start with the unit. -/
def pipeline : IO Whole := do
  let mut tally : Whole := {}
  let data := sampleData 700 3 21++noise 240 5++sampleData 900 12 8++
    ⟨Array.replicate 500 65⟩++sampleData 100 2 13
  let mut u := 0
  for (size,length,window,nice,depth,limit) in [(500,120,60,40,8,1000),(640,97,1000,8,2,17),
      (900,300,33,273,48,40),(1,5,9,5,5,1),(399,64,200,20,1,9)] do
    let first := u
    let segs := (List.range ((size+length-1)/length)).map fun i =>
      (first+i*length,min length (size-i*length))
    let whole := encoder data u window nice depth limit
    let e := whole.unit u
    -- A lane serves two segments. It starts one window early, even if the unit starts later.
    let lane (s : Nat) : Lane (Fin 3) :=
      let a := first+(s-first)/(2*length)*(2*length)
      let start := a-window
      let count := min (a+2*length) data.size-start
      ⟨start,count,fun i => weave 3 (e.kind i · % 3) 7 (List.range' start count)⟩
    let tokens := e.tokens lane segs
    let some one := tokens.head? | throw <| IO.userError "segments"
    let effects := tokens.tail.map e.effect
    let serial := whole.serial (whole.search fun _ => List.range' u size) Spot.first
      (fun _ => Carried.fresh) segs
    let states := [TreeScan.balance (e.effect one) effects,leftTree (e.effect one) effects,
      rightTree (e.effect one) effects]
    for tree in states do
      let events := e.scanned lane Spot.first tree segs
      let some a := events.head? | throw <| IO.userError "events"
      let probs := TreeScan.balance (Carried.condense a) (events.tail.map Carried.condense)
      let starts := probs.scan (fun a b c => (a c).mul (b c)) (fun a st c => (a c).act (st c))
        (fun _ => Carried.fresh)
      verify "parallel encoder" (serial == e.parallel lane Spot.first tree starts segs)
    -- What the tokens carry follows from twelve states and symbolic distances.
    let mut q := Spot.first
    for ts in tokens do
      let moves := ts.filterMap Op.move
      let after := e.effect ts q
      let symbolic := moves.foldl (fun r m => r.push Origin.new m) unknown
      verify "symbolic distances" (symbolic.map (Origin.value q.recent) == after.recent &&
        walk q.state (moves.map Move.kind) == after.state)
      let own := reads Origin.new q.state unknown moves
      verify "own distances" (own.all fun x => x.1.all (!·.isOld))
      verify "only the first token looks back" (own.tail.all fun x => x.2.all (!·.isOld))
      -- Any other history changes the events of the first four tokens only.
      for other in List.finRange 12 do
        let q' : Spot := {q with state := other,recent := ⟨3,2,5,7⟩}
        let behind (q : Spot) := (e.expand q ts).drop (e.expand q (ts.take 4)).length
        verify "events behind four tokens" (behind q' == behind q)
      q := after
    -- A segment may give several chunks. They are the segments of an encoder that divides less.
    let events := e.scanned lane Spot.first (leftTree (e.effect one) effects) segs
    let pieces := Carried.pieces (divide limit) (fun _ => Carried.fresh) events
    verify "chunks are segments" (pieces.flatten == events.flatten && pieces.length == serial.length
      && serial == Carried.serial (fun es => [pack es]) (fun _ => Carried.fresh) pieces)
    let mut framedAll : Bytes := []
    let mut rest := tokens.flatten.map Op.size
    for (piece,body) in pieces.zip serial do
      let stored := piece.any (·.1 == some .stored)
      let count := if stored then body.length else piece.countP begins
      framedAll := framedAll++framed framedAll.isEmpty stored (rest.take count).sum body
      rest := rest.drop count
      if stored then tally := {tally with stored := tally.stored+1}
    let count (f : Op → Bool) : Nat := tokens.flatten.countP f
    let kinds := [count (· matches .literal _),count (· matches .copy _ _),
      count (· matches .repeated _ _),count (· matches .short)]
    tally := {tally with
      bytes := tally.bytes+size
      segments := tally.segments+segs.length
      chunks := tally.chunks+serial.length
      units := tally.units+1
      packed := tally.packed+framedAll.length
      tokens := List.zipWith (·+·) tally.tokens kinds
      stream := tally.stream++framedAll}
    u := u+size
  let stream := tally.stream++[0]
  let some (out,rest,units) := unitDecoder (lzma 65536) stream | throw <| IO.userError "decoder"
  verify "the decoder reads the parallel encoder" (rest == [] && units == tally.units &&
    out == data.toList)
  verify "the serial decoder agrees"
    ((lzma 65536).stream (stream.length+1) Units.start stream == some (out,[]))
  -- liblzma 5.4.5 reads the stream with this CRC-32 and returns the input.
  verify "the stream that liblzma has read" (CRC.digest stream == 0xD3ECB321)
  return {tally with stream}

/-! ## Cuts within a budget -/

/-- The rule with signed numbers. `left` is what the budget still allows. -/
def decisions (num den : Nat) (segs : List (Nat × Nat)) : List Bool := Id.run do
  let mut left : Int := 0
  let mut out : Array Bool := #[]
  for (size,loss) in segs do
    let cut := (den*loss : Int) ≤ left
    if cut then left := left-den*loss
    left := left+num*size
    out := out.push cut
  return out.toList

open UnitCuts in
/-- The result counts for a share of 1/1000 and losses of up to 30 bytes in 1000: segments,
    units and the longest unit in segments. -/
def budgets : IO (Nat × Nat × Nat) := do
  let mut segments := 0
  let mut units := 0
  let mut longest := 0
  for (num,den) in [(1,1000),(1,100),(3,7),(1,1)] do
    for (least,wide,most) in [(1000,1000,0),(1000,1000,30),(500,2000,9),(64,64,64)] do
      for seed in [:6] do
        let count := 400
        let segs := (List.range count).map fun i =>
          let r := roll (roll (seed*997+i))
          (least+r/1024%(wide-least+1),if i == 0 then 0 else r/65536%(most+1))
        let g := (den*most+num*least-1)/(num*least)
        let cs := cuts num den 0 0 segs
        verify "decisions" (cs == decisions num den segs)
        let bytes := (segs.map (·.1)).sum
        let lost := ((segs.zip cs).map fun (s,c) => if c then s.2 else 0).sum
        verify "the budget holds" (den*lost ≤ num*bytes && account num den 0 0 segs ==
          (bytes,lost))
        let us := chunks num den segs
        let sizes := us.map UnitCuts.bytes
        -- Decisions from numbers that are known early. The bytes are more, the losses are less.
        let real := segs.mapIdx fun i (a,l) => (a+i%7,l-min l (i%3))
        verify "estimates" (den*((real.zip cs).map fun (s,c) => if c then s.2 else 0).sum ≤
          num*(real.map (·.1)).sum)
        verify "units" (us.flatten == cs.zip segs && sizes.sum == bytes &&
          us.length == (cs.tail.countP id)+1 && count/(g+1) ≤ cs.countP id)
        verify "short units" (us.all (·.length ≤ g+1) && sizes.all (· ≤ (g+1)*wide) &&
          sizes.all (least ≤ ·))
        if den == 1000 && most == 30 then
          segments := segments+count
          units := units+us.length
          longest := max longest ((us.map List.length).foldl max 0)
  return (segments,units,longest)

/-! ## Schedules -/

open Workers in
/-- An instance of the scaling theorem. One worker without lanes costs 100 per byte, and the
    phases cost 90, 10, 8 and 2. On long inputs 64 workers are 57 times as fast. -/
example : ∃ K N, ∀ (G : Nat) (c : Costs) (size : Nat → Nat),
    (Rates.mk 90 10 8 2 (2^23) 1000000).Fit (blocks K G) c size size → N ≤ total size K →
    (∀ k < K, size k ≤ total size K/K+1) → ∃ s, (encodePlan (blocks K G) c).Valid 64 s ∧
      57 ≤ speedup (100*total size K) ((encodePlan (blocks K G) c).makespan s) := by
  obtain ⟨K,N,_,fast⟩ := encode_scales (p := 64) (a := 100) (Rates.mk 90 10 8 2 (2^23) 1000000)
    (by decide) (by decide) (ε := 1/64) (by grind)
  refine ⟨K,N,fun G c size fit long even => ?_⟩
  obtain ⟨⟨s,ok,greedy⟩,rate,_⟩ := fast G c size fit long even
  refine ⟨s,ok,Rat.le_trans ?_ (rate s greedy)⟩
  rw [show (Rates.mk 90 10 8 2 (2^23) 1000000).sum = 110 from rfl]
  grind

open Workers in
/-- Simulated schedules of the encoder and the decoder against the bounds. -/
def schedules : IO Nat := do
  let mut count := 0
  let start {J : Type} [BEq J] (xs : List (J × Nat)) (j : J) : Nat := (xs.lookup j).getD 0
  for p in [1,2,3,8] do
    for (lanes,groups,perLane) in [(1,1,1),(1,3,4),(2,2,2),(3,1,2),(3,2,1)] do
      for seed in [:2] do
        let cost (salt top k : Nat) : Nat := (roll (roll (seed*131+salt*17+k)))/4096%(top+1)
        let S : Shape := ⟨lanes,groups,lanes*perLane,(·/perLane),fun k lt =>
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at lt)⟩
        let c : Costs := ⟨fun l g => cost 1 12 (l*groups+g),cost 2 6,cost 3 2,cost 4 5,cost 5 1,
          cost 6 3⟩
        let P := encodePlan S c
        let m : Longest := ⟨12,6,5,3⟩
        for order in [P.jobs,P.jobs.reverse] do
          let s := start (simulate P p order)
          let T := P.makespan s
          verify "greedy encoder" (lawful P p s)
          verify "encoder time" (p*T ≤ P.work+(p-1)*longestChain m S c)
          verify "encoder ceilings" (P.work ≤ p*T && total c.carry S.segments ≤ T &&
            (List.range lanes).all fun l => (List.range groups).all fun g => c.search l g ≤ T)
          let k := S.segments-1
          let t := ((P.jobs.filter fun j => j != .offset k && j != .place k).map
            (P.finish s)).foldl max 0
          verify "encoder latency" (T ≤ t+(c.offset k+c.place k))
          count := count+1
  for p in [1,2,3] do
    for m in [1,2] do
      -- One block per lane, two groups of classes of which one has most of the positions.
      let r : Rates := ⟨2,1,1,0,1,1⟩
      let K := 2*m*p
      let N := 2*m*(p*(r.sum+K*(r.search*r.window+r.step)))
      let size (k : Nat) := N/K+if k < N%K then 1 else 0
      let c : Costs := ⟨fun l g => if g == 0 then size l/3 else 2*(size l+min 1 l)-size l/3,
        size,fun _ => 1,size,fun _ => 0,fun _ => 0⟩
      let P := encodePlan (blocks K 2) c
      let s := start (simulate P p P.jobs)
      verify "encoder scaling" (total size K == N && (m*p > 3 || lawful P p s) &&
        m*p*P.makespan s ≤ (m+1)*r.sum*N)
      -- Units from the budget rule: segments of 20 bytes, losses of 1 byte and a share of 1/40.
      let segs := List.replicate (2*m*(p*3)) (20,1)
      let us := UnitCuts.chunks 1 40 segs
      let D := decodePlan us.length 2 (m*p) (cutSizes 1 40 segs)
      let s := start (simulate D p D.jobs)
      verify "decoder scaling" (2*m*(p*2) ≤ m*p*20 && (m*p > 3 || lawful D p s) &&
        m*p*D.makespan s ≤ (m+1)*(m*p)*(segs.map (·.1)).sum)
      count := count+2
  return count

end Checks.ParallelLZMA

namespace Checks
open ParallelLZMA

def parallelLZMA : IO Unit := do
  let f ← finders
  let c ← carried
  let (least,most) ← meetings
  let (cases,longest) ← carries
  let (units,accepted,rejected) ← streams
  let (tested,outputs) ← windows
  let open_ ← states
  let w ← pipeline
  let (segments,parts,longestUnit) ← budgets
  let plans ← schedules
  verify "both outcomes occur" (f.matched > 0 && f.spoiled > 0 && c.known > 0 && c.open_ > 0 &&
    longest > 20 && accepted > 0 && rejected > 0 && outputs > 1 && w.tokens.all (· > 0) &&
    w.stored > 0 && f.short > 0 && parts < segments && longestUnit > 1)
  IO.println s!"LZMA finder passed {f.inputs} inputs with {f.matched} matches, {f.lanes} lanes, \
    {f.schedules} schedules and {f.cuts} late cuts; a short array that threads share spoils \
    {f.spoiled} positions; BT4 gives {f.joined} matches, {f.short} of them from its tables"
  IO.println s!"LZMA model passed {c.segments} segments with {c.events} events and {c.bytes} \
    bytes, {c.known} known and {c.open_} open effects; the ends meet after {least} to {most} \
    random bits; range coder passed {cases} cases with a carry over {longest} bytes"
  IO.println s!"LZMA2 units passed {units} units of liblzma and {accepted+rejected} damaged \
    streams with {accepted} accepted; one chunk has {outputs} outputs behind {tested} windows; \
    open token lists {open_}"
  IO.println s!"LZMA encoder passed {w.bytes} bytes in {w.segments} segments, {w.chunks} chunks \
    with {w.stored} stored and {w.units} units, {w.tokens} tokens by kind, {w.packed} packed bytes"
  IO.println s!"unit cuts passed, {segments} segments give {parts} units of at most \
    {longestUnit} segments; {plans} LZMA schedules passed"

end Checks
