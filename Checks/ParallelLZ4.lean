import Checks.ParallelDecoding

/-! LZ4 frames: reports of blocks, guessed places, planes for linked parts, joined
segments, checksum lanes and schedules. -/

namespace Checks.ParallelLZ4
open RCompress Wire LZ LZ.Provenance LZ4
open Checks.ParallelDecoding (roll simulate lawful rightTree)

/-- Cut a list behind every element whose bit in `mask` is set. -/
def runsOf {A : Type} (mask : Nat) : List A → List (List A)
  | [] => [[]]
  | a::as => match runsOf (mask/2) as with
    | [] => [[a]]
    | r::rs => if mask%2 = 1 then [a]::r::rs else (a::r)::rs

/-- Start a list at element k. -/
def turn {A : Type} (k : Nat) (xs : List A) : List A := xs.drop k ++ xs.take k

/-! ## Reports -/

/-- Why a loop ended: 0 for a limit and e+1 for error e. -/
def code : Option (Stop Nat) → Option Nat
  | none => none
  | some .limit => some 0
  | some (.error e) => some (e+1)

/-- The serial decoder of independent blocks as a loop over single bytes. It shares no
    definition with the proofs. -/
def loop (limit : Nat) (blocks : List (Bytes × Option Nat)) : Bytes × Option Nat := Id.run do
  let mut out : Array UInt8 := #[]
  for (bytes,error) in blocks do
    for b in bytes do
      if out.size == limit then return (out.toList,some 0)
      out := out.push b
    if let some e := error then return (out.toList,some (e+1))
  return (out.toList,none)

/-- Blocks of at most eight bytes. Most are full, some are short or empty, and some fail. -/
def blocksOf (count seed : Nat) : List (Bytes × Option Nat) := Id.run do
  let mut s := seed
  let mut out : Array (Bytes × Option Nat) := #[]
  for i in [:count] do
    s := roll s
    let kind := (s/65536)%9
    s := roll s
    let some_ := (s/65536)%9
    let n := if kind < 6 then 8 else if kind == 6 then 0 else some_
    let bytes := (List.range n).map fun j => UInt8.ofNat (s/256+16*i+j)
    out := out.push (bytes,if kind == 8 then some i else none)
  return out.toList

/-- Pieces at multiples of the room, moved to the front byte by byte in one buffer. -/
def moves (room : Nat) (buf : Bytes) (sizes : List Nat) : Bytes := Id.run do
  let mut b := ByteArray.mk buf.toArray
  let mut t := 0
  for (n,i) in sizes.zipIdx do
    for j in [:n] do b := b.set! (t+j) (b.get! (i*room+j))
    t := t+n
  return (b.extract 0 t).toList

structure Tally where
  frames : Nat := 0
  complete : Nat := 0
  limited : Nat := 0
  failed : Nat := 0
  /-- Block lists that stand at their guessed places at once. -/
  placed : Nat := 0
  moved : Nat := 0

/-- Every limit and every division into runs for short lists of blocks. -/
def frames : IO Tally := do
  let mut tally : Tally := {}
  for count in [0,1,2,3,5] do
    for seed in [:40] do
      let blocks := blocksOf count (seed*977+count)
      let pieces := blocks.map (·.1)
      let total := pieces.flatten.length
      let f : Bytes × Option Nat → Report Nat := fun b => ⟨b.1,b.2⟩
      -- Blocks that read the last byte in front of them.
      let g : Bytes → Bytes × Option Nat → Report Nat := fun h b =>
        ⟨b.1.map (·+h.getLastD 1),b.2⟩
      for limit in [:total+2] do
        let result := serial f limit blocks
        verify "serial decoder" ((result.bytes,code result.stop) == loop limit blocks)
        let linked := serialFrom g limit [] blocks
        verify "blocks behind known output" (settle limit (reports g [] blocks) == linked)
        verify "a chain of capped reports"
          (serialFrom (fun h b => (g h b).capped limit) limit [] blocks == linked)
        tally := {tally with frames := tally.frames+1}
        match result.stop with
        | none => tally := {tally with complete := tally.complete+1}
        | some .limit => tally := {tally with limited := tally.limited+1}
        | some (.error _) => tally := {tally with failed := tally.failed+1}
        for mask in [:2^(count-1)] do
          let runs := runsOf mask blocks
          let rs := runs.map (work f)
          verify "runs of blocks" (settle limit rs == result)
          verify "capped reports" (settle limit (rs.map (Report.capped limit)) == result)
          verify "reports behind the stop"
            (result.stop.isNone || settle limit (rs ++ [⟨[1,2,3],some 9⟩]) == result)
          verify "runs behind known output"
            (serialFrom (fun h run => joined (reports g h run)) limit [] runs == linked)
          let slots := deliver (List.replicate rs.length none) (turn (limit%3) (numbered 0 rs))
          verify "reports in any order" (slots == rs.map some)
          let (size,stop) := verdict limit 0 (rs.map Report.brief)
          let writes := turn (limit%4) (starts 0 (rs.map Report.bytes)).reverse
          verify "writes in any order"
            (⟨placeAll (List.replicate size 255) writes,stop⟩ == result)
      -- Places before the lengths are known.
      let plan := Guess.blocks 8 pieces
      let guess := Guess.guessed 0 plan
      let real := starts 0 pieces
      for i in [:count] do
        verify "a guessed place is right behind full blocks only"
          ((guess[i]? == real[i]?) == (pieces.take i).all (·.length == 8))
      let buf := placeAll (List.replicate (8*count) 255) (turn (seed%3) guess.reverse)
      let sizes := pieces.map List.length
      verify "moved pieces"
        ((Guess.compact buf 0 0 (sizes.map ((8,·)))).take total == pieces.flatten)
      verify "moves in one buffer" (moves 8 buf sizes == pieces.flatten)
      if guess == real then
        verify "nothing moves" (buf.take total == pieces.flatten)
        tally := {tally with placed := tally.placed+1}
      else tally := {tally with moved := tally.moved+1}
  return tally

/-! ## Linked parts in a small window -/

/-- Random tokens with distances up to `window`. In a wild list some copies reach in front of
    the `front` known bytes. -/
def tokensOf (window longest count seed front : Nat) (wild : Bool) : List Token := Id.run do
  let mut s := seed
  let mut known := front
  let mut out : Array Token := #[]
  for _ in [:count] do
    s := roll s
    if (s/65536)%4 == 0 || known == 0 then
      out := out.push (.lit (UInt8.ofNat (s/1024)))
      known := known+1
    else
      -- Half of the copies look as far back as they can.
      let most := if wild && (s/4096)%8 == 0 then window else min window known
      s := roll s
      let d := if (s/65536)%2 == 0 then most-(s/262144)%(min 4 most) else (s/65536)%most+1
      s := roll s
      let l := 4+(s/65536)%(longest-3)
      out := out.push (.copy d l)
      known := known+l
  return out.toList

/-- The serial decoder of linked blocks behind a dictionary as a loop. It shares no
    definition with the proofs. -/
def linkedLoop (limit : Nat) (dict : Bytes) (blocks : List (List Token × Option Nat)) :
    Bytes × Option Nat := Id.run do
  let mut out : Array UInt8 := dict.toArray
  let limit := limit+dict.length
  let own (out : Array UInt8) : Bytes := out.toList.drop dict.length
  for (ts,error) in blocks do
    for t in ts do
      match t with
      | .lit b =>
        if out.size == limit then return (own out,some 0)
        out := out.push b
      | .copy d l =>
        if d == 0 || out.size < d then return (own out,some 1)
        for _ in [:l] do
          if out.size == limit then return (own out,some 0)
          out := out.push out[out.size-d]!
    if let some e := error then return (own out,some (e+1))
  return (own out,none)

structure Links where
  streams : Nat := 0
  /-- Parts that begin behind a copy that was too far. -/
  restarts : Nat := 0
  /-- Copies that reach in front of the stream and show in the planes only. -/
  missing : Nat := 0
  limited : Nat := 0
  complete : Nat := 0

/-- Short streams with every division into runs, in windows of a few bytes. -/
def links : IO Links := do
  let mut tally : Links := {}
  for (window,n,longest) in [(16,11,9),(16,16,9),(9,1,6),(20,13,7),(12,11,30)] do
    let p : Limits := ⟨window,4,longest⟩
    for seed in [:60] do
      let wild := seed%3 == 0
      let dict : Bytes := (List.range ([0,3,window+2][seed%4]?.getD 0)).map fun i =>
        UInt8.ofNat (200+i)
      -- One stream in four blocks. The third block of some streams fails.
      let ts := tokensOf window longest 12 (seed*7919+window) dict.length wild
      let error : Option Nat := if seed%5 == 0 then some 7 else none
      let blocks : List (List Token × Option Nat) :=
        [(ts.take 2,none),(ts.drop 2 |>.take 4,none),(ts.drop 6 |>.take 3,error),(ts.drop 9,none)]
      let whole := (ts.map Token.size).sum
      -- The rule for the start against every later start.
      for i in [:ts.length] do
        let part := ts.drop i
        let (head,body) := restart n part
        verify "a later start" (head++body == part && decide (Near n 0 body) &&
          (List.range head.length).all fun j => !decide (Near n 0 (part.drop j)))
        if !head.isEmpty then tally := {tally with restarts := tally.restarts+1}
      for mask in [:8] do
        let runs := runsOf mask blocks
        let rs := reports (fun h => runReport p n 0 (dict++h)) [] (runs.map gather)
        let full := reports (fun h => fullReport p window 0 (dict++h)) [] (runs.map gather)
        let tokens := (blocks.map (·.1)).flatten
        verify "chain of parts" (Provenance.linked p n dict
          (runs.map fun run => Provenance.divide n (run.map (·.1)).flatten) ==
            decode p dict tokens)
        for limit in [0,1,whole/2,whole-1,whole,whole+1] do
          let result := serialFrom (fun h => blockReport p 0 (dict++h)) limit [] blocks
          verify "serial decoder of linked blocks"
            ((result.bytes,code result.stop) == linkedLoop limit dict blocks)
          verify "reports from planes" (settle limit rs == result && settle limit full == result)
          verify "workers that stop at the limit" (serialFrom
            (fun h => shortReport p window limit 0 (dict++h)) limit [] (runs.map gather) == result)
          let (size,stop) := verdict limit 0 (rs.map Report.brief)
          verify "parts written in any order" (⟨placeAll (List.replicate size 255)
            (starts 0 (rs.map Report.bytes)).reverse,stop⟩ == result)
          tally := {tally with streams := tally.streams+1}
          match result.stop with
          | none => tally := {tally with complete := tally.complete+1}
          | some .limit => tally := {tally with limited := tally.limited+1}
          | some (.error e) =>
            if e == 0 then tally := {tally with missing := tally.missing+1}
      -- The worker knows the first bytes of the part. Then no copy is too far.
      let known : Bytes := (List.range (window-n)).map UInt8.ofNat
      for length in [0,3,n,window+2] do
        let h : Bytes := (List.range length).map fun i => UInt8.ofNat (100+7*i)
        verify "a start behind known bytes" (decode p (h++known) ts ==
          (pagesFrom p n known ts).bind fun c =>
            if present (n-length) c then some (fillIn (frame n h) c) else none)
  return tally

/-! ## Linked parts in the window of the format -/

/-- What a worker leaves behind: the tokens that wait for the window and the three planes. The
    third plane is empty as long as it would hold zeros only. -/
structure Planes where
  head : Array Token
  low : ByteArray
  high : ByteArray
  top : ByteArray

/-- The dummy windows. They have 65535 entries, and only the third plane tells the first 255 of
    them from others. -/
def dummies : Planes := Id.run do
  let mut low := ByteArray.empty
  let mut high := ByteArray.empty
  let mut top := ByteArray.empty
  for i in [:255] do
    low := low.push (UInt8.ofNat i)
    high := high.push 0
    top := top.push 1
  for i in [:65280] do
    low := low.push (UInt8.ofNat (i%256))
    high := high.push (UInt8.ofNat (1+i/256))
    top := top.push 0
  return ⟨#[],low,high,top⟩

/-- Runs decoded alone as a program on byte arrays. It shares no definition with the proofs. A
    copy that reads one of the first 255 entries of a dummy window starts the third plane, or
    it starts the two planes again behind itself. -/
def workers (three : Bool) (runs : List (List Token)) : Array Planes := Id.run do
  let mut parts : Array Planes := #[]
  for ts in runs do
    let mut head : Array Token := #[]
    let mut body : Array Token := #[]
    let mut low := dummies.low
    let mut high := dummies.high
    let mut top := ByteArray.empty
    for t in ts do
      body := body.push t
      match t with
      | .lit b =>
        low := low.push b
        high := high.push 0
        if !top.isEmpty then top := top.push 0
      | .copy d l =>
        let tooFar := d+255 > low.size && top.isEmpty
        if tooFar && !three then
          head := head ++ body
          body := #[]
          low := dummies.low
          high := dummies.high
        else
          if tooFar then top := dummies.top ++ ⟨Array.replicate (low.size-65535) 0⟩
          for _ in [:l] do
            low := low.push (low.get! (low.size-d))
            high := high.push (high.get! (high.size-d))
          if !top.isEmpty then
            for _ in [:l] do top := top.push (top.get! (top.size-d))
    parts := parts.push ⟨head,low,high,top⟩
  return parts

/-- The chain over the parts. Returns the output behind `h`, the number of parts with a copy
    that is too far and the number of bytes that the chain decodes itself. -/
def chain (h : ByteArray) (parts : Array Planes) : Option (ByteArray × Nat × Nat) := Id.run do
  let n := 65535
  let mut out := h
  let mut special := 0
  let mut serial := 0
  for ⟨head,low,high,top⟩ in parts do
    if head.size > 0 || !top.isEmpty then special := special+1
    for t in head do
      serial := serial+t.size
      match t with
      | .lit b => out := out.push b
      | .copy d l =>
        if d == 0 || d > out.size then return none
        for _ in [:l] do out := out.push (out.get! (out.size-d))
    -- The bytes, the newest 65280 positions and the 255 oldest ones.
    let gone := n-out.size
    let mut table := ByteArray.emptyWithCapacity 65791
    for v in [:256] do table := table.push (UInt8.ofNat v)
    for v in [256:65791] do
      let i := if v < 65536 then v-1 else v-65536
      table := table.push (if i < gone then 0 else out.get! (out.size+i-n))
    for j in [n:low.size] do
      let flag := if top.isEmpty then 0 else (top.get! j).toNat
      let v := (low.get! j).toNat+256*(high.get! j).toNat+65536*flag
      if 256 ≤ v && (if v < 65536 then v-1 else v-65536) < gone then return none
      out := out.push (table.get! v)
  return some (out.extract h.size out.size,special,serial)

def program (three : Bool) (h : ByteArray) (runs : List (List Token)) :
    Option (ByteArray × Nat × Nat) := chain h (workers three runs)

/-- The serial decoder on byte arrays. -/
def plain (h : ByteArray) (ts : List Token) : Option ByteArray := Id.run do
  let mut out := h
  for t in ts do
    match t with
    | .lit b => out := out.push b
    | .copy d l =>
      if d == 0 || d > out.size then return none
      for _ in [:l] do out := out.push (out.get! (out.size-d))
  return some (out.extract h.size out.size)

/-- Bytes without a short period. -/
def noise (count seed : Nat) : ByteArray := Id.run do
  let mut s := seed
  let mut out := ByteArray.emptyWithCapacity count
  for _ in [:count] do
    s := roll s
    out := out.push (UInt8.ofNat (s/65536))
  return out

/-- Distances around the cut-off at every critical offset, and long streams with many copies
    in the last 255 bytes of the window. -/
def distances : IO (Nat × Nat × Nat × Nat) := do
  let bytes (made : Option (ByteArray × Nat × Nat)) : Option Bytes := made.map (·.1.toList)
  let p := limits 65536
  let mut near := 0
  let mut far := 0
  for q in [0,1,2,100,254,255,300] do
    for d in [65279,65280,65281,65279+q,65280+q,65281+q,65534,65535] do
      if d ≤ 65535 then
        let front := (List.range q).map fun i => Token.lit (UInt8.ofNat (3*i))
        let ts := front ++ [.copy d 5,.lit 9,.copy 3 7]
        let fits := decide (d ≤ 65280+q)
        verify "the cut-off" (decide (Near positions 0 ts) == fits &&
          (restart positions ts).1.length == if fits then 0 else q+1)
        if fits then near := near+1 else far := far+1
        for length in [65600,65280,d-q,d-q-1,40] do
          let h := noise length (q+d)
          let serial := plain h ts
          verify "too short a history" (serial.isSome == decide (d ≤ length+q))
          let right := serial.map (·.toList)
          verify "one part on byte arrays"
            (bytes (program false h [ts]) == right && bytes (program true h [ts]) == right)
          -- The proved decoder on lists for a few of them.
          if q ≤ 1 && length+q ≤ d+1 then
            verify "one part" (Provenance.linked p positions h.toList
              [Provenance.divide positions ts] == right)
            let one : BlockTokens Nat := (ts,some 5)
            let report := blockReport p 0 h.toList one
            verify "report of one part" (report.error == some (if serial.isSome then 5 else 0) &&
              runReport p positions 0 h.toList one == report &&
              fullReport p 65535 0 h.toList one == report)
  -- Long streams. The second kind has no copy above 65280 and so no later start.
  let mut later := 0
  let mut serial := 0
  for seed in [:6] do
    let most := if seed%2 == 0 then 65535 else 65280
    let h := noise (if seed < 4 then 65535 else 1000) seed
    let ts := tokensOf most 60 4000 (seed+1) h.size false
    let some out := plain h ts | throw <| IO.userError "long stream"
    for width in [100,1000,5000] do
      let runs := (List.range (4000/width+1)).map fun i => (ts.drop (i*width)).take width
      let some (made,parts,own) := program false h runs | throw <| IO.userError "long parts"
      verify "long stream" (made.toList == out.toList && (most == 65535 || parts == 0))
      later := later+parts
      serial := serial+own
      let some (made,parts,own) := program true h runs | throw <| IO.userError "three planes"
      verify "long stream in three planes"
        (made.toList == out.toList && own == 0 && (most == 65535 || parts == 0))
  -- Every copy uses the largest distance. With two planes the chain decodes everything, with
  -- three planes nothing.
  let h := noise 65535 9
  let ts := List.replicate 200 (Token.copy 65535 4)
  let right := (plain h ts).map (·.toList)
  let runs := runsOf (2^50+2^100) ts
  verify "no good start"
    ((program false h runs).map (fun x => (x.1.toList,x.2)) == right.map ((·,3,800)) &&
      (program true h runs).map (fun x => (x.1.toList,x.2)) == right.map ((·,3,0)))
  return (near,far,later,serial)

/-! ## Segments of one block -/

/-- Text with repeats, runs and some noise. -/
def text (count seed : Nat) : Array UInt8 := Id.run do
  let words := #["block","worker","of the","aaaaaaaaaaaaaaaaaaaaaaaa","frame","x","abcabcabcabc"]
  let mut s := seed
  let mut out : Array UInt8 := #[]
  while out.size < count do
    s := roll s
    out := out ++ words[(s/65536)%words.size]!.toUTF8.toList.toArray
    if (s/1024)%3 == 0 then out := out.push (UInt8.ofNat (s/2048))
  return out.extract 0 count

/-- A greedy parser of the segment from a to b. It may copy from the 64 bytes in front of
    every position. With `strict` it keeps the end rules as if the segment were the last. -/
def parse (data : Array UInt8) (strict : Bool) (a b : Nat) : Parse := Id.run do
  let mut sequences : Array Sequence := #[]
  let mut literals : Array UInt8 := #[]
  let mut i := a
  let stop := if strict then b-5 else b
  while i < b do
    let mut best := 0
    let mut from_ := 0
    if !strict || i+12 ≤ b then
      for d in [1:min i 64+1] do
        let mut l := 0
        while i+l < stop && data[i+l]! == data[i+l-d]! do l := l+1
        if l > best then
          best := l
          from_ := d
    if 4 ≤ best then
      sequences := sequences.push ⟨literals.toList,from_,best⟩
      literals := #[]
      i := i+best
    else
      literals := literals.push data[i]!
      i := i+1
  return ⟨sequences.toList,literals.toList⟩

/-- A decoder of stored bytes. It shares no definition with the proofs. -/
def unpack (h block : ByteArray) : Option ByteArray := Id.run do
  let mut out := h
  let mut i := 0
  for _ in [:block.size+1] do
    if i ≥ block.size then return none
    let m := (block.get! i).toNat
    i := i+1
    let mut n := m/16
    if n == 15 then
      for _ in [i:block.size] do
        let b := (block.get! i).toNat
        i := i+1
        n := n+b
        if b < 255 then break
    if i+n > block.size then return none
    out := out ++ block.extract i (i+n)
    i := i+n
    if i == block.size then return some (out.extract h.size out.size)
    if i+2 > block.size then return none
    let d := (block.get! i).toNat+256*(block.get! (i+1)).toNat
    i := i+2
    let mut l := m%16
    if l == 15 then
      for _ in [i:block.size] do
        let b := (block.get! i).toNat
        i := i+1
        l := l+b
        if b < 255 then break
    if d == 0 || d > out.size then return none
    for _ in [:l+4] do out := out.push (out.get! (out.size-d))
  return none

/-- The end rules of a block in numbers. -/
def ends (a : Parse) : Bool := match a.sequences.getLast? with
  | none => true
  | some s => 5 ≤ a.tail.length && 12 ≤ s.length+a.tail.length

structure Joins where
  blocks : Nat := 0
  bare : Nat := 0
  flush : Nat := 0
  /-- Blocks that break the end rules because no segment keeps them. -/
  broken : Nat := 0

/-- Segments of all sizes joined in several trees. -/
def segments : IO Joins := do
  let mut tally : Joins := {}
  for seed in [:30] do
    let size := 40+37*seed
    let data := text size (seed+3)
    let input := data.toList
    for widths in [[size],[7],[1,2,3],[13,40],[25,3,60,11],[64]] do
      -- Cut points from repeated widths.
      let mut cuts : Array Nat := #[0]
      for i in [:size] do
        let next := cuts.back!+widths[i%widths.length]!
        if next < size then cuts := cuts.push next
      let bounds := cuts.toList.zip (cuts.toList.drop 1 ++ [size])
      let count := bounds.length
      let last := (bounds.getLastD (0,0)).2-(bounds.getLastD (0,0)).1
      for strict in [0,1,2] do
        -- Strict for no segment, for the last one if it is long enough, or for all.
        let parses := bounds.zipIdx.map fun ((a,b),i) =>
          parse data (strict == 2 || (strict == 1 && (i+1 == count || last < 12))) a b
        let whole := joinAll parses
        tally := {tally with
          blocks := tally.blocks+1
          bare := tally.bare+(parses.filter (·.sequences.isEmpty)).length
          flush := tally.flush+(parses.filter (·.tail.isEmpty)).length}
        verify "one serial pass" (pass [] parses == whole)
        verify "the same tokens" (collect (parses.map Parse.tokens).flatten == whole)
        let first := parses.headD .empty
        let trees := [TreeScan.balance first (parses.drop 1),rightTree first (parses.drop 1)]
        verify "trees of joins"
          (trees.all fun t => t.leaves == parses && t.fold Parse.join == whole)
        verify "the joined block is the input"
          ((plain .empty whole.tokens).map (·.toList) == some input)
        let wire := whole.wire
        verify "a reader gets the sequences back" (readAll wire == some whole)
        verify "a decoder of the bytes"
          ((unpack .empty ⟨wire.toArray⟩).map (·.toList) == some input)
        let writes := turn (seed%5) (starts 0 (pieces [] parses)).reverse
        verify "segments written in any order"
          (placeAll (List.replicate wire.length 255) writes == wire)
        if strict == 0 then
          if !ends whole then tally := {tally with broken := tally.broken+1}
        else verify "end rules" (ends whole)
        -- The bytes of the second segment behind its first length fields.
        if let a::b::_ := parses then
          if let s::_ := b.sequences then
            let own := b.wire.drop (opening s.literals.length (s.length-4)).length
            verify "a join copies the rest" ((a.join b).wire.drop
              ((a.join b).wire.length-own.length) == own)
  return tally

/-! ## Checksums -/

/-- Bytes from hexadecimal digits. -/
def hex (digits : String) : Bytes := Id.run do
  let value (c : Char) : Nat :=
    if c.isDigit then c.toNat-'0'.toNat else c.toNat-'a'.toNat+10
  let mut out : Array UInt8 := #[]
  let mut high : Option Nat := none
  for c in digits.toList do
    match high with
    | none => high := some (value c)
    | some v =>
      out := out.push (UInt8.ofNat (16*v+value c))
      high := none
  return out.toList

/-- Known values, wrong guesses and maps that are not affine. -/
def checksums : IO Nat := do
  let ascii (s : String) : Bytes := s.toUTF8.toList
  for (input,value) in [(([] : Bytes),(0x02CC5D05 : UInt32)),(ascii "a",0x550D7456),
      (ascii "abc",0x32D153FF),(ascii "Nobody inspects the spammish repetition",0xE2293B2F),
      ((List.range 100).map UInt8.ofNat,0x7F89BA44),(List.replicate 1000 0,0x7F288CD0)] do
    verify "xxh32" (XXH32.hash input == value)
  let mut probes := 0
  for count in [1,2,3,5,16,64,300] do
    for seed in [:12] do
      let ws := XXH32.words (noise (4*count) (seed*31+count)).toList
      let s := UInt32.ofNat (roll (seed+count))
      let t := XXH32.run s ws
      verify "back to the start" (XXH32.undo t ws == s)
      for bit in [:32] do
        verify "a wrong start stays wrong" (XXH32.run (s ^^^ (1 <<< UInt32.ofNat bit)) ws != t)
      -- An affine map takes a step of k states to k times the step of one state.
      let step (k : UInt32) : UInt32 := XXH32.run k ws-XXH32.run 0 ws
      verify "not affine" ((List.range 32).any fun j =>
        let k : UInt32 := 1 <<< UInt32.ofNat j
        step k != k*step 1)
      probes := probes+1
  let input := (noise 333 1).toList
  for cut in [0,16,160,320] do
    let (front,back) := (input.take cut,input.drop cut)
    let lanes := XXH32.stripes XXH32.base (XXH32.words front)
    verify "a later piece needs the lanes" (XXH32.finish input.length
      (XXH32.stripes lanes (XXH32.words back)) (back.drop (16*(back.length/16))) ==
        XXH32.hash input)
  return probes

/-- Frames from the lz4 command line program, version 1.9.4. -/
def reference : IO Unit := do
  -- One block with checksums of the block and of the content.
  let block := hex <| "f3124f6e6520776f726b6572206465636f646573206f6e6520626c6f636b2e2054776f1e0013"
    ++ "731f00422074776f1e00bc732c20616e64206d616e79240001140001430044732e204e4300d320776169"
    ++ "747320666f722074686300a073206f6620616e6f74682000018800962c20626563617573658900c5206e"
    ++ "65766572206e656564732e0060626c6f636b2e"
  let content := "One worker decodes one block. Two workers decode two blocks, and many workers "
    ++ "decode many blocks. No worker waits for the blocks of another worker, because one block "
    ++ "never needs another block."
  let content := content.toUTF8.toList
  verify "block checksum" (XXH32.hash block == 0xA617EC05)
  verify "content checksum" (XXH32.hash content == 0x8D53119C)
  let some read := readAll block | throw <| IO.userError "reference block"
  verify "reference block" (decode (limits 65536) [] read.tokens == some content && ends read)
  -- Four bits of the last sequence have no meaning. The program and the model write zeros.
  verify "the same bytes" (read.wire == block)
  -- Two linked blocks of a file with period 40. The second one begins with the distance
  -- 65520, which is too far for two planes at the start of a part.
  let period := hex <| "82b70eee7f1a5039bef07ec2347f066ed08f5dc7512447e3404300026b6e545594a06568"
    ++ "5d64c498"
  let one := hex "ff19" ++ period ++ hex "2800" ++ List.replicate 256 255 ++ hex "c050c2347f066e"
  let two := hex "0ff0ffff7950c2347f066e"
  let some first := unpack .empty ⟨one.toArray⟩ | throw <| IO.userError "first linked block"
  let some second := unpack first ⟨two.toArray⟩ | throw <| IO.userError "second linked block"
  let whole := first ++ second
  verify "linked reference blocks" (first.size == 65536 && whole.size == 65936 &&
    (List.range whole.size).all fun i => whole.get! i == period[i%40]!)
  verify "their content checksum" (XXH32.hash whole.toList == 0x01748F6A)
  let some read := readAll two | throw <| IO.userError "second linked block"
  let part := Provenance.divide positions read.tokens
  verify "a start behind the first copy" (part.head == [.copy 65520 395] && part.body.length == 5)
  verify "the second block as a part" (Provenance.linked (limits 65536) positions
    (retain 65535 first.toList) [part] == some second.toList)
  let runs := (readAll one).toList.map Parse.tokens ++ [read.tokens]
  verify "both blocks as parts"
    ((program false .empty runs).map (fun x => (x.1.toList,x.2)) == some (whole.toList,1,395) &&
      (program true .empty runs).map (fun x => (x.1.toList,x.2)) == some (whole.toList,1,0))
  -- In a longer file with this period full blocks of these two kinds take turns.
  let byte (i : Nat) : Token := .lit period[i%40]!
  let kind (k : Nat) : List Token :=
    let start := 65536*k
    (if k%2 == 0 then (List.range 40).map (fun i => byte (start+i)) ++ [.copy 40 65491]
      else [.copy 65520 65531]) ++ (List.range 5).map fun i => byte (start+65531+i)
  verify "the first kind" (kind 0 == (runs.headD []))
  let blocks := (List.range 16).map kind
  let some whole := plain .empty blocks.flatten | throw <| IO.userError "a longer file"
  -- With one block for each part the chain decodes half of the file, with four none of it.
  for (width,parts,serial) in [(1,8,524248),(3,3,196593),(4,0,0)] do
    let runs := (List.range (16/width+1)).map fun i => ((blocks.drop (i*width)).take width).flatten
    let some two := program false .empty runs | throw <| IO.userError "two planes"
    let some three := program true .empty runs | throw <| IO.userError "three planes"
    verify "a file with a short period" (two.1.data == whole.data && two.2 == (parts,serial) &&
      three.1.data == whole.data && three.2 == (parts,0))

/-! ## Schedules -/

open Workers in
/-- Simulated schedules against the bounds. -/
def times : IO Nat := do
  let mut count := 0
  let start {J : Type} [BEq J] (xs : List (J × Nat)) (j : J) : Nat := (xs.lookup j).getD 0
  for p in [1,2,3,5,8] do
    for K in [1,2,3,6,9] do
      for seed in [:3] do
        let size (salt k : Nat) : Nat := (roll (roll (seed*131+salt*17+k)))/4096%7
        -- Independent blocks of at most S bytes.
        let sizes := (List.range K).map (size 1)
        let (d,S) := (3,6)
        let P := blockPlan d sizes
        for order in [P.jobs,P.jobs.reverse] do
          let s := start (simulate P p order)
          verify "independent blocks" (lawful P p s &&
            p*P.makespan s ≤ d*sizes.sum+(p-1)*(d*S))
          count := count+1
        -- The checksum of the content takes the blocks in order.
        let h := seed+1
        let P := checkedPlan K d h (size 1)
        for order in [P.jobs,P.jobs.reverse] do
          let s := start (simulate P p order)
          let T := P.makespan s
          let N := total (size 1) K
          verify "a chain of checksums" (lawful P p s && h*N ≤ T &&
            p*T ≤ (d+p*h)*N+(p-1)*(d*S) && (p*h < d || T ≤ 2*(h*N)+d*S))
          verify "the ceiling" (T == 0 || h*((d+h)*N) ≤ (d+h)*T)
          count := count+1
        -- Linked blocks with a few heads. Jobs of the first k parts are preferred.
        let head (k : Nat) : Nat := if (k+seed)%4 == 0 then size 2 k else 0
        let (tau,c,dc,rc) := (2,1,2,1)
        let P := linkedPlan K tau c dc rc head (size 3)
        let k := K/2
        let urgent (ended : Step → Bool) (j : Step) : Bool :=
          (chainPlan k (fun _ => 0) (fun _ => 0) fun _ => 0).jobs.contains j &&
            (P.needs j).all ended
        let s := start (simulate P p P.jobs.reverse urgent)
        let chain := K*tau+c*total head K
        verify "linked blocks" (lawful P p s && chain ≤ P.makespan s && p*P.makespan s ≤
          (dc+rc)*total (size 3) K+chain+(p-1)*((dc+rc)*S+chain))
        let front := (dc+rc)*total (size 3) k+(k*tau+c*total head k)
        verify "the front first" ((List.range k).all fun i =>
          [Step.decode i,.window i,.resolve i].all fun j => P.finish s j ≤ front)
        count := count+1
  return count

/-! ## One number for a symbol -/

/-- Streams in a window of 300 bytes, whose 257 oldest positions share a number, in runs of
    several lengths. Counts the windows that come from the numbers, those that have to come
    from the output, and the streams that end with an error. -/
def numbers : IO (Nat × Nat × Nat) := do
  let p : Limits := ⟨300,4,60⟩
  let mut own := 0
  let mut shared := 0
  let mut failed := 0
  for seed in [:24] do
    let h := noise ([0,40,300,333][seed%4]?.getD 0) (seed+1)
    -- The 43 newest positions have numbers of their own.
    let reach := if seed%8 < 4 then 300 else 43
    let ts := tokensOf reach 60 24 (seed*7919+5) h.size (seed%6 == 0)
    let serial := (plain h ts).map (·.toList)
    if serial.isNone then failed := failed+1
    for mask in [0,0x800,0x8080,0x888888] do
      let runs := runsOf mask ts
      verify "windows from numbers"
        (second p h.size (frame 300 h.toList) runs == serial)
      for run in runs do
        if let some cs := codes p 300 run then
          verify "numbers of two bytes" (cs.all (· < 65536))
          if 256 ∈ codeTail 300 cs then shared := shared+1 else own := own+1
  return (own,shared,failed)

end Checks.ParallelLZ4

namespace Checks
open ParallelLZ4

def parallelLZ4 : IO Unit := do
  let t ← frames
  let l ← links
  let (near,far,later,serial) ← distances
  let j ← segments
  let probes ← checksums
  reference
  let schedules ← times
  let (own,shared,failed) ← numbers
  verify "all outcomes occur" (t.complete > 0 && t.limited > 0 && t.failed > 0 && t.placed > 0 &&
    t.moved > 0 && l.restarts > 0 && l.missing > 0 && l.limited > 0 && l.complete > 0 && near > 0 &&
    far > 0 && later > 0 && j.bare > 0 && j.flush > 0 && j.broken > 0 && own > 0 && shared > 0 &&
    failed > 0)
  IO.println s!"checked {t.frames} block frames ({t.limited} end at the limit, {t.failed} with an \
    error, {t.moved} block lists move), {l.streams} linked frames ({l.missing} with a copy in \
    front of the stream), {near+far} distances at the cut-off ({far} too far), {later} later \
    starts with {serial} serial bytes, {j.blocks} joined blocks ({j.bare} segments without \
    copies, {j.flush} without a tail), {probes} checksum lanes, {schedules} schedules, \
    {own} windows from single numbers and {shared} with a shared one"

end Checks
