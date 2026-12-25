import Checks.ParallelDecoding

/-! One Zstandard stream on many workers: repeat offsets, groups, planes, tables, segments,
    frames that stand alone and the cost model. -/

namespace Checks.ParallelZstandard
open RCompress Wire LZ LZ.Shared Zstd Zstd.Parallel
open ParallelDecoding (roll simulate lawful rightTree)

/-! ## A worked example -/

/-- Three groups of one block each: raw data, a block that copies from it, and a block that
    copies what the second one copied. -/
def story : List (List Body) :=
  [[⟨[97,98,99,100,101],[]⟩],[⟨[120],[⟨0,1,3⟩,⟨1,2,3⟩]⟩],[⟨[],[⟨0,2,4⟩,⟨0,3,3⟩]⟩]]

/-- "abcde", "bcdxxxx" and "ebcdxxx". -/
def ending : Bytes := [97,98,99,100,101,98,99,100,120,120,120,120,101,98,99,100,120,120,120]

example : perform ⟨64,[],.rfc⟩ 64 initial [] story.flatten = some (ending,⟨7,8,1⟩) := by
  decide +kernel

/-- Offset value 1 without literals is the second offset, value 2 with a literal too. -/
example : draft 64 [⟨[120],[⟨0,1,3⟩,⟨1,2,3⟩]⟩] = some
    ⟨[.lits [],.copy (.second 0) 3,.lits [120],.copy (.first 0) 3,.lits []],
      ⟨.first 0,.second 0,.third 0,nothing⟩⟩ := by decide +kernel

/-- Value 2 without literals is the third offset. Value 3 is the offset before it minus one,
    and the group fails unless that offset is at least 2. -/
example : draft 64 [⟨[],[⟨0,2,4⟩,⟨0,3,3⟩]⟩] = some
    ⟨[.lits [],.copy (.third 0) 4,.lits [],.copy (.third 1) 3,.lits []],
      ⟨.third 1,.third 0,.first 0,⟨0,0,2⟩⟩⟩ := by decide +kernel

/-- The third group before anything in front of it is final. Its bytes at 13, 14 and 15
    refer to the second group, whose bytes refer to the first one. -/
example : drafted (byteAt (ending.take 12)) (fun _ => 0) 12 [.copy 8 4,.copy 7 3] =
    [.at 4,.at 5,.at 6,.at 7,.at 9,.at 10,.at 11] := by decide +kernel

/-- The second group in the same situation. Position 5 refers to position 1, so position 13 is
    the end of a chain over both groups. -/
example : drafted (byteAt (ending.take 5)) (fun _ => 0) 5 [.lits [],.copy 4 3,.lits [120],.copy 1 3]
    = [.at 1,.at 2,.at 3,.byte 120,.byte 120,.byte 120,.byte 120] := by decide +kernel

/-- With the first group final and the second one not, one byte is known. -/
example : drafted (byteAt (ending.take 12)) (fun _ => 5) 12 [.copy 8 4,.copy 7 3] =
    [.byte 101,.at 5,.at 6,.at 7,.at 9,.at 10,.at 11] := by decide +kernel

example : fill (byteAt (ending.take 12)) [.at 4,.at 5,.at 6,.at 7,.at 9,.at 10,.at 11] =
    [101,98,99,100,120,120,120] := by decide +kernel

/-- The two planes with base 0, first without final output and then with the first group. -/
example : (lowPlane (byteAt (ending.take 12)) (fun _ => 0) 0 12 [.copy 8 4,.copy 7 3],
    highPlane (fun _ => 0) 0 12 [.copy 8 4,.copy 7 3]) =
      ([4,5,6,7,9,10,11],[256,256,256,256,256,256,256]) ∧
    (lowPlane (byteAt (ending.take 12)) (fun _ => 5) 0 12 [.copy 8 4,.copy 7 3],
      highPlane (fun _ => 5) 0 12 [.copy 8 4,.copy 7 3]) =
        ([101,5,6,7,9,10,11],[0,256,256,256,256,256,256]) := by decide +kernel

example : assemble places (fun _ _ => 0) ⟨64,[],.rfc⟩ 64 initial [] story =
    some (ending,⟨⟨7,8,1⟩,19⟩) := by decide +kernel

/-- A first offset of 1 minus one is invalid. Both sides fail. -/
example : perform ⟨64,[],.rfc⟩ 64 initial [1,2,3] [⟨[],[⟨0,3,3⟩]⟩] = none ∧
    assemble places (fun _ _ => 0) ⟨64,[],.rfc⟩ 64 initial [1,2,3] [[⟨[],[⟨0,3,3⟩]⟩]] = none := by
  decide +kernel

/-! ## Repeat offsets -/

/-- Every list of n sequences over two literal lengths and six offset values. -/
def scripts : Nat → List (List Sequence)
  | 0 => [[]]
  | n+1 => (scripts n).flatMap fun qs => [0,1].flatMap fun l =>
      [0,1,2,3,4,7].map fun v => ⟨l,v,3⟩::qs

def fate (qs : List Sequence) : Fate :=
  qs.foldl (fun m q => m.bind fun e => Fate.step e q.literals q.offset) (some .unit)

/-- Every short list, every cut and several start offsets. Returns the number of lists, of
    those that fail for all offsets and of those whose failure depends on the offsets. -/
def offsets : IO (Nat × Nat × Nat) := do
  let starts : List Repeats := [⟨1,4,8⟩,⟨1,1,1⟩,⟨2,1,3⟩,⟨3,2,1⟩,⟨5,5,5⟩,⟨2,2,9⟩,⟨9,1,2⟩]
  let mut count := 0
  let mut never := 0
  let mut depends := 0
  for n in [:4] do
    for qs in scripts n do
      let whole := fate qs
      let serial (r : Repeats) : Option Repeats :=
        qs.foldlM (fun r q => resolve r q.literals q.offset) r
      verify "offsets behind a group" (starts.all fun r => whole.act (some r) == serial r)
      for i in [:n+1] do
        verify "offsets combine" (Fate.mul (fate (qs.take i)) (fate (qs.drop i)) == whole)
      count := count+1
      if whole.isNone then never := never+1
        else if starts.any fun r => (serial r).isNone then depends := depends+1
  let singles := scripts 1
  for a in singles do
    for b in singles do
      for c in singles do
        verify "associative" (Fate.mul (Fate.mul (fate a) (fate b)) (fate c) ==
          Fate.mul (fate a) (Fate.mul (fate b) (fate c)))
  return (count,never,depends)

/-! ## Groups of random blocks -/

/-- Blocks behind a history. In a wild list some blocks break a rule. -/
def randomBodies (c : Context) (h : Bytes) (limit count seed : Nat) (wild : Bool) :
    List Body := Id.run do
  let mut s := seed
  let mut done : Bytes := h
  let mut r := initial
  let mut out : Array Body := #[]
  for _ in [:count] do
    let mut seqs : Array Sequence := #[]
    let mut size := 0
    for _ in [:roll (s/7)%5] do
      s := roll s
      let l := (s/65536)%3
      s := roll s
      let reach := c.dictionary.length+done.length+size+(if wild then 3 else 0)
      let v := if (s/65536)%5 < 3 then (s/4096)%3+1 else 4+(s/1024)%(reach+1)
      s := roll s
      seqs := seqs.push ⟨l,v,if wild && (s/2048)%29 == 0 then 2 else 3+(s/65536)%6⟩
      size := size+l+3
    s := roll s
    let extra := (s/65536)%3
    let pool := (List.range ((seqs.toList.map Sequence.literals).sum+extra)).map
      fun i => UInt8.ofNat (s/256+7*i)
    let body : Body := ⟨pool,seqs.toList⟩
    match execute c r done pool limit seqs.toList with
    | some (a,t) =>
      out := out.push body
      done := done++a
      r := t
    | none =>
      if wild && (s/64)%3 == 0 then out := out.push body
      else
        out := out.push ⟨pool,[]⟩
        done := done++pool
  return out.toList

/-- Cut behind every element whose bit in `mask` is set. -/
def divide {α : Type} (mask : Nat) : List α → List (List α)
  | [] => [[]]
  | t::ts => match divide (mask/2) ts with
    | [] => [[t]]
    | a::as => if mask%2 = 1 then [t]::a::as else (t::a)::as

/-- A tree over the groups that hangs to one side. -/
def comb (left : Bool) (x : Option Place) :
    List (Option Summary) → List (Option Place) × Option Place
  | [] => ([],x)
  | m::ms => treePlaces
      (if left then ms.foldl (fun t m => .node t (.leaf m)) (.leaf m) else rightTree m ms) x

structure Tally where
  divisions : Nat := 0
  accepted : Nat := 0
  rejected : Nat := 0
  /-- Rejected although every group can be drafted. -/
  late : Nat := 0
  references : Nat := 0
  /-- References that lead to a reference of an earlier group. -/
  chains : Nat := 0

/-- Symbols of all groups when nothing in front of a group is final. -/
def marks (c : Context) (r : Repeats) (h : Bytes) (groups : List (List Body)) (limit : Nat) :
    List Mark := Id.run do
  let some ds := groups.mapM (draft limit) | return []
  let some gs := arriveAll c (places (some ⟨r,h.length⟩) (ds.map fun d => some d.summary)).1 ds
    | return []
  let mut out : List Mark := []
  for is in gs do
    let start := c.dictionary.length+h.length+out.length
    out := out ++ drafted (fun _ => 0) (fun _ => c.dictionary.length+h.length) start is
  return out

/-- The same steps as a program on arrays. It shares no definition with the proved decoder
    but the type of a block. The groups are executed from the last one to the first one, and
    every group is filled from its last byte to its first one. -/
def program (window : Nat) (inclusive : Bool) (limit : Nat) (h : ByteArray)
    (groups : List (List Body)) : Option (ByteArray × Nat × Nat × Nat) := Id.run do
  -- An offset is (k,m): the constant m for k = 0, otherwise offset k of the start minus m.
  let mut parts : Array (Array (Bytes × Option ((Nat × Nat) × Nat)) ×
    Array (Nat × Nat) × (Nat × Nat × Nat) × Nat) := #[]
  for g in groups do
    let mut rep : Array (Nat × Nat) := #[(1,0),(2,0),(3,0)]
    let mut least := (0,0,0)
    let mut cmds : Array (Bytes × Option ((Nat × Nat) × Nat)) := #[]
    let mut size := 0
    for b in g do
      let mut pool := b.pool
      let mut made := b.pool.length
      for q in b.seqs do
        if q.length < 3 || q.length > 131074 || q.literals > pool.length || q.offset == 0 then
          return none
        if q.offset > 3 then rep := #[(0,q.offset-3),rep[0]!,rep[1]!]
        else
          let slot := if q.literals == 0 then q.offset+1 else q.offset
          if slot == 2 then rep := #[rep[1]!,rep[0]!,rep[2]!]
          else if slot == 3 then rep := #[rep[2]!,rep[0]!,rep[1]!]
          else if slot == 4 then
            let (k,m) := rep[0]!
            if k == 0 then
              if m < 2 then return none
              rep := #[(0,m-1),rep[0]!,rep[1]!]
            else
              let (x,y,z) := least
              least := if k == 1 then (max x (m+2),y,z) else if k == 2 then (x,max y (m+2),z)
                else (x,y,max z (m+2))
              rep := #[(k,m+1),rep[0]!,rep[1]!]
        cmds := cmds.push (pool.take q.literals,some (rep[0]!,q.length))
        pool := pool.drop q.literals
        made := made+q.length
      if made > limit then return none
      cmds := cmds.push (pool,none)
      size := size+made
    parts := parts.push (cmds,rep,least,size)
  -- The scan, one group after another.
  let mut places : Array (Nat × Nat × Nat × Nat) := #[]
  let mut now := (1,4,8)
  let mut position := h.size
  let pick (now : Nat × Nat × Nat) (x : Nat × Nat) : Nat :=
    match x.1 with
    | 0 => x.2
    | 1 => now.1-x.2
    | 2 => now.2.1-x.2
    | _ => now.2.2-x.2
  for (_,rep,least,size) in parts do
    places := places.push (position,now)
    if now.1 < least.1 || now.2.1 < least.2.1 || now.2.2 < least.2.2 then return none
    now := (pick now rep[0]!,pick now rep[1]!,pick now rep[2]!)
    position := position+size
  let total := position
  -- Private execution on two planes, from the last group to the first one.
  let mut planes : Array (ByteArray × Array UInt16 × Nat) :=
    Array.replicate parts.size (.empty,#[],0)
  for back in [:parts.size] do
    let i := parts.size-1-back
    let (cmds,_,_,_) := parts[i]!
    let (start,at_) := places[i]!
    let base := (start-window)/65536*65536
    let mut v := ByteArray.empty
    let mut g : Array UInt16 := #[]
    for (lits,copy) in cmds do
      for b in lits do
        v := v.push b
        g := g.push 0
      if let some (x,n) := copy then
        let d := pick at_ x
        let written := start+v.size
        if d == 0 || d > written || d > window || (d == window && !inclusive) then return none
        for _ in [:n] do
          if d ≤ v.size then
            g := g.push g[g.size-d]!
            v := v.push (v.get! (v.size-d))
          else
            let p := start+v.size-d
            -- The history is final, nothing behind it is.
            if p < h.size then
              v := v.push (h.get! p)
              g := g.push 0
            else
              v := v.push (UInt8.ofNat ((p-base)%256))
              g := g.push (UInt16.ofNat (256+(p-base)/256))
    planes := planes.set! i (v,g,base)
  -- The final output, group by group.
  let mut out := h
  for _ in [h.size:total] do out := out.push 170
  for i in [:parts.size] do
    let (v,g,base) := planes[i]!
    let (start,_) := places[i]!
    for back in [:v.size] do
      let j := v.size-1-back
      let high := (g[j]!).toNat
      let low := (v.get! j).toNat
      -- Piece 0 is the identity, piece k holds the output from base+65536*(k-1) on.
      let inside := high%256*256+low
      let b := if high/256 == 0 then UInt8.ofNat inside
        else out.get! (base+65536*(high/256-1)+inside)
      out := out.set! (start+j) b
  return some (out.extract h.size total,now)

/-- Every division of short block lists into groups, with every scan and several frontiers. -/
def divisions : IO Tally := do
  let mut tally : Tally := {}
  let contexts : List Context := [⟨64,[],.rfc⟩,⟨16,[],.inclusive⟩,⟨12,[1,2,3,4,5,6,7,8,9],.rfc⟩,
    ⟨30,[9,9,8],.inclusive⟩]
  for c in contexts do
    for (length,count) in [(0,5),(9,5),(3,4)] do
      for seed in [:12] do
        for wild in [false,true] do
          let h : Bytes := (List.range length).map fun i => UInt8.ofNat (37*i+seed)
          let bodies := randomBodies c h 40 count (seed*7919+length+c.window) wild
          let w := c.window+c.dictionary.length
          let serial := (perform c 40 initial h bodies).map (Place.behind h)
          if serial.isSome then tally := {tally with accepted := tally.accepted+1}
            else tally := {tally with rejected := tally.rejected+1}
          verify "tame blocks are accepted" (wild || serial.isSome)
          let edges : List (Nat → Nat → Nat) := [fun _ _ => 0,fun _ _ => 1000000,
            fun i j => roll (31*i+j+seed)%60]
          for mask in [:2^(count-1)] do
            let groups := divide mask bodies
            verify "divide" (groups.flatten == bodies)
            verify "claims" (groups.all fun g => (draft 40 g).all fun d =>
              span d.items ≤ 40*g.length &&
                decide (Fate.Small (copies (g.flatMap Body.items)) d.effect))
            for f in edges do
              verify "chain" (assemble places f c 40 initial h groups == serial)
              verify "two planes" (assembleWith (commitPlanes w) places f c 40 initial h groups ==
                serial)
            let f := edges[mask%3]!
            verify "balanced tree" (assemble balanced f c 40 initial h groups == serial)
            verify "left tree" (assemble (comb true) f c 40 initial h groups == serial)
            verify "right tree" (assemble (comb false) f c 40 initial h groups == serial)
            tally := {tally with divisions := tally.divisions+1}
            if c.dictionary == [] then
              verify "array program" ((program c.window (c.rule matches .inclusive) 40 ⟨h.toArray⟩
                groups).map (fun (a,b,d,e) => (a.toList,(⟨b,d,e⟩ : Repeats))) ==
                  serial.map fun x => (x.1,x.2.repeats))
          -- Every block is a group.
          let groups := divide (2^count) bodies
          if serial.isNone && (bodies.mapM fun b => draft 40 [b]).isSome then
            tally := {tally with late := tally.late+1}
          let front := c.dictionary.length+h.length
          let all := marks c initial h (divide (2^count-1) bodies) 40
          let refs := all.filterMap fun | .at q => some q | .byte _ => none
          tally := {tally with
            references := tally.references+refs.length
            chains := tally.chains+(refs.filter fun q => q ≥ front &&
              (all[q-front]?.any fun x => x matches .at _)).length}
          verify "empty groups" (assemble places (fun _ _ => 0) c 40 initial h
            ([]::groups++[[],[]]) == serial)
  return tally

/-! ## Fills in any order -/

/-- References that are replaced in several rounds by several workers. -/
def fills : IO Nat := do
  let final : Bytes := (List.range 40).map fun i => UInt8.ofNat (11*i+3)
  let is : List (Item Nat) := [.copy 9 5,.lits [1,2],.copy 4 7,.copy 30 6,.copy 1 3]
  let s := drafted (byteAt final) (fun i => 7*i%45) 40 is
  let done := fill (byteAt final) s
  verify "fill" (done == serial final is)
  verify "frontiers are respected" (s == drafted (fun q => if q < 45 then byteAt final q else 0)
    (fun i => 7*i%45) 40 is)
  let mut count := 0
  for seed in [:40] do
    -- Every place belongs to one of four rounds. The order of the rounds changes.
    let owner (i : Nat) : Nat := roll (i*97+seed)/4096%4
    let order := [0,1,2,3].map fun k => (k*(2*(seed%2)+1)+seed)%4
    let last := order.foldl (fun s k => patch (byteAt final) (fun i => owner i == k) s) s
    verify "rounds" (last == done.map Mark.byte)
    -- Workers write their pieces into the buffer from the last piece to the first one.
    let cut := roll seed/4096%s.length
    let pieces := [s.take cut,(s.drop cut).take 5,(s.drop cut).drop 5]
    let writes := (starts 0 (pieces.map (fill (byteAt final)))).reverse
    verify "pieces" (placeAll (List.replicate s.length 255) writes == done)
    count := count+2
  return count

/-- Two planes near the ends of the range. -/
def planes : IO Nat := do
  let final (q : Nat) : UInt8 := UInt8.ofNat (q*7+q/256*3+q/65536)
  let mut count := 0
  let places := [0,1,255,256,257,65535,65536,65537,131071,131072,254*65536,255*65536-1]
  for base in [0,65536,3*65536,1000*65536] do
    let all := (List.range 256).map (fun b => Mark.byte (UInt8.ofNat b)) ++
      places.map fun q => Mark.at (base+q)
    for x in all do
      verify "look" (look final base (x.low base) (x.high base) == x.value final)
      verify "bytes have number 0" ((x.high base == 0) == (x matches .byte _))
      count := count+1
    let pairs := all.map fun x => (x.low base,x.high base)
    verify "injective" ((List.range pairs.length).all fun i =>
      pairs.idxOf pairs[i]! == i)
    -- One position more has the number of a byte.
    verify "the range is sharp" ((Mark.at (base+255*65536)).high base == 0)
  return count

/-! ## Complete frames -/

/-- 4500 bytes of text, written by the command line tool of the reference encoder, version
    1.5.5, with a window of 1024 bytes. Every block has at most 1024 bytes. Later blocks use
    the literal tree and the sequence tables of earlier ones. -/
def sample : String :=
  "28b52ffd440094106c0a00a28e271a80a56d0321c0b250c168f12fcb082372222291bd9fd1620c5730288fdaa8\
    95a9a63aa1dafcd477bda694280f3269d3f4d3e94ba7a795e51322f48f29a215423c874e47c34be87ccef998b3\
    323dab4b34bfb50288b1e577097d101c6b9473349a3fdeeaee46767b26e7daa3180c14940c6228c7ca8c07c218\
    6c806a7e2d822ca1a4f16b134250d0ce844221924d060ac0bff638b628b7326b0be228140b4fa8a15c2e5895a6\
    b0350740828510de113008c3131d319a40a6b21cbaec1e5f323ad543fdd81ef54f6b9190344b02818174567af3\
    43fdfb01ac67a81a6710f94450b7c64ba12e7985a53eaf2d8fd8c0ad4fc6dadf1c1bb6946b35033b7036ac4489\
    312c5928b6fdb9110a6a386e1cc92304477ac03016ec7127ddbdb6c50330aaabf0267a907ae3f01a012e74a9c2\
    808e92cdc5b9dd6b8e0af8a29acf471b7482d9abbcd740600a8e2058aabc080063cc19bf95e6f1b7b9dff8ff46\
    f69f64b74ac86e73ec366347bb11ed769fd993517fd225b54c3e4c56e6d29395a59310a61b84ac890e3999a174\
    7c747ce7fce77aac348f118fd5efd87eacd24e42084a323656696c8cb1eaad15408c2d69cc58a53356e8c66ac6\
    923a0555b880cc91516b10100191508561d2362b021ea13d400b1f6e9adc28e6332b36e5dbf8c953d7a431708d\
    9998a5670d9748bb4b72bee32c98a37a93097944e519321a5edeb99a1dca966ce040d1970e0f9470289f5445ea\
    1cb748f047a02eb69264d2b5647c21977bb4677696d27cc68a9404f3666453372a9b370c89f63f82c96d1695e5\
    9ac84d6dd8f836a597bcd41f6f01ba5d3b1848d3884a3cc622e6e72656691e570749c7393fc21dbf12cc0800a3\
    09148381f293ec24739f9bfb1863540dc29fb9cdcd8dcc24457a9f26a37aa3ea6d7ed35b65ca3b117a1e73278f\
    7899b7b2648e0ede6950cd13ef3bde2afdf047f3b5c7b1454987ce9866babbfbf743ff39015fa8a05c49b31920\
    42a294da1b119088e1cc92406cc2ba01b324b4900103b44866e53f3a48833a42c200e2dacdea29d8605e8243f7\
    e997b1c3c6b309387d0468369f0dd085349576522c376db2e22ea2507143e22144ca46c80dbd329d8361c68400\
    640b66de78475059239c13948bfa0234aea94a4ecc6cb69b48f24cbcfe231bc55801ac5b15614824dc482d0b1b\
    3bdcfcc532c789812025758cbf6325ed2b67d22c30f7030b4c9aa68c78d9076e0ecd5eba0a557aa0a0eb551dc4\
    413f292bdfda80cbe701240800234a1467f4f2ce896797ceeeac503af79f4f7f56f6b339e6fd3fa33da163e764\
    ececac4eda21daf97f9addf9493732e99a2e13a64bf7b174ab4b846efc41f719457722443f7443e73674ce9dce\
    fd34786efdb94f5af811900c915828102949673b7aaaba2122f9a35bb092f188a6e5720a03bdc9e75149477636\
    efc6608182258c0a1e34c833bb8aed65bf59e014c231891edc74f8a00bf4b418041bd9a4db70a53b9821bf84c4\
    5cf303030bb2fe9468f534482e2fa5941db4698616c076345699d1073d63db413603dc281403e399f1168908fd\
    b1147e43a1f0c13ba638258c1c2586aa49b1e9da807f2775375b6ca3c8f49d939c1bf570d4183227601f541a39\
    253b4bd50300f402323732393339333133333333343335390a32333637350a323338370a323339333b0a323430\
    3334313432383332343121f09c706d5a86782d517a1649dc3dbf3228a684bafc21a3e55a04c1a613212f469329\
    8638759c9a47b472357695d6639bddbbc501233177250215ad22b440192cfb5192d436c0eb75f86ab435"

def digit (c : Char) : Nat := if c.isDigit then c.toNat-48 else c.toNat-87

def unhex (s : String) : Bytes := go s.toList
where
  go : List Char → Bytes
    | a::b::cs => UInt8.ofNat (16*digit a+digit b)::go cs
    | _ => []

/-- The text of the sample. -/
def text (size seed : Nat) : Bytes := Id.run do
  let words := ["alpha","beta","gamma","delta","omega","sigma","kappa","lambda"]
  let ends := [";\n",", state ok\n",", state failed\n","\n"]
  let mut s := seed
  let mut out := ""
  for k in [:size] do
    if out.length < size then
      let a := roll s
      let b := roll a
      s := roll b
      out := out++s!"{k} {words[a/65536%8]!}={b/65536%20}{ends[s/65536%4]!}"
  return out.toUTF8.toList.take size

/-- One compressed block with uncompressed literals and predefined sequence tables. -/
def pack (b : Body) : Block :=
  let payload := Literals.store b.pool++Group.pack b.seqs
  ⟨false,2,payload.length,payload⟩

/-- A frame with a window of 131072 bytes and no checksum. -/
def enframe (bs : List Block) : Bytes :=
  plainHeader.bytes++(flagLast bs).flatMap Block.bytes

/-- The outputs, without the entropy tables behind them. -/
def seen (x : Option (Bytes × Tracks)) : Option (Bytes × Repeats) :=
  x.map fun y => (y.1,y.2.repeats)

/-- Complete inputs against the serial decoder. Returns the number of inputs, of those that
    are rejected, of tables that come from an earlier block and of groups whose failure was
    found again. -/
def streams : IO (Nat × Nat × Nat × Nat) := do
  let mut count := 0
  let mut rejected := 0
  let mut again := 0
  let raw := unhex sample
  let plain := text 4500 7
  let p : Policy := {http with rule := .inclusive}
  verify "sample text" (Zstd.decode p 4500 raw == some plain)
  let some [.standard head bs _] := readSeries (raw.length/8) raw
    | throw <| IO.userError "sample frame"
  let c := context p head emptyDictionary
  verify "sample blocks" (bs.length == 5 && c.window == 1024)
  -- Every table on its own. The literal tree of the first block serves four blocks.
  let defined := bs.map fun b => let s := own b;
    (s.tree.isSome,s.ll.isSome,s.off.isSome,s.ml.isSome)
  verify "definition sites" (defined == [(true,true,true,true),(false,true,false,true),
    (false,true,true,true),(false,false,false,true),(false,false,false,true)])
  let reuse := (defined.map fun (a,b,c,d) =>
    [a,b,c,d].countP (!·)).sum
  let start := books noTracks
  let same (a : Option (List (List Body))) (b : Option (List (List Body))) : Bool := a == b
  for mask in [:2^(bs.length-1)] do
    let groups := divide mask bs
    verify "tables in front of all groups" (same (openApart c start.sites groups)
      ((openGroups c start groups).map Prod.fst))
    if mask%5 == 0 then
      let f := fun i j => 300*(j%7)+1000*(i%3)
      verify "sample in groups" ((seen (decodeApart commit places f c noTracks [] 4500 groups)).map
        Prod.fst == some plain)
      verify "sample on planes" ((seen (decodeApart (commitPlanes 1024) balanced f c noTracks []
        4500 groups)).map Prod.fst == some plain)
      count := count+2
  verify "a group without the tables in front of it" ((openAll c {} (bs.drop 1)).isNone)
  -- Damaged input. The first two blocks behind a header without a checksum are enough.
  let small := magic++[0,0]++(flagLast (bs.take 2)).flatMap Block.bytes
  verify "two blocks" (Zstd.decode p 2048 small == some (plain.take 2048))
  for i in [:small.length/7+1] do
    let bent := small.modify (7*i) fun b => b ^^^ UInt8.ofNat (2^(i%8))
    let serial := Zstd.decode p 2048 bent
    verify "damaged input" (streamGroups (divide i) places (fun _ j => 100*(j%9)) p 2048 bent ==
      serial)
    count := count+1
    if serial.isNone then rejected := rejected+1
    -- The first group that fails is decoded again from the state in front of it.
    if let some [.standard head bs _] := readSeries (bent.length/8) bent then
      let c := context p head emptyDictionary
      let groups := bs.map fun b => [b]
      let run (n : Nat) := decodeApart commit places (fun _ _ => 0) c noTracks [] 2048
        (groups.take n)
      if let some n := (List.range groups.length).find? fun n => (run (n+1)).isNone then
        let some (a,t) := run n | throw <| IO.userError "accepted groups"
        verify "the failure again" ((Zstd.blocks c t a (2048-a.length) groups[n]!).isNone &&
          (Zstd.blocks c noTracks [] 2048 bs).isNone)
        again := again+1
  return (count,rejected,reuse,again)

/-- Sets of hints against the serial reader of the block list. Returns the number of sets and
    of runs from wrong hints that reach a last block. -/
def hints : IO (Nat × Nat) := do
  let mut count := 0
  let mut astray := 0
  let list (raw : Bytes) := readBlocks 1024 (raw.length/3) raw
  -- The blocks of the sample, and a raw block that contains two complete blocks.
  let word (last : Bool) (xs : Bytes) : Block := ⟨last,0,xs.length,xs⟩
  let inner := (word false [1,2]).bytes++(word true [3]).bytes
  let nested := (word false [7]).bytes++(word false (9::inner)).bytes++(word true [8,8]).bytes
  for (raw,wrong) in [((unhex sample).drop 8,[1,340,1000,1295]),(nested++[5,6],[8,13,14])] do
    let some (bs,tail) := list raw | throw <| IO.userError "blocks"
    let right := (List.range (bs.length-1)).map fun i =>
      ((bs.take (i+1)).map fun b => b.bytes.length).sum
    let all := (List.range (raw.length+1)).filter fun q => right.contains q || wrong.contains q
    for mask in [:2^all.length] do
      let chosen := (List.range all.length).filterMap fun i =>
        if mask/2^i%2 == 1 then all[i]? else none
      let hint (q : Nat) : Bool := chosen.contains q
      let got := startGroups 1024 hint raw
      verify "hints" (got.map (fun x => (x.1.flatten,x.2)) == some (bs,tail))
      verify "right hints divide the blocks" ((got.map fun x => x.1.length) ==
        some (1+(chosen.filter right.contains).length))
      -- Workers that give up when they pass the next hint.
      let size := raw.length
      let src := blockAt 1024 raw
      let ends := chosen++[size]
      let next (q : Nat) : Nat := (ends.find? (q < ·)).getD size
      let seg (q : Nat) := if q = 0 || hint q then limited size src (next q) q else none
      let run := BlockWalk.read size seg 0
      let lost := chosen.any fun q => !right.contains q
      verify "an accepted chain is the serial list" (run.all fun r => r.1 == bs)
      verify "right hints are enough" (lost || run.isSome)
      verify "headers" (3*((0::chosen).map fun q => headers size src (next q) q).sum ≤
        size+2*(chosen.length+1))
      astray := astray+(chosen.filter fun q => !right.contains q &&
        (BlockWalk.read size src q).isSome).length
      count := count+1
    -- Every position is a hint, and one bit of the input is wrong.
    for i in [:raw.length/11+1] do
      let bent := raw.modify (11*i) fun b => b ^^^ UInt8.ofNat (2^(i%8))
      verify "damaged blocks" ((startGroups 1024 (fun _ => true) bent).map
        (fun x => (x.1.flatten,x.2)) == list bent)
      count := count+1
  return (count,astray)

/-- Frames made of random blocks, with and without rejected ones. -/
def frames : IO (Nat × Nat) := do
  let mut count := 0
  let mut rejected := 0
  for seed in [:60] do
    let wild := seed%2 == 1
    let bodies := randomBodies ⟨131072,[],.rfc⟩ [] 131072 6 (seed*104729+11) wild
    let wire := enframe (bodies.map pack)
    let serial := Zstd.decode http 400 wire
    verify "tame frames are accepted" (wild || serial.isSome)
    for mask in [0,1,5,21,31,62,63] do
      for f in [fun _ _ => 0,fun i j => roll (i*41+j+seed)%90] do
        verify "random frame" (streamGroups (divide mask) balanced f http 400 wire == serial)
        count := count+1
    -- The output limit is tested by the position that the scan yields.
    if let some out := serial then
      if out.length > 0 then
        verify "output limit" ((streamGroups (divide 21) places (fun _ _ => 0) http (out.length-1)
          wire).isNone)
    else rejected := rejected+1
  return (count,rejected)

/-! ## Segments of an encoder -/

/-- A greedy encoder for one block of a segment. It takes a repeat offset only if the offset
    was set inside the segment. Returns the block, the effect behind it and the number of
    repeat offsets that it used. -/
def encodeBlock (e : Effect) (h x : Bytes) : Body × Effect × Nat := Id.run do
  let all := (h++x).toArray
  let mut e := e
  let mut i := h.length
  let mut from_ := h.length
  let mut pool : Bytes := []
  let mut seqs : Array Sequence := #[]
  let mut used := 0
  for _ in [:x.length] do
    if i < all.size then
      let mut best := (0,0)
      for d in [1:i+1] do
        let mut n := 0
        for j in [:all.size-i] do
          if n == j && all[i+j]! == all[i+j-d]! then n := n+1
        if n > best.1 then best := (n,d)
      if best.1 < 3 then i := i+1
      else
        let l := i-from_
        let known (v : Nat) : Bool :=
          (Fate.step e l v).any fun f => f.first == .known best.2
        let v := ([1,2,3].find? known).getD (best.2+3)
        if v ≤ 3 then used := used+1
        e := (Fate.step e l v).getD e
        pool := pool++(all.extract from_ i).toList
        seqs := seqs.push ⟨l,v,best.1⟩
        i := i+best.1
        from_ := i
  return (⟨pool++(all.extract from_ all.size).toList,seqs.toList⟩,e,used)

/-- Two blocks per segment. The second one may use the offsets of the first one. -/
def encodeSegment (h x : Bytes) : List Block × Nat :=
  let half := x.length/2
  let (a,e,m) := encodeBlock .unit h (x.take half)
  let (b,_,n) := encodeBlock e (h++x.take half) (x.drop half)
  ([pack a,pack b],m+n)

/-- Jobs against the serial encoder, blocks behind any state of the decoder and joined
    frames. Returns the number of job divisions and of repeat offsets. -/
def segments : IO (Nat × Nat) := do
  let mut count := 0
  let mut used := 0
  let c : Context := ⟨131072,[],.rfc⟩
  let tracks : List Tracks := [noTracks,⟨⟨7,7,7⟩,none,some Seq.defaults⟩,⟨⟨1,1,1⟩,none,none⟩,
    ⟨⟨90000,3,2⟩,none,none⟩]
  -- Text, and records of eight bytes that differ in one byte.
  let records (n seed : Nat) : Bytes := (List.range n).map fun i =>
    UInt8.ofNat (if i%8 == 3 then roll (seed+i/8)/4096 else 65+i%8)
  for (size,seed,L) in [(30,1,20),(24,5,24),(40,3,7),(17,8,100)] do
    for make in [text,records] do
      let input := make (5*size-3) seed
      let parts := (List.range 5).map fun k => (input.drop (size*k)).take size
      let enc (h x : Bytes) : List Block := (encodeSegment h x).1
      let serial := Restart.segments enc L [] parts
      for k in [:5] do
        let front := input.take (size*k)
        let x := parts[k]!
        let bs := enc (retain L front) x
        used := used+(encodeSegment (retain L front) x).2
        verify "a segment on its own" (alone c (retain L front) bs == some x)
        verify "the last bytes are enough" (alone c front bs == some x)
        verify "older bytes do not matter"
          (alone c (List.replicate 9 1++retain L front) bs == some x)
        verify "any state of the decoder" (tracks.all fun s =>
          (Zstd.blocks c s front x.length bs).map Prod.fst == some x)
        verify "limit" (tracks.all fun s => (Zstd.blocks c s front (x.length-1) bs).isNone)
      for mask in [:2^4] do
        let jobs := divide mask parts
        let blocks := Restart.segmentJobs enc L [] jobs
        verify "jobs write the serial blocks" (blocks == serial)
        verify "joined frame" (Zstd.decode http input.length (enframe blocks) == some input)
        -- Every job writes its bytes at its place, the last job first.
        let owned := (divide mask (parts.zipIdx.map fun (x,k) =>
          enc (retain L (input.take (size*k))) x)).map List.flatten
        let pieces := plainHeader.bytes::(owned.dropLast.map (jobBytes false)++
          [jobBytes true (owned.getLastD []),[]])
        verify "jobs write in any order" (placeAll (List.replicate pieces.flatten.length 255)
          (Wire.starts 0 pieces).reverse == enframe blocks)
        count := count+1
  -- A block that uses an offset of its past depends on the state in front of it.
  let old := pack ⟨[9],[⟨1,2,3⟩]⟩
  verify "an older offset is refused" ((alone c [1,2,3,4,5] [old]).isNone)
  verify "an older offset is read" ((tracks.map fun s =>
    (Zstd.blocks c s [1,2,3,4,5,6,7,8] 9 [old]).map Prod.fst) ==
      [some [9,6,7,8],some [9,3,4,5],some [9,9,9,9],some [9,7,8,9]])
  let some [.standard _ bs _] := readSeries 200 (unhex sample)
    | throw <| IO.userError "sample frame"
  verify "tables of the past are refused" ((alone c [] (bs.take 1)).isSome &&
    (alone c [] (bs.drop 1)).isNone)
  return (count,used)

/-- A run length encoder with a state that covers bytes in front of the segment. -/
def runs : Restart.Encoder (Option UInt8 × Nat) (UInt8 × Nat) where
  start h := (h.getLast?,0)
  step s x := if s.1 == some x then ((s.1,s.2+1),[])
    else ((some x,1),if s.2 = 0 then [] else [(s.1.getD 0,s.2)])
  flush s := if s.2 = 0 then [] else [(s.1.getD 0,s.2)]

/-- An encoder that starts over every four bytes, with every division into jobs. -/
def machines : IO Nat := do
  let mut count := 0
  let input : Bytes := [1,1,1,1,1,2,2,2,2,2,2,2,3,1,1,1,1,1,4]
  for L in [0,1,3] do
    let m := runs.startOver L 4
    let start := runs.fresh []
    let finish (r : Restart.Running (Option UInt8 × Nat)) := runs.flush r.state
    let serial := m.output start input++finish (m.after start input)
    let parts := (List.range 5).map fun k => (input.drop (4*k)).take 4
    for mask in [:2^4] do
      match (divide mask parts).map List.flatten with
      | [] => throw <| IO.userError "no job"
      | x::xs =>
        verify "jobs of the machine" (m.jobs finish L runs.fresh [] x xs == serial)
        count := count+1
  return count

/-! ## Schedules -/

/-- Loads of random groups, one failure and some repeated groups against the bound on the work
    of the scheme. -/
def work : IO Nat := do
  let mut count := 0
  for seed in [:20] do
    let value (salt top k : Nat) : Nat := (roll (roll (seed*131+salt*17+k)))/4096%(top+1)
    let load (k : Nat) : Load := ⟨1+value 1 2 k,value 2 30 k,value 3 90 k⟩
    let (K,u,v,w,σ) := (12,1+value 4 2 0,value 5 3 0,value 6 2 0,value 7 5 0)
    let W := ((List.range K).map fun k => (load k).serial u v w).foldl max 0
    let again (k : Nat) : Bool := value 8 3 k == 0
    for R in [0,1,4,20] do
      for good in [0,3,11,12] do
        verify "lost work" (schemeWork u v w σ R K good load again ≤
          (4+σ)*(serialWork u v w K good load+R*W))
        count := count+1
      verify "accepted work" (schemeWork u v w σ R K K load again ≤
        (4+σ)*serialWork u v w K K load)
  -- Two planes and one fill for the last group of the worked example.
  let is : List (Item Nat) := [.copy 8 4,.copy 7 3]
  let h := ending.take 12
  verify "three symbols per byte" ((lowPlane (byteAt h) (fun _ => 0) 0 12 is).length+
    (highPlane (fun _ => 0) 0 12 is).length+(serial h is).length == 3*span is)
  return count

open Workers in
/-- An instance of the scaling theorem. A serial decoder costs 2 per byte. Entropy decoding
    costs 1, execution with references 2 and filling 1. A scan step costs 500 and a commit
    1000. The share size and the number of shares per worker are the same for 64 workers,
    which are 31 times as fast, and for 6400 workers, which are 3100 times as fast. -/
example : ∃ β m, ∀ p ∈ [64,6400], ∃ least, ∀ K size share, Cut K (m*p) β size share →
    least ≤ total size K → ∃ s,
      ((rates 1 2 1 0 500 1000 (fun _ => 0) size share).plan K (m*p) (m*p)).Valid p s ∧
        ((31*(p/64) : Nat) : Rat) ≤ speedup (2*total size K)
          (((rates 1 2 1 0 500 1000 (fun _ => 0) size share).plan K (m*p) (m*p)).makespan s) := by
  obtain ⟨β,m,_,_,fast⟩ := shared_scaling (dc := 1) (ec := 2) (rc := 1) 500 1000 2 (by decide)
    (ε := 1/6400) (by grind)
  refine ⟨β,m,fun p mem => ?_⟩
  have pos : 0 < p := by simp at mem;omega
  obtain ⟨least,long⟩ := fast p pos
  refine ⟨least,fun K size share cut enough => ?_⟩
  obtain ⟨⟨s,ok,rate⟩,_⟩ := long K (fun _ => 0) size share cut enough (by simp)
  refine ⟨s,ok,Rat.le_trans ?_ rate⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> grind

open Workers in
/-- Simulated schedules against the bounds. -/
def schedules : IO Nat := do
  let mut count := 0
  let start (xs : List (Stage × Nat)) (j : Stage) : Nat := (xs.lookup j).getD 0
  for p in [1,2,3,5] do
    for K in [1,2,5] do
      for F in [0,1,p,2*p] do
        for R in [0,1,p] do
          let cost (salt top k : Nat) : Nat := (roll (roll (p*131+salt*17+k)))/4096%(top+1)
          let c : Prices := ⟨cost 1 2,cost 2 5,cost 3 2 0,cost 7 4,fun k i => cost 4 4 (7*k+i),
            cost 5 2 0,cost 6 2⟩
          let P := c.plan K F R
          for order in [P.jobs,P.jobs.reverse] do
            let s := start (simulate P p order)
            let T := P.makespan s
            let chains := total c.walk K+total c.check K
            verify "greedy" (lawful P p s && P.work == total c.walk K+total c.decode K+
              total c.copy K+c.shares K F+K*(c.place+c.commit)+total c.check K)
            verify "time" (p*T ≤ total c.decode K+total c.copy K+c.shares K F+
              p*(chains+((K-1)/R+1)*9+K*(c.place+4+c.commit)))
            verify "floors" (total c.walk K ≤ T && K*c.place ≤ T && K*c.commit ≤ T &&
              total c.check K ≤ T)
            verify "ring" (R == 0 || total c.decode K+total c.copy K ≤ R*T)
            let t := ((List.range K).map fun k => P.finish s (.copy k)).foldl max 0
            if 0 < R && F%p == 0 then
              verify "latency" (T-t ≤ R*(c.commit+(F/p+1)*4)+total c.check K)
            count := count+1
  -- Streams that are as long as the scaling bound asks.
  for p in [1,2,3] do
    for m in [1,2] do
      let (dc,ec,rc,a,y,β) := (1,1,1,1,2,1)
      let K := m*p+2
      let share (_ _ : Nat) := β
      let size (_ : Nat) := m*p*β
      let P := (rates dc ec rc 0 a y (fun _ => 0) size share).plan K (m*p) (m*p)
      let s := start (simulate P p P.jobs)
      let N := total size K
      verify "long stream" (lawful P p s && (m*p+2)*(m*p*β) ≤ N &&
        m*(p*P.makespan s) ≤ (m+4)*((dc+ec+rc)*N) &&
        y*(dc+ec)*(N*N) ≤ m*p*(m*p*β)*(P.makespan s*P.makespan s))
      -- A walk over the headers with cost 2 for every stop of 3 bytes.
      let stops (k : Nat) := (size k+2)/3
      let P := (rates dc ec rc 1 a y (fun k => 2*stops k) size share).plan K (m*p) (m*p)
      let s := start (simulate P p P.jobs)
      verify "walk and checksum" (lawful P p s && 2*N ≤ 3*P.makespan s && N ≤ P.makespan s &&
        y*N ≤ m*p*β*P.makespan s)
      count := count+2
  return count

/-! ## Frames that stand alone -/

/-- A frame that states a size of its content, with a window of 131072 bytes. -/
def stating (size : Nat) (bs : List Block) : Bytes :=
  magic++[0x80,0x38]++little 4 size++(flagLast bs).flatMap Block.bytes

/-- A skippable frame. -/
def skipped (payload : Bytes) : Bytes :=
  little 4 0x184d2a50++little 4 payload.length++payload

/-- Streams of several frames against the serial decoder. Returns the number of inputs, of
    those that are rejected and of cuts between two frames that look like a whole stream. -/
def standAlone : IO (Nat × Nat × Nat) := do
  let mut count := 0
  let mut rejected := 0
  let mut silent := 0
  for seed in [:40] do
    let parts := (List.range (2+seed%4)).filterMap fun k => Id.run do
      let bodies := randomBodies ⟨131072,[],.rfc⟩ [] 131072 4 (seed*7919+k*104729+3) false
      let blocks := bodies.map pack
      return (Zstd.decode http 400 (enframe blocks)).map fun out => (blocks,out)
    verify "parts" (parts.length == 2+seed%4)
    let whole := (parts.map Prod.snd).flatten
    let wires := parts.map fun (bs,out) => stating out.length bs
    -- One frame of a part may state a wrong size.
    for wrong in [false,true] do
      let bad := seed%parts.length
      let wires := if wrong then (parts.zipIdx.map fun ((bs,out),k) =>
        stating (if k == bad then out.length+1 else out.length) bs) else wires
      let wire := (wires.map fun w => w++skipped [1,2,3]).flatten
      let some fs := readSeries (wire.length/8) wire | throw <| IO.userError "frames"
      let some raw := fs.mapM Frame.stated | throw <| IO.userError "stated sizes"
      let total := raw.sum
      let runs := apart (decodeFrame http) Frame.share fs
      for k in [total-1,total,total+9] do
        let expected := if total ≤ k then runs.map List.flatten else none
        verify "frames apart" (Zstd.decode http k wire == expected)
        count := count+1
        if expected.isNone then rejected := rejected+1
      verify "a wrong size" (runs.isNone == wrong)
      -- The frames in front of the wrong one are decoded ahead, the serial decoder goes on.
      let ahead := if wrong then 2*bad else fs.length/2
      let some outs := apart (decodeFrame http) Frame.share (fs.take ahead)
        | throw <| IO.userError "frames ahead"
      let front := outs.flatten
      verify "frames ahead" (concatenate (decodeFrame http) total fs ==
        (concatenate (decodeFrame http) (total-front.length) (fs.drop ahead)).map (front++·))
      -- The workers write in another order, into a buffer with other bytes.
      if let some outs := runs then
        let writes := (sumsFrom 0 (fs.map Frame.share)).zip outs
        let odd := writes.filter fun (o,_) => o%2 == 1
        let even := writes.filter fun (o,_) => o%2 == 0
        verify "places" (writes == starts 0 outs && outs.flatten == whole)
        for order in [writes,writes.reverse,odd++even] do
          verify "frames in any order" (placeAll (List.replicate total 0xee) order == whole)
    -- A cut between two frames is a stream with a part of the data. One byte less is not.
    let wire := wires.flatten
    let first := (wires.head?.getD []).length
    verify "cut between two frames" ((Zstd.decode http 4000 (wire.take first)).isSome)
    silent := silent+1
    for less in [1,2,3,4,5,6,7] do
      verify "without the last bytes" ((Zstd.decode http 4000 (wire.take (first-less))).isNone &&
        (Zstd.decode http 4000 (wire.take (wire.length-less))).isNone)
      count := count+2
      rejected := rejected+2
  return (count,rejected,silent)

open Workers in
/-- An instance of the scaling theorem. If a stream has at least 4032 frames of the same cost,
    64 workers are 63 times as fast as one. -/
example (K c : Nat) (long : 4032 ≤ K) (pos : 0 < c) :
    ∃ s, (loose (List.replicate K c)).Valid 64 s ∧
      63 ≤ speedup (K*c) ((loose (List.replicate K c)).makespan s) := by
  obtain ⟨s,ok,greedy⟩ := (loose (List.replicate K c)).exists_greedy (p := 64) (by decide)
    List.nodup_range
  refine ⟨s,ok,?_⟩
  have sum : (List.replicate K c).sum = K*c := by simp
  have enough := Nat.mul_le_mul_right c long
  have fast := frames_scaling (ε := 1/64) (longest := c) (by grind) (by decide) greedy
    (fun x mem => Nat.le_of_eq (List.eq_of_mem_replicate mem))
    (by rw [sum,show (1/64 : Rat).den = 64 by decide +kernel];omega)
    (by rw [sum];exact Nat.mul_pos (by omega) pos)
  rw [sum] at fast
  refine Rat.le_trans ?_ fast
  grind

open Workers in
/-- Simulated schedules of frames against the bounds. -/
def queues : IO Nat := do
  let mut count := 0
  let start (xs : List (Nat × Nat)) (j : Nat) : Nat := (xs.lookup j).getD 0
  for p in [1,2,3,5,8] do
    for K in [1,2,3,5,8,13] do
      for kind in [0,1,2] do
        let cost (k : Nat) : Nat := if kind == 0 then 7 else if kind == 1 then
          (if k+1 == K then 3 else 7) else roll (k*41+p)/4096%9+1
        let costs := (List.range K).map cost
        let longest := costs.foldl max 0
        let P := loose costs
        for order in [P.jobs,P.jobs.reverse] do
          let s := start (simulate P p order)
          let T := P.makespan s
          let W := costs.sum
          let m := W/longest
          verify "queue of frames" (lawful P p s && P.work == W && p*m*T ≤ (m+p-1)*W &&
            W ≤ p*T && costs.all (· ≤ T) && (kind != 0 || W ≤ K*T))
          count := count+1
  return count

end Checks.ParallelZstandard

namespace Checks
open ParallelZstandard

def parallelZstandard : IO Unit := do
  let (lists,never,depends) ← offsets
  let t ← divisions
  let rounds ← fills
  let marks ← planes
  let (reads,rejected,reused,again) ← streams
  let (sets,astray) ← hints
  let (more,refused) ← frames
  let (jobs,repeated) ← segments
  let machines ← machines
  let loads ← work
  let count ← schedules
  let (lone,refusals,silent) ← standAlone
  let lines ← queues
  verify "both outcomes occur" (never > 0 && depends > 0 && t.accepted > 0 && t.late > 0 &&
    t.rejected > t.late && t.references > t.chains && t.chains > 0 && rejected > 0 &&
    refused > 0 && reused > 0 && again > 0 && astray > 0 && repeated > 0 && refusals > 0 &&
    refusals < lone)
  IO.println s!"checked {lists} offset lists ({never} always fail, {depends} for some \
    offsets), {t.divisions} block divisions ({t.accepted} streams, {t.rejected} rejected, \
    {t.late} of them at their place only, {t.references} references, {t.chains} of them to \
    references), {rounds} fill orders, {marks} plane symbols, {reads+more} Zstandard inputs \
    in groups ({rejected+refused} rejected, {again} failures found again, {reused} tables \
    reused), {sets} sets of hints ({astray} wrong runs), {jobs+machines} job divisions \
    ({repeated} repeat offsets), {loads} loads, {count+lines} schedules and {lone} streams of \
    frames that stand alone ({refusals} rejected, {silent} cuts between two frames)"

end Checks
