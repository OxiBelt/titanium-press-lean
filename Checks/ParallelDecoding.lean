import Checks.Common

/-! Symbolic chunks, scanned windows, readers at several cuts and the cost model. -/

namespace Checks.ParallelDecoding
open RCompress Wire LZ LZ.Provenance

/-- One step of a fixed generator. -/
def roll (s : Nat) : Nat := (s*1103515245+12345)%2147483648

/-- Random tokens behind `front` known bytes. In a wild list some distances reach
    before the history or beyond the window. -/
def tokens (p : Limits) (count seed front : Nat) (wild : Bool) : List Token := Id.run do
  let mut s := seed
  let mut known := front
  let mut out : Array Token := #[]
  for _ in [:count] do
    s := roll s
    if (s/65536)%3 == 0 || known == 0 then
      out := out.push (.lit (UInt8.ofNat (s/1024)))
      known := known+1
    else
      let reach := if wild && (s/4096)%3 == 0 then p.window+1 else min p.window known
      s := roll s
      let d := (s/65536)%reach+1
      s := roll s
      let l := p.minLength+(s/65536)%(p.maxLength-p.minLength+1)
      out := out.push (.copy d l)
      known := known+l
  return out.toList

/-- Cut behind every token whose bit in `mask` is set. -/
def divide (mask : Nat) : List Token → List (List Token)
  | [] => [[]]
  | t::ts => match divide (mask/2) ts with
    | [] => [[t]]
    | a::as => if mask%2 = 1 then [t]::a::as else (t::a)::as

/-- A tree that hangs to the right. -/
def rightTree {M : Type} (a : M) : List M → TreeScan.Bracket M
  | [] => .leaf a
  | b::bs => .node (.leaf a) (rightTree b bs)

/-- Windows from a tree that hangs to one side. -/
def comb {n : Nat} (left : Bool) (w : Vector UInt8 n) : List (Tail n) → List (Vector UInt8 n)
  | [] => []
  | a::as =>
    let tree := if left then as.foldl (fun t b => .node t (.leaf b)) (.leaf a) else rightTree a as
    tree.scan compose carry w

/-- The same steps as a program on byte arrays. It shares no definition with the
    proved decoder. `n` is the window of the format. -/
def program (n : Nat) (p : Limits) (h : Bytes) (chunks : List (List Token)) :
    Option ByteArray := Id.run do
  -- Every chunk alone. The two planes start with the dummy windows.
  let mut parts : Array (ByteArray × ByteArray) := #[]
  for ts in chunks do
    let mut low := ByteArray.emptyWithCapacity (2*n)
    let mut high := ByteArray.emptyWithCapacity (2*n)
    for i in [:n] do
      low := low.push (UInt8.ofNat (i%256))
      high := high.push (UInt8.ofNat (128+i/256))
    for t in ts do
      match t with
      | .lit b =>
        low := low.push b
        high := high.push 0
      | .copy d l =>
        if d == 0 || d > p.window || l == 0 || l < p.minLength || l > p.maxLength then
          return none
        for _ in [:l] do
          low := low.push (low.get! (low.size-d))
          high := high.push (high.get! (high.size-d))
    parts := parts.push (low,high)
  -- One table for the window in front of the first chunk.
  let mut table := ByteArray.emptyWithCapacity 65536
  for k in [:65536] do table := table.push (UInt8.ofNat k)
  let recent := (List.replicate n 0 ++ h).drop h.length
  for (b,i) in recent.zipIdx do table := table.set! (32768+i) b
  let mut known := h.length
  let mut out := ByteArray.empty
  for (low,high) in parts do
    for j in [n:low.size] do
      let k := (low.get! j).toNat+256*(high.get! j).toNat
      if 32768 ≤ k && k < 32768+(n-known) then return none
      out := out.push (table.get! k)
    -- The next window is read completely before the table changes.
    let mut next := ByteArray.emptyWithCapacity n
    for j in [low.size-n:low.size] do
      next := next.push (table.get! ((low.get! j).toNat+256*(high.get! j).toNat))
    for i in [:n] do table := table.set! (32768+i) (next.get! i)
    known := known+(low.size-n)
  return some out

structure Tally where
  divisions : Nat := 0
  accepted : Nat := 0
  rejected : Nat := 0
  /-- Rejected although every chunk decodes without its history. -/
  late : Nat := 0
  references : Nat := 0
  clean : Nat := 0

/-- Both planes of the last n symbols. -/
def planes {n : Nat} (a : Tail n) : Vector UInt8 n × Vector UInt8 n :=
  (a.map Sym.low,a.map Sym.high)

/-- Every division of short token lists into chunks, with every scan. -/
def divisions : IO Tally := do
  let mut tally : Tally := {}
  for (n,p,count) in [(16,Limits.mk 16 3 9,8),(16,⟨7,1,5⟩,8),(5,⟨5,2,12⟩,7),(1,⟨1,1,4⟩,6),
      (600,⟨600,3,40⟩,6)] do
    for (length,seed) in [(0,1),(3,2),(n-1,3),(n,4),(n+7,5),(0,6),(2,7),(n/2,8)] do
      for wild in [false,true] do
        let h : Bytes := (List.range length).map fun i => UInt8.ofNat (37*i+seed)
        let ts := tokens p count (seed*7919+n) length wild
        let serial := decode p h ts
        if serial.isSome then tally := {tally with accepted := tally.accepted+1}
          else tally := {tally with rejected := tally.rejected+1}
        verify "histories decide" (wild || serial.isSome)
        for mask in [:2^(count-1)] do
          let chunks := divide mask ts
          verify "divide" (chunks.flatten == ts)
          verify "chain of windows" (assemble (n := n) windows p h chunks == serial)
          verify "two planes" (Planes.decoder p n h chunks == serial)
          verify "balanced tree" (assemble (n := n) treeScan p h chunks == serial)
          verify "left tree" (assemble (n := n) (comb true) p h chunks == serial)
          verify "right tree" (assemble (n := n) (comb false) p h chunks == serial)
          tally := {tally with divisions := tally.divisions+1}
        for mask in [0,1,2^(count-1)-1] do
          verify "array program"
            ((program n p h (divide mask ts)).map (·.toList) == serial)
          -- The last chunk is written first.
          if let some out := serial then
            let some cs := (divide mask ts).mapM (Planes.read p n)
              | throw <| IO.userError "planes"
            let writes := (starts 0 (Planes.pieces (frame n h) cs)).reverse
            verify "writes in reverse order"
              (placeAll (List.replicate out.length 255) writes == out)
        -- A chunk without tokens changes nothing.
        verify "empty chunks" (Planes.decoder p n h [[],ts,[],[]] == serial)
        -- Two rounds. The second one keeps the last n bytes only.
        let (front,back) := (ts.take (count/2),ts.drop (count/2))
        verify "rounds" (serial == do
          let a ← Planes.decoder p n h (divide 5 front)
          let b ← Planes.decoder p n (retain n (h++a)) (divide 2 back)
          return a++b)
        if let some s := trace p n ts then
          tally := {tally with references := tally.references+
            (s.filter fun x => x.high != 0).length}
          if serial.isNone then tally := {tally with late := tally.late+1}
          for i in [:count] do
            let some a := trace p n (ts.take i) | throw <| IO.userError "prefix"
            let some b := trace p n (ts.drop i) | throw <| IO.userError "suffix"
            verify "maps combine" (tailOf s == compose (tailOf a) (tailOf b))
            verify "maps combine in planes"
              (planes (tailOf s) == Planes.combine (planes (tailOf a)) (planes (tailOf b)))
          verify "clean test" ((Planes.ofSym s).clean n ==
            decide (∀ x ∈ s.drop (s.length-n), x.high = 0) && n ≤ s.length ||
            s.length < n && !(Planes.ofSym s).clean n)
          if (Planes.ofSym s).clean n then tally := {tally with clean := tally.clean+1}
  return tally

/-! ## Clean tails -/

/-- An encoder's rule: a copy stays if its first source flags are true, otherwise its
    bytes become literals. Returns the tokens and the number of copies that stay. -/
def tidy (flags : List Bool) (ts : List Token) : List Token × Nat := Id.run do
  let mut flags := flags
  let mut out : Array Token := #[]
  let mut kept := 0
  for t in ts do
    match t with
    | .lit _ => out := out.push t
    | .copy d l =>
      if ((flags.drop (flags.length-d)).take l).all id then
        out := out.push t
        kept := kept+1
      else out := out ++ Array.replicate l (.lit 0)
    flags := flags ++ List.replicate t.size true
  return (out.toList,kept)

/-- Flags against symbols, the rule, and decoding behind a clean tail with one plane. -/
def tails : IO (Nat × Nat × Nat) := do
  let mut segments := 0
  let mut kept := 0
  let mut offered := 0
  for (n,p) in [(16,Limits.mk 16 3 9),(5,⟨5,2,12⟩),(40,⟨32,3,20⟩)] do
    for seed in [:60] do
      let front := tokens p 6 (seed*31+n) n false
      let some fs := lineage p n front | throw <| IO.userError "flags"
      let some s := trace p n front | throw <| IO.userError "symbols"
      verify "flags are exact" (fs == s.map Sym.clean)
      let last := tokens p (n+4) (seed*77+n) n false
      let (us,stay) := tidy (List.replicate n false ++ fs) last
      let some whole := trace p n (front++us) | throw <| IO.userError "segment"
      verify "the rule gives clean tails" ((Planes.ofSym whole).clean n)
      segments := segments+1
      kept := kept+stay
      offered := offered+(last.filter fun t => t matches Token.copy ..).length
      -- The next segment needs the low plane of the tail and no other byte.
      let next := tokens p 8 (seed*13+n) n false
      let window := (tailOf whole).map Sym.low
      verify "one plane behind a clean tail" (trace p n (front++us++next) ==
        (decode p window.toList next).map fun (a : Bytes) => whole ++ a.map Sym.byte)
  return (segments,kept,offered)

/-! ## Streams read from several places -/

open Deflate BlockWalk in
/-- Blocks of all three kinds with flushes between them. Stored data contains a wrong
    mark followed by a complete stream. -/
def parts : List Splice.Piece :=
  let fixed (ts : List Token) : Splice.Piece := .fixed (body fixedLL fixedD ts)
  let dense (ts : List Token) : Splice.Piece :=
    .dynamic (Dynamic.denseHeader ++ body Dynamic.dense.ll Dynamic.dense.dd ts)
  let flush : Splice.Piece := .stored [] []
  let inner := Parallel.mark ++ pack (fixedBlock true [.lit 7,.copy 1 5])
  [fixed [.lit 1,.lit 2,.lit 3,.copy 3 9],flush,dense [.copy 12 4,.lit 9,.copy 5 20],flush,
    .stored [] ([5,6] ++ inner ++ [8]),fixed [.copy 2 3],flush,flush,
    dense [.lit 4,.copy 16 30],flush,fixed [.copy 7 11,.lit 0]]

open Deflate BlockWalk Parallel in
/-- Every set of start positions against the serial reader. -/
def streams : IO (Nat × Nat × Nat × Nat) := do
  let raw := pack (Splice.encode 0 parts) ++ [1,2,3]
  let size := 8*raw.length
  let positions := List.range (size+1)
  let some blocks := walk size (source .complete raw) 0 | throw <| IO.userError "blocks"
  let marks := positions.filter (marked raw)
  let right := (blocks.map Extent.next).filter (marked raw)
  let wrong := marks.filter fun i => !right.contains i
  verify "a wrong mark reads a stream" (wrong.any fun i =>
    (work size (source .complete raw) (marked raw) i).any (·.last))
  let some runs := walk size (workers .complete raw (marked raw)) 0
    | throw <| IO.userError "runs"
  verify "runs stop at the right marks" (runs.map Extent.next ==
    right ++ [behind blocks] && behind runs == behind blocks)
  for i in marks do
    let own := work (size-i) (source .complete (raw.drop (i/8))) (fun q => marked raw (i+q)) 0
    verify "a worker needs its own bytes only"
      (work size (source .complete raw) (marked raw) i == own.map (shift i))
  let cuts : List (Nat → Bool) := [marked raw,fun _ => false,fun _ => true,(·%8 == 0),
    fun i => wrong.contains i,fun i => (i*i+i/3)%5 == 0]
  let mut reads := 0
  let mut rejected := 0
  let same (raw h : Bytes) (w n k : Nat) (cut : Nat → Bool) : Bool :=
    let expand := Planes.decoder (Fused.policy w) n h
    let serial := readStream .complete w h k raw
    let seg := workers .complete raw cut
    let used := 0 :: ((walk (8*raw.length) seg 0).getD []).map Extent.next
    join seg expand k raw == serial &&
      join (fun i => (seg i).filter fun c => (c.data.map Token.size).sum ≤ k) expand k raw ==
        serial &&
      -- All workers that are not on the chain were cancelled.
      join (fun i => if used.contains i then seg i else none) expand k raw == serial &&
      -- Rounds of one to three runs. Only the last n bytes go from round to round.
      rounds n (Planes.decoder (Fused.policy w) n) (·%3) seg raw h k 0 == serial
  let some (whole,rest) := readStream .complete 16 [] 1000 raw | throw <| IO.userError "stream"
  verify "bytes behind the stream" (rest == [1,2,3])
  let len := whole.length
  for (w,n,h,k) in [(16,16,[],1000),(16,40,[7,7,7],len),(16,16,[],len-1),(15,15,[],1000)] do
    if (readStream .complete w h k raw).isNone then rejected := rejected+1
    for cut in cuts do
      verify "whole stream" (same raw h w n k cut)
      reads := reads+1
  for i in [:raw.length] do
    let short := raw.take i
    let bent := raw.modify i fun b => b ^^^ UInt8.ofNat (2^((i*5)%8))
    for damaged in [short,bent] do
      if (readStream .complete 16 [] 300 damaged).isNone then rejected := rejected+1
      for cut in [marked damaged,fun _ => true] do
        verify "damaged stream" (same damaged [] 16 16 300 cut)
        reads := reads+1
  -- The window of the format, with a chain and with a tree.
  for (h,k) in [([],1000),((List.range 300).map UInt8.ofNat,1000),([],len-1)] do
    let serial := readStream .complete 32768 h k raw
    verify "full window" (decode (marked raw) .complete 32768 h k raw == serial)
    verify "full window in rounds" (rounds 32768 (Planes.decoder (Fused.policy 32768) 32768)
      (fun _ => 0) (workers .complete raw (marked raw)) raw h k 0 == serial)
    verify "full window with a tree" (join (workers .complete raw (marked raw))
      (assemble (n := 32768) treeScan (Fused.policy 32768) h) k raw == serial)
    reads := reads+2
    if k == 1000 then
      verify "array program with the full window"
        ((program 32768 (Fused.policy 32768) h (runs.map Extent.data)).map (·.toList) ==
          serial.map (·.1))
  -- A distance that reaches before the stream shows only when the runs are joined.
  let far := pack (Splice.encode 0 [.fixed (body fixedLL fixedD [.lit 1]),.stored [] [],
    .fixed (body fixedLL fixedD [.copy 5 3])])
  verify "the second run decodes alone" ((work (8*far.length) (source .complete far)
    (marked far) 56).any fun c => (trace (Fused.policy 16) 16 c.data).isSome)
  for h in [[],[9,8,7],[9,8,7,6]] do
    verify "a distance too far" (same far h 16 16 9 (marked far))
    verify "history decides" ((readStream .complete 16 h 9 far).isSome == (h.length == 4))
    reads := reads+1
  -- Twenty marks in one stored block. Behind each one a block starts that ends with the
  -- stored block, and every worker reads the rest of the stream.
  let bait : Bytes := (List.range 20).flatMap fun j =>
    mark ++ [0,UInt8.ofNat (172-9*j),0,UInt8.ofNat (83+9*j),255]
  let crowded := pack (Splice.encode 0 [.stored [] (bait ++ [0]),
    .fixed (body fixedLL fixedD (List.replicate 100 (.lit 65)))])
  let size := 8*crowded.length
  let reports := (List.range size).filterMap (workers .complete crowded (marked crowded))
  verify "wrong starts multiply the work" (reports.length == 21 && reports.all (·.last) &&
    (reports.map (·.data.length)).sum == 4011 &&
    (BlockWalk.read size (source .complete crowded) 0).map (·.1.length) == some 281)
  verify "the serial result" (same crowded [] 16 16 1000 (marked crowded))
  return (reads,rejected,right.length,wrong.length)

/-! ## Schedules and placement -/

open Workers in
/-- Hand ready jobs to idle workers. Jobs that `urgent` selects from the ended ones come
    first, the others follow in the order of the list. -/
def simulate {J : Type} [BEq J] (P : Plan J) (p : Nat) (order : List J)
    (urgent : (J → Bool) → J → Bool := fun _ _ => false) : List (J × Nat) :=
  Id.run do
    let mut started : List (J × Nat) := []
    let mut waiting := order
    let mut t := 0
    while !waiting.isEmpty do
      let mut more := true
      while more do
        more := false
        if (started.countP fun (j,a) => t < a+P.cost j) < p then
          let now := started
          let ended (i : J) : Bool := now.any fun (k,a) => k == i && a+P.cost i ≤ t
          let ready := waiting.filter fun j => (P.needs j).all ended
          if let some j := ready.find? (urgent ended) <|> ready.head? then
            started := (j,t)::started
            waiting := waiting.erase j
            more := true
      t := t+1
    return started

open Workers in
/-- The conditions of a valid greedy schedule, tested at every time step. -/
def lawful {J : Type} (P : Plan J) (p : Nat) (s : J → Nat) : Bool :=
  let steps := List.range (P.makespan s+1)
  P.jobs.all (fun j => (P.needs j).all fun i => P.finish s i ≤ s j) &&
    steps.all (fun t => P.running s t ≤ p) &&
    P.jobs.all fun j => (List.range (s j)).all fun t =>
      P.running s t ≥ p || (P.needs j).any fun i => t < P.finish s i

open Workers in
/-- An instance of the scaling theorem. A serial decoder costs 1 per byte, the phases cost
    2 and 1 and a window step costs 1000. On long streams 64 workers are 21 times as fast. -/
example : ∃ K N, ∀ size : Nat → Nat, N ≤ total size K → (∀ k < K, size k ≤ total size K/K+1) →
    ∃ s, (bytePlan K 1000 2 1 size).Valid 64 s ∧
      21 ≤ speedup (total size K) ((bytePlan K 1000 2 1 size).makespan s) := by
  obtain ⟨K,N,fast⟩ := linear_scaling (p := 64) (a := 1) (dc := 2) (rc := 1) 1000 (by decide)
    (by decide) (ε := 1/64) (by grind)
  refine ⟨K,N,fun size long even => ?_⟩
  obtain ⟨⟨s,ok,rate⟩,_⟩ := fast size long even
  rw [Nat.one_mul] at rate
  refine ⟨s,ok,Rat.le_trans ?_ rate⟩
  grind

open Workers in
/-- Simulated schedules against the bounds. -/
def schedules : IO Nat := do
  let mut count := 0
  let start {J : Type} [BEq J] (xs : List (J × Nat)) (j : J) : Nat := (xs.lookup j).getD 0
  for p in [1,2,3,5,8] do
    for K in [1,2,3,6,9] do
      for seed in [:4] do
        let cost (salt top k : Nat) : Nat := (roll (roll (seed*131+salt*17+k)))/4096%(top+1)
        let (w,d,r) := (cost 1 3,cost 2 9,cost 3 6)
        let P := chainPlan K w d r
        for order in [P.jobs,P.jobs.reverse] do
          let s := start (simulate P p order)
          verify "greedy chain" (lawful P p s)
          let T := P.makespan s
          verify "chain time" (p*T ≤ total d K+total r K+total w K+(p-1)*(9+total w K+6))
          verify "chain floors" (total w K ≤ T && P.work ≤ p*T)
          let t := ((List.range K).map fun k => P.finish s (.decode k)).foldl max 0
          verify "merge latency" (p*(T-t) ≤ total w K+total r K+(p-1)*(total w K+6))
          count := count+1
        -- Some chunks are clean. Only the longest uncut part of the chain counts.
        let clean (k : Nat) : Bool := (k*k+seed)%3 == 0
        let C := cutPlan clean K w d r
        let s := start (simulate C p C.jobs)
        let W := ((List.range K).map (chained clean w)).foldl max 0
        verify "cut chain" (lawful C p s &&
          p*C.makespan s ≤ total d K+total r K+total w K+(p-1)*(9+W+6))
        count := count+1
        -- Wrong starts in front of the right ones. Known jobs of the chain come first.
        let extra := 4
        let Q := noisyPlan K extra w (fun k => if k < K then d k else 12) r
        let bad := (List.range extra).map fun k => Step.decode (K+k)
        let s := start (simulate Q p (P.jobs.take 1 ++ bad ++ P.jobs.drop 1)
          fun ended j => P.jobs.contains j && (after j).all ended)
        verify "the chain comes first" (lawful Q p s && bad.all fun i => P.jobs.all fun j =>
          s j ≤ s i || (after j).any fun k => s i < Q.finish s k)
        verify "wrong starts cost no time" (P.jobs.all fun j =>
          Q.finish s j ≤ total d K+total r K+total w K)
        count := count+1
    for e in [0,1,2,3] do
      let (d,r) := (fun k => (k*k+3)%7,fun k => (5*k+1)%4)
      for tau in [0,1,4] do
        let P := treePlan e tau d r
        let s := start (simulate P p P.jobs)
        verify "greedy tree" (lawful P p s)
        verify "tree time" (p*P.makespan s ≤
          total d (2^e)+total r (2^e)+2*2^e*tau+(p-1)*(6+2*e*tau+3))
        count := count+1
  -- The stream lengths that the scaling theorem asks for.
  for p in [1,2,4] do
    for m in [1,2] do
      let (dc,rc,tau) := (2,1,3)
      let K := 2*m*p
      let N := 2*m*(p*(dc+rc+K*tau))
      let size (k : Nat) := N/K+if k < N%K then 1 else 0
      let P := bytePlan K tau dc rc size
      let s := start (simulate P p P.jobs)
      verify "scaling" (total size K == N && lawful P p s &&
        m*p*P.makespan s ≤ (m+1)*(dc+rc)*N)
      -- One round: S = m p bytes make decoding and resolving as long as the window chain.
      let P := bytePlan (m*p) tau dc rc fun _ => m*p
      let s := start (simulate P p P.jobs)
      let t := ((List.range (m*p)).map fun k => P.finish s (.decode k)).foldl max 0
      verify "round" (lawful P p s && m*p*tau ≤ (dc+rc)*(m*p) && (dc+rc)*(m*p) ≤ m*(tau*p) &&
        P.makespan s ≤ (m+2)*((dc+rc)*(m*p)) && P.makespan s-t ≤ (m+(m+1)*m)*tau*p)
      count := count+2
  return count

/-- Pieces written at their offsets in every order. -/
def placement : IO Unit := do
  let pieces : List Bytes := [[1,2,3],[],[4],[5,6,7,8]]
  let offsets := starts 0 pieces
  let buffer := List.replicate 10 (255 : UInt8)
  for a in [:4] do
    for b in [:3] do
      for c in [:2] do
        let first := offsets.drop a ++ offsets.take a
        let second := first.take 1 ++ (first.drop 1).drop b ++ (first.drop 1).take b
        let jobs := second.take 2 ++ (second.drop 2).drop c ++ (second.drop 2).take c
        verify "placement" (placeAll buffer jobs == [1,2,3,4,5,6,7,8,255,255])
  -- Bit fragments of an encoder. All but the last one end at byte boundaries.
  for size in [:12] do
    let bits (k : Nat) : Bits := (List.range k).map fun i => (i*i+k)%3 == 0
    let fragments := [bits 16,[],bits 8,bits 24,bits size]
    let whole := pack fragments.flatten
    verify "fragments" (placeAll (List.replicate whole.length 7)
      (starts 0 (fragments.map pack)).reverse == whole)
  -- The balanced tree has the least depth.
  for k in [:70] do
    let tree := TreeScan.balance 0 ((List.range k).map (·+1))
    verify "balanced depth" (tree.leaves == List.range (k+1) &&
      k+1 ≤ 2^tree.depth && (tree.depth == 0 || 2^(tree.depth-1) < k+1))

end Checks.ParallelDecoding

namespace Checks
open ParallelDecoding

def parallelDecoding : IO Unit := do
  let t ← divisions
  let (segments,kept,offered) ← tails
  let (reads,rejected,right,wrong) ← streams
  let count ← schedules
  placement
  verify "both outcomes occur" (t.accepted > 0 && t.late > 0 && t.rejected > t.late &&
    t.references > 0 && t.clean > 0 && kept > 0 && kept < offered && rejected > 0 &&
    right > 1 && wrong > 0)
  IO.println s!"checked {t.divisions} chunk divisions ({t.accepted} token lists, {t.rejected} \
    rejected, {t.late} of them for their history only, {t.references} window references, \
    {t.clean} clean tails), {segments} tidy segments ({kept} of {offered} copies stay), \
    {reads} parallel reads ({right} right marks, {wrong} wrong, {rejected} rejected) \
    and {count} schedules"

end Checks
