import Checks.ParallelDecoding

/-! Finders with the newest positions, joined segments, meta-blocks read without the output
    in front of them, stripes, unknown rings, waiting copies and the cost model. -/

namespace Checks.ParallelBrotli
open RCompress Wire LZ
open ParallelDecoding (roll tokens divide simulate lawful)

/-- Bytes with repetitions at many distances. -/
def sample (n seed letters : Nat) : Bytes := Id.run do
  let mut s := seed
  let mut a : Array UInt8 := #[]
  for _ in [:n] do
    if n ≤ a.size then break
    s := roll s
    let l := (s/65536)%23+1
    s := roll s
    let d := (s/65536)%(min 1200 (a.size+1))+1
    s := roll s
    if (s/65536)%3 == 0 || a.size < d then
      for _ in [:l%5+1] do
        s := roll s
        a := a.push (UInt8.ofNat ((s/65536)%letters))
    else
      for _ in [:l] do a := a.push (a[a.size-d]?.getD 0)
  return (a.toList.take n)

/-- Records of 29 bytes. Three quarters of each are the same in all of them. -/
def records (n : Nat) : Bytes := (List.range n).map fun i =>
  if i%29 < 21 then UInt8.ofNat (i%29*7) else UInt8.ofNat ((i*i*5+i/29*13)%251)

/-- The lists of a division, without empty ones. -/
def cut (sizes : List Nat) (a : Bytes) : List Bytes :=
  match sizes with
  | [] => if a.isEmpty then [] else [a]
  | n::ns => if a.isEmpty then [] else a.take (n+1) :: cut ns (a.drop (n+1))

/-! ## Finder -/

def hash (xs : Bytes) : Nat := ((xs.headD 0).toNat+3*((xs.drop 1).headD 0).toNat)%8

/-- A usual program: every bucket is a ring of K slots with a counter. It returns the
    distances from position i, from the newest slot on, as far as the window reaches. -/
def slots (K W : Nat) (a : Bytes) (i : Nat) : Nat → List Nat :=
  let keys := ((List.range (a.length+1)).map fun j => hash (a.drop j)).toArray
  let (slot,count) := Id.run do
    let mut slot := Array.replicate (8*K) 0
    let mut count := Array.replicate 8 0
    for j in [:i] do
      let b := keys[j]?.getD 0
      slot := slot.set! (K*b+(count[b]?.getD 0)%K) j
      count := count.set! b (count[b]?.getD 0+1)
    return (slot,count)
  fun b =>
    let c := count[b]?.getD 0
    ((List.range (min K c)).map fun r => i-slot[K*b+(c-1-r)%K]?.getD 0).filter (· ≤ W)

open Newest in
/-- Every bucket of the model against the program, for the whole history and for its last
    bytes, and two finders that are not local. -/
def finders : IO (Nat × Nat × Nat) := do
  let mut rows := 0
  let mut uneven := 0
  for (K,W) in [(1,3),(2,7),(3,16),(4,33)] do
    for n in [0,1,6,15,16,17,33,34,50] do
      for seed in [:3] do
        let a := sample (n+8) (seed*97+n) 4
        let (h,s) := (a.take n,a.drop n)
        for j in [0,1,7] do
          let whole := slots K W a (n+j)
          let part := slots K W (retain W h ++ s) (min W n+j)
          for b in [:8] do
            verify "the program and the model" (offers K W hash always h s j b == whole b)
            verify "the last window is enough" (whole b == part b)
            rows := rows+1
        -- A table that is kept enters the last position with the next segment.
        if 0 < n then
          for b in [:8] do
            let keys := bucket hash (h++s)
            verify "kept table" (enterAll K keys (table K (bucket hash h) (List.range (n-1)))
              [n-1] b == table K keys (List.range n) b)
        -- Every fourth position. The buffer has to start on the grid.
        let on (i : Nat) := i%4 == 0
        for R in [W,W+1,W+2,W+3] do
          let same := (List.range 8).all fun b =>
            offers K W hash on (retain R h) s 5 b == offers K W hash on h s 5 b
          verify "grid" (same || (n-R)%4 != 0)
          if !same then uneven := uneven+1
  -- The table of a parse that enters the first position of every token only.
  let mut skipped := 0
  for n in [3,4,5,6,7,8] do
    for m in [:2^n] do
      let h : Bytes := (List.range n).map fun i => UInt8.ofNat (m/2^i%2)
      if [0,1].any fun b => skimmed 3 h b != skimmed 3 (retain 3 h) b then
        skipped := skipped+1
  return (rows,uneven,skipped)

/-! ## A small encoder -/

/-- A greedy parse that sees what the finder offers and nothing else. -/
def greedy (s : Bytes) (see : Nat → Newest.Sight) : List Token := Id.run do
  let mut out : Array Token := #[]
  let mut j := 0
  for _ in [:s.length] do
    if s.length ≤ j then break
    let x := see j
    let text := (x.window++x.rest).toArray
    let mut best := (0,0)
    for d in x.offers (hash x.rest) do
      let mut l := 0
      for i in [x.window.length:text.size] do
        if text[i]? != text[i-d]? then break
        l := l+1
      if best.2 < l then best := (d,l)
    if 3 ≤ best.2 then
      out := out.push (.copy best.1 best.2)
      j := j+best.2
    else
      out := out.push (.lit (s.getD j 0))
      j := j+1
  return out.toList

open Brotli Encode in
/-- A compressed meta-block with codes of its own that is not the last one. -/
def written (mode : Config) (n : Nat) (qs : List Packet) : Bits :=
  match train .payload mode qs with
  | some x => SegmentWriter.openHeader false n ++
      (preludeBits mode x.books ++ data mode.params x.books qs)
  | none => []

open Brotli Encode in
/-- The meta-block of some tokens. All distances are explicit, or they use the ring. -/
def coded (mode : Config) (ring : Option Recent) (ts : List Token) : Bits :=
  written mode (ReadAhead.extent ts) <| match ring with
    | none => direct mode (phrases ts)
    | some r => nearest mode r (phrases ts)

open Brotli in
def wide : Window := Encode.normal 10

open Brotli ReadAhead in
/-- One worker for each meta-block. Each starts with an unknown ring, at the bit and at the
    output position where the meta-block in front ends. -/
def workers (e : Environment) : Nat → Nat → Nat → Bits → Ahead (List (List Token) × Bits)
  | 0, _, _, _ => .invalid
  | fuel+1, bit, pos, bs =>
    match block e bit {} pos bs with
    | .invalid => .invalid
    | .blocked => .blocked
    | .done (true,ts,_,rest) => .done ([ts],rest)
    | .done (false,ts,_,rest) =>
      (workers e fuel (bit+(bs.length-rest.length)) (pos+extent ts) rest).map
        fun (tss,x) => (ts::tss,x)

open Brotli ReadAhead in
/-- The same if a worker that is blocked starts again with the ring in front of its
    meta-block. It also returns the number of these starts. -/
def restarted (e : Environment) : Nat → Nat → Recent → Nat → Bits →
    Ahead (List (List Token) × Nat)
  | 0, _, _, _, _ => .invalid
  | fuel+1, bit, r, pos, bs =>
    let first := block e bit {} pos bs
    let again := first matches .blocked
    match if again then block e bit (.known r) pos bs else first with
    | .invalid => .invalid
    | .blocked => .blocked
    | .done (true,ts,_,_) => .done ([ts],again.toNat)
    | .done (false,ts,q,rest) =>
      (restarted e fuel (bit+(bs.length-rest.length)) (q.over r) (pos+extent ts) rest).map
        fun (tss,n) => (ts::tss,n+again.toNat)

/-- What the workers know, with 238 in the places that wait, and the pass behind them. -/
def filled (h : Bytes) (tss : List (List Token)) : Bytes :=
  Deferred.settle (h ++ (Deferred.cellsOf Deferred.touches tss).map (·.getD 238))
    (Deferred.listsOf Deferred.touches h.length tss)

open Brotli Segments in
/-- Jobs of a local encoder against the serial encoder, and the stream of all pieces read by
    the formal decoder and by one worker for each meta-block. -/
def jobs (codec : Standard) : IO (Nat × Nat × Nat × Nat × Nat) := do
  let e := environment codec.context (ordinary codec) wide
  let mut divisions := 0
  let mut segments := 0
  let mut waiting := 0
  for (K,W,n,seed) in [(1,20,90,1),(2,48,170,2),(4,30,150,3),(3,64,200,4)] do
    let input := sample n seed 5
    for mode in [Encode.Config.mk 0 0,.mk 3 15] do
      let write (s : Bytes) (see : Nat → Newest.Sight) := coded mode none (greedy s see)
      let enc := onFinder K W hash id write
      let ss := cut [n/4,2,n/7,n/3] input
      let whole := serial id enc [] ss
      for i in [:ss.length+1] do
        let gs := [ss.take i,[],(ss.drop i).take 2,ss.drop (i+2)]
        let pieces := Segments.jobs W id enc [] gs
        verify "joined segments" (pieces.flatten == whole)
        -- The last job writes first.
        let all := wide.wire::pieces++[Brotli.stop]
        verify "pieces in reverse order" (((offsets 0 all).reverse.map fun (i,p) =>
          embed i p).foldl orBytes [] == pack (wide.wire++whole++Brotli.stop))
        divisions := divisions+1
      let wire := pack (wide.wire++whole++Brotli.stop)
      verify "the formal decoder" (decompress codec n wire == some input &&
        decompress codec (n-1) wire == none)
      let bits := (unpack wire).drop wide.wire.length
      let .done (tss,rest) := workers e 9 wide.wire.length 0 bits
        | throw <| IO.userError "a worker is blocked"
      verify "one worker for each segment" (tss == (serial id (onFinder K W hash id fun s see =>
        [greedy s see]) [] ss)++[[]] && rest.all (!·) && rest.length < 8)
      verify "all bytes" (filled [] tss == input)
      segments := segments+ss.length
      waiting := waiting+(Deferred.listsOf Deferred.touches 0 tss).length
      -- Raw meta-blocks have fill bits that depend on their position.
      let raw (_ s : Bytes) (pos : Nat) : Bits :=
        if s.length%2 = 0 then rawBlock pos s else coded mode none (s.map .lit)
      let mixed := serialAt id raw [] wide.wire.length ss
      verify "pieces with fill bits" (mixed == joinAt wide.wire.length
        (jobsAt W id raw [] [ss.take 1,ss.drop 1]))
      let wire := pack (wide.wire++mixed++Brotli.stop)
      verify "raw and compressed segments" (decompress codec n wire == some input)
      let .done (tss,_) := workers e 9 wide.wire.length 0 ((unpack wire).drop wide.wire.length)
        | throw <| IO.userError "a raw meta-block is blocked"
      verify "raw tokens" (filled [] tss == input)
  -- The proved encoder with a window of 1008 bytes, with and without short codes.
  let P := SegmentWriter.reference 10 3 512 8
  let legal : Encode.legal 10 := ⟨by decide,by decide⟩
  let plain : SegmentWriter.Choices 10 {} :=
    {parse := P, spelling := SegmentWriter.explicit legal {}}
  let own := {plain with spelling := SegmentWriter.own legal {}}
  let parse (ss : List Bytes) := serial id (fun h s => [P.tokens h s]) [] ss ++ [[]]
  let mut short := 0
  let mut sizes : List Nat := []
  for input in [sample 4200 7 11,records 4200] do
    let ss := cut [1200,600,1300] input
    let tokens := parse ss
    for C in [plain,own] do
      let wire := SegmentWriter.stream C [] [] [ss]
      sizes := sizes++[wire.length]
      verify "larger segments" (decompress codec 4200 wire == some input)
      let .done (tss,_) := workers e 9 wide.wire.length 0 ((unpack wire).drop wide.wire.length)
        | throw <| IO.userError "a larger segment is blocked"
      verify "larger segments ahead" (tss == tokens && filled [] tss == input &&
        (List.zipWith (Deferred.finish Deferred.touches)
          (Deferred.fronts Deferred.touches wide.size [] tss) tss).flatten == input)
    segments := segments+ss.length
    waiting := waiting+(Deferred.listsOf Deferred.touches 0 tokens).length
    short := short+(tokens.flatMap fun ts => (own.spelling.packets (Encode.phrases ts)).filter
      fun q => q.index.any fun i => i.code < 16).length
  -- Short codes help in the records and not in the other text.
  verify "sizes" (match sizes with
    | [plain,short,plain',short'] => plain < short && short' < plain'
    | _ => false)
  let input := records 2100
  let ss := cut [600,300,650] input
  for gs in [ss.map ([·]),[[],ss.take 1,ss.drop 1]] do
    verify "the number of jobs" (SegmentWriter.stream own [] [] gs ==
      SegmentWriter.stream own [] [] [ss])
    divisions := divisions+1
  -- The middle segment is noise. A rule that compares the sizes writes it raw.
  let noise := (List.range 500).foldl (fun a _ => roll (a.headD 77)::a) []
  let mixed := [records 700,noise.map fun x => UInt8.ofNat (x/65536),records 600]
  let rule := {own with store := fun s x => decide (8*s.length+32 < x.length)}
  let wire := SegmentWriter.stream rule [] [] [mixed]
  verify "raw segments" (decompress codec 1800 wire == some mixed.flatten &&
    wire == SegmentWriter.stream rule [] [] [mixed.take 1,mixed.drop 1] &&
    wire.length < (SegmentWriter.stream own [] [] [mixed]).length)
  let .done (tss,_) := workers e 9 wide.wire.length 0 ((unpack wire).drop wide.wire.length)
    | throw <| IO.userError "a raw segment is blocked"
  verify "raw segments ahead" (tss == SegmentWriter.tokensOf rule [] mixed &&
    tss[1]? == mixed[1]?.map (·.map Token.lit) && filled [] tss == mixed.flatten)
  segments := segments+3
  -- Segments that use the distances of the segments in front of them.
  let mut starts := 0
  for (mode,input) in [(Encode.Config.mk 0 0,records 2100),(.mk 1 3,sample 2100 3 5)] do
    let tokens := parse (cut [600,300,650] input)
    let mut bits : Bits := []
    let mut r : Recent := {}
    let mut pos := 0
    for ts in tokens.dropLast do
      let piece := coded mode (some r) ts
      let .done (_,us,q,[]) := ReadAhead.block e (wide.wire.length+bits.length) (.known r) pos
        piece | throw <| IO.userError "a known ring"
      verify "tokens behind a known ring" (us == ts)
      bits := bits++piece
      r := q.over r
      pos := pos+ReadAhead.extent ts
    let wire := pack (wide.wire++bits++Brotli.stop)
    verify "distances of other segments" (decompress codec input.length wire == some input)
    let .done (tss,n) := restarted e 9 wide.wire.length {} 0 ((unpack wire).drop wide.wire.length)
      | throw <| IO.userError "a worker with the ring is blocked"
    verify "workers that start again" (tss == tokens && filled [] tss == input)
    segments := segments+tokens.length-1
    starts := starts+n
  -- The first segment has literal contexts. It is read in order, the others ahead of it.
  let first := SegmentWriter.openHeader false 2 ++ ContextWitness.books ++ [true]
  let later := sample 60 9 3
  let text := [97,99]++later++input
  let wire := SegmentWriter.stream own [97,99] first [[later],[],[input]]
  let bits := (unpack wire).drop wide.wire.length
  verify "contexts in front" (workers e 9 wide.wire.length 0 bits == .blocked &&
    restarted e 9 wide.wire.length {} 0 bits == .blocked)
  let some (false,h,rest) := readMeta e wide.wire.length {} 9 bits
    | throw <| IO.userError "the first segment"
  let .done (tss,_) := workers e 9 (wide.wire.length+first.length) 2 rest
    | throw <| IO.userError "a worker behind contexts"
  verify "workers behind contexts" (h.bytes == #[97,99] && filled h.bytes.toList tss == text &&
    decompress codec text.length wire == some text)
  return (divisions,segments,waiting,short,starts)

/-! ## Reading ahead -/

open Brotli ReadAhead in
/-- What a worker says about some bits against the formal reader behind a history. It knows
    the whole ring in front or nothing of it. -/
def agrees (e : Environment) (bit : Nat) (q : Partial) (h : History) (bs : Bits) : Bool :=
  let text := h.bytes.toList
  match block e bit q text.length bs, readMeta e bit h 100000 bs with
  | .invalid, formal => formal.isNone
  | .blocked, _ => true
  | .done _, none => false
  | .done (last,ts,q',rest), some (last',next,rest') => last == last' && rest == rest' &&
    q'.over h.recent == next.recent &&
      (decode e.limits text ts).map (text++·) == some next.bytes.toList

structure Tally where
  done : Nat := 0
  blocked : Nat := 0
  invalid : Nat := 0

open Brotli ReadAhead in
def Tally.count {α : Type} (t : Tally) : Ahead α → Tally
  | .done _ => {t with done := t.done+1}
  | .blocked => {t with blocked := t.blocked+1}
  | .invalid => {t with invalid := t.invalid+1}

open Brotli ReadAhead Encode in
/-- Whole and damaged meta-blocks behind several histories. -/
def reading (codec : Standard) : IO (Tally × Nat) := do
  let e := environment codec.context (ordinary codec) wide
  let histories (n : Nat) : List History := [⟨(sample n 5 3).toArray,{}⟩,
    ⟨(sample n 6 200).toArray,⟨7,3,2,9⟩⟩,⟨(sample n 8 2).toArray,⟨1,1,40,5⟩⟩]
  let mut t : Tally := {}
  for (n,seed) in [(3,1),(40,2),(1007,3),(1008,4),(1300,5)] do
    let front := (min n wide.size)
    let ts := tokens ⟨wide.size,2,30⟩ 14 (seed*31) n false
    for (mode,ring) in [(Config.mk 0 0,none),(.mk 2 7,none),(.mk 0 0,some {}),(.mk 1 3,some {})] do
      let bits := coded mode ring ts
      let got := block e 1 {} n (bits++[true])
      verify "explicit distances never block" (ring.isSome || got ==
        .done (false,ts,(match got with | .done x => x.2.2.1 | _ => {}),[true]))
      let known := block e 1 (.known {}) n (bits++[true])
      verify "a known ring never blocks" (known matches .done (false,_,_,[true]))
      t := (t.count got).count known
      for h in histories n do
        verify "whole meta-block" (agrees e 1 {} h (bits++[true]) &&
          agrees e 1 (.known h.recent) h (bits++[true]))
      -- Behind one window the position does not count.
      if wide.size ≤ n then
        verify "deep" (got == block e 1 {} front (bits++[true]) &&
          got == block e 1 {} (n+12345) (bits++[true]))
      for i in [:bits.length/4] do
        let bent := bits.modify (4*i+seed%4) (!·)
        for h in (histories n).take (if i%5 == 0 then 3 else 1) do
          verify "damaged meta-block" (agrees e 1 {} h bent && agrees e 1 (.known h.recent) h bent)
        t := (t.count (block e 1 {} n bent)).count (block e 1 (.known {}) n bent)
        if i%4 == 0 then
          let short := bits.take (4*i)
          verify "short meta-block" (agrees e 1 {} ⟨(sample n 5 3).toArray,{}⟩ short)
          t := t.count (block e 1 {} n short)
  -- A distance behind the reach is a dictionary word. One more byte in front and the same
  -- bits are a copy, or another word of another length.
  let reach := 100
  let mut words := 0
  for index in [0,5,1024,5*1024+3] do
    let size := ((lookup 4 (ordinary codec).staticLists index).getD []).length
    let ps := [Packet.mk [65,66] 4 false (some (numeric (Config.params {}) (reach+3+index)))]
    let bits := written {} (2+size) ps
    let texts := [reach-1,reach,reach+1,reach+3+index].map fun n =>
      block e 1 {} n bits
    for n in [reach-1,reach,reach+1,min 1008 (reach+3+index)] do
      for h in histories n do verify "dictionary word" (agrees e 1 {} h bits)
    let .done (_,ts,_,_) := block e 1 {} reach bits | throw <| IO.userError "word"
    verify "a word is made of literals" (ts.all (· matches .lit _) && ts.length == 2+size)
    if texts.any fun x => x != block e 1 {} reach bits then words := words+1
  -- Literal contexts. The same bits are different texts, and a worker says so.
  let place := environment contextTables {staticLists := []} ⟨16,false⟩
  for (x,text) in [(0,[0,97,99]),(1,[1,99,98])] do
    let wire := ContextWitness.stream x
    verify "contexts" (Brotli.decode contextTables {staticLists := []} false 3 wire == some text)
    verify "contexts block" (workers place 3 1 0 ((unpack wire).drop 1) == .blocked)
  verify "books of the witness" (((coding false).run ContextWitness.books).any fun ((_,c),rest) =>
    rest.isEmpty && c.litMap == ContextWitness.coder.litMap && decide (¬c.Flat))
  return (t,words)

/-! ## Stripes -/

/-- The codebooks of `ContextWitness` with a second symbol in the first tree. A wrong last byte
    changes the literals then, but not the number of their bits. -/
def evenBooks : Bits :=
  let books := Brotli.ContextWitness.books
  books.take 88 ++ (low 2 1 ++ low 2 1 ++ low 8 96 ++ low 8 97) ++ books.drop 100

open Brotli Encode in
/-- A meta-block behind the history `h`, where the stripe starts behind `start` bytes. Kind 0
    has two literals with contexts, 1 a dictionary word, 2 copies from the stripe and 3 raw
    bytes. The others break the rules: 4 copies from the stripe in front, and 5 uses the last
    distance, which can be one of the stripe in front. -/
def metaBlock (codec : Standard) (kind seed start : Nat) (h : History) (bit : Nat) : Bits :=
  let text := h.bytes.toList
  let parse := (SegmentWriter.reference 10 3 512 8).tokens
  match kind with
  | 0 =>
    let few := seed%2 == 0 && (h.prior 1).toNat%64 == 0
    SegmentWriter.openHeader false 2 ++ (if seed%2 == 0 then ContextWitness.books else evenBooks) ++
      (if few then [seed%3 == 0] else [seed%3 == 0,seed%5 == 0])
  | 1 =>
    let index := seed%1024
    let size := ((lookup 4 (ordinary codec).staticLists index).getD []).length
    let distance := min wide.size (text.length+2)+1+index
    written {} (2+size) [⟨[65,66],4,false,some (numeric (Config.params {}) distance)⟩]
  | 2 => coded {} none (parse (text.drop start) (sample 210 seed 3))
  | 3 => SegmentWriter.rawSegment (sample (seed%5+1) seed 200 ++ [UInt8.ofNat (seed%2*64)]) bit
  | 4 => coded {} none (parse text ((text.take start).drop (start-40)))
  | _ => written {} 5 [⟨[67],4,false,some ⟨0,0⟩⟩]

open Brotli in
/-- A stream with a list of kinds for every stripe, the claims of its markers and its text.
    The formal reader gives the history behind every meta-block. -/
def striped (codec : Standard) (seed : Nat) (plan : List (List Nat)) :
    Option (Bytes × List Stripe.Part × Bytes) := do
  let e := environment codec.context (ordinary codec) wide
  let mut h : History := {}
  let mut bits : Bits := wide.wire
  let mut parts : List Stripe.Part := []
  let mut s := seed
  for kinds in plan do
    let (start,front) := (h.bytes.size,bits.length)
    let claim := Stripe.Claim.of h.bytes.toList
    for kind in kinds do
      s := roll s
      let piece := metaBlock codec kind (s/65536) start h bits.length
      let (false,next,[]) ← readMeta e bits.length h 100000 piece | none
      h := next
      bits := bits++piece
    let m := Stripe.Claim.of h.bytes.toList
    bits := bits++Meta.chunk false bits.length [UInt8.ofNat m.pos,m.older,m.newest]
    parts := parts++[⟨claim,bits.length-front⟩]
  return (pack (bits++Brotli.stop),parts,h.bytes.toList)

structure Stripes where
  streams : Nat := 0
  stripes : Nat := 0
  /-- Wrong claims and streams that break a rule. The workers are not accepted. -/
  refused : Nat := 0
  /-- Results that are wrong if the two claimed bytes are not compared. -/
  loose : Nat := 0
  /-- Damaged streams whose workers are accepted, and those with an error. -/
  damaged : Nat := 0
  errors : Nat := 0

open Brotli in
/-- Workers with the guarded reader against the formal decoder, for right and wrong claims
    and for damaged streams. -/
def stripes (codec : Standard) : IO Stripes := do
  let fast (fits : Stripe.Claim → Stripe.Claim → Bool) :=
    Stripe.fast fits codec.context (ordinary codec) false
  -- The parallel decoder and the serial one.
  let same (limit : Nat) (parts : List Stripe.Part) (wire : Bytes) : Bool :=
    Stripe.parallel Stripe.equal codec.context (ordinary codec) false limit parts wire ==
      decompress codec limit wire
  let mut t : Stripes := {}
  for (seed,plan) in [(1,[[3],[0,2],[0,1]]),(2,[[0,3],[0,1,2],[2,1]]),(3,[[2,3],[0],[0,3],[0,2]]),
      (4,[[2,2,1],[1,2,2],[2,1,0,2],[0,1]]),(5,[[3],[],[0,3,0],[1,1]]),(6,[[0,2,3,1]]),
      (7,[[2,3],[0,4]]),(8,[[2,3],[0,2],[3,5]]),(9,[[2],[2,5],[0,1]]),(10,[[3,5],[0,2]])] do
    let some (wire,parts,text) := striped codec seed plan
      | throw <| IO.userError "a stream with stripes"
    let n := text.length
    verify "text of the stripes" (decompress codec n wire == some text)
    -- The first stripe may use the ring that every stream starts with, and the ninth plan sets
    -- the last distance in the same stripe.
    let tame := !(plan.drop 1).any fun kinds => kinds.contains 4 || kinds.head? == some 5 ||
      kinds == [3,5]
    verify "workers of the stripes" (fast Stripe.equal n parts wire ==
      if tame then some text else none)
    verify "limit" (fast Stripe.equal (n-1) parts wire == none && same (n-1) parts wire)
    verify "one worker" (fast Stripe.equal n [⟨{},0⟩] wire == some text)
    t := {t with
      streams := t.streams+1
      stripes := t.stripes+plan.length
      refused := t.refused+(if tame then 0 else 1)}
    for i in [1:parts.length] do
      for change in [fun p : Stripe.Part => {p with claim.newest := p.claim.newest+1},
          fun p => {p with claim.newest := p.claim.newest+64-p.claim.newest%64},
          fun p => {p with claim.older := p.claim.older+1},
          fun p => {p with claim.pos := p.claim.pos+1},
          fun p => {p with claim.pos := p.claim.pos-1}] do
        let wrong := parts.modify i change
        if wrong != parts then
          verify "wrong claim" (fast Stripe.equal n wrong wire == none && same n wrong wire)
          t := {t with refused := t.refused+1}
          if (fast Stripe.loose n wrong wire).any (· != text) then
            t := {t with loose := t.loose+1}
      for by_ in [1,8,40] do
        let wrong := parts.modify (i-1) fun p => {p with bits := p.bits+by_}
        verify "wrong length" (fast Stripe.equal n wrong wire == none && same n wrong wire)
        t := {t with refused := t.refused+1}
    for j in [:40] do
      let bent := wire.modify (j*wire.length/40) (· ^^^ UInt8.ofNat (2^((j*5+seed)%8)))
      let serial := decompress codec (n+9) bent
      verify "damaged stripes" (Stripe.parallel Stripe.equal codec.context (ordinary codec) false
        (n+9) parts bent == serial)
      if (fast Stripe.equal (n+9) parts bent).isSome then t := {t with damaged := t.damaged+1}
      if serial.isNone then t := {t with errors := t.errors+1}
  -- The proved encoder.
  let legal : Encode.legal 10 := ⟨by decide,by decide⟩
  let C : SegmentWriter.Choices 10 {} := {
    parse := SegmentWriter.reference 10 3 512 8
    spelling := SegmentWriter.own legal {}
    store := fun s x => decide (8*s.length+32 < x.length)}
  let mark (h : Bytes) (n : Nat) : Bytes := [UInt8.ofNat h.length,UInt8.ofNat n]
  for (n,input) in [(3100,sample 3100 3 6),(2600,records 2600),(900,sample 900 8 250)] do
    let gs := [cut [400,300] (input.take 1200),cut [200] ((input.drop 1200).take 900),
      cut [] (input.drop 2100)]
    let wire := Stripe.written C mark gs
    let parts := Stripe.marks C mark [] wide.wire.length gs
    verify "encoder for stripes" (fast Stripe.equal n parts wire == some input &&
      decompress codec n wire == some input)
    t := {t with streams := t.streams+1, stripes := t.stripes+gs.length}
  return t

/-! ## Unknown rings -/

open Brotli Partial in
/-- Lists of distance codes behind an unknown ring against serial runs. -/
def rings : IO (Nat × Nat) := do
  let mut read := 0
  let mut open_ := 0
  let p : Distances := ⟨1,4,false⟩
  for seed in [:1500] do
    let mut s := roll seed
    let mut us : List Use := []
    for _ in [:seed%7] do
      s := roll s
      let code := if (s/65536)%3 == 0 then (s/1024)%16 else 16+(s/1024)%12
      s := roll s
      us := ⟨code,(s/65536)%2^p.bits code,(s/4096)%40⟩::us
    let own : List Use := (⟨17,0,99⟩::⟨19,0,99⟩::us).drop (2-seed%3)
    let front : List Recent := [{},⟨5,6,7,8⟩,⟨100,2,30,1⟩,⟨3,3,3,3⟩]
    match ({} : Partial).run p own with
    | some (ds,behind) =>
      read := read+1
      for r in front do
        verify "serial distances" (r.run p own == some (ds,behind.over r))
        verify "ring behind" (decide (behind.Agrees (behind.over r)))
        verify "known ring" ((known r).run p own == some (ds,known (behind.over r)))
    | none =>
      let runs := front.map fun r => (r.run p own).map (·.1)
      if runs.any (· != runs.headD none) then open_ := open_+1
  return (read,open_)

/-! ## Waiting copies -/

/-- The same as a program on arrays. Every segment decides alone which copies wait. Then
    one pass runs them. The buffer starts with a wrong value in every place. -/
def program (h : Bytes) (tss : List (List Token)) : Bytes := Id.run do
  let total := (tss.flatten.map Token.size).sum
  let mut buf := h.toArray ++ Array.replicate total (238 : UInt8)
  let mut known := Array.replicate (h.length+total) false
  let mut waits : Array (Nat × Nat × Nat) := #[]
  let mut at_ := h.length
  for ts in tss do
    let start := at_
    for t in ts do
      match t with
      | .lit b =>
        buf := buf.set! at_ b
        known := known.set! at_ true
        at_ := at_+1
      | .copy d l =>
        if start+d ≤ at_ && (List.range (min d l)).all fun i => known[at_-d+i]?.getD false then
          for i in [at_:at_+l] do
            buf := buf.set! i (buf[i-d]?.getD 0)
            known := known.set! i true
        else waits := waits.push (at_,d,l)
        at_ := at_+l
  for (place,d,l) in waits do
    for i in [place:place+l] do buf := buf.set! i (buf[i-d]?.getD 0)
  return buf.toList.drop h.length

structure Waits where
  lists : Nat := 0
  copies : Nat := 0
  /-- Copies that the next window depends on. -/
  chain : Nat := 0
  /-- Lists that fail in the reverse order. -/
  order : Nat := 0
  /-- Lists that fail if a worker forgets that some of its own bytes wait. -/
  careless : Nat := 0

open Deferred Provenance in
def copies : IO Waits := do
  let mut w : Waits := {}
  for (n,p,count) in [(16,Limits.mk 16 3 9,9),(5,⟨5,2,12⟩,9),(1,⟨1,1,4⟩,7),(40,⟨40,3,20⟩,12)] do
    for seed in [:40] do
      let h := sample (n+seed%5) (seed+11) 9
      let ts := tokens p count (seed*977+n) h.length false
      let some out := decode p h ts | throw <| IO.userError "tokens"
      for mask in [0,1,2,4,18,37,74,85,2^count-1] do
        let tss := divide mask ts
        verify "array program" (program h tss == out)
        for rule in [touches,fun _ _ _ => true,fun cells d n => touches cells d n || n > 4] do
          let lists := listsOf rule h.length tss
          let buf := h ++ (cellsOf rule tss).map (·.getD 238)
          verify "one pass" (settle buf lists == h++out)
          verify "waiting bytes" ((lists.map Patch.length).sum == (cellsOf rule tss).countP
            Option.isNone)
          verify "windows in order" ((List.zipWith (finish rule)
            (fronts rule n (retain n h) tss) tss).flatten == out)
          let some ss := tss.mapM (trace p n) | throw <| IO.userError "maps"
          verify "windows from a tree" ((List.zipWith (fun x ts => finish rule x.toList ts)
            (treeScan (frame n h) (ss.map tailOf)) tss).flatten == out)
        let lists := listsOf touches h.length tss
        let buf := h ++ (cellsOf touches tss).map (·.getD 238)
        let (keep,skip,_) := need (fun j => decide (buf.length ≤ j+n)) lists
        verify "two passes" (settle (settle buf keep) skip == h++out &&
          keep.length+skip.length == lists.length)
        let forget (cells : List Cell) (d _ : Nat) := decide (cells.length < d)
        let wrong := settle (h ++ (cellsOf forget tss).map (·.getD 238))
          (listsOf forget h.length tss)
        w := ⟨w.lists+1,w.copies+lists.length,w.chain+keep.length,
          w.order+(if settle buf lists.reverse == h++out then 0 else 1),
          w.careless+(if wrong == h++out then 0 else 1)⟩
  return w

/-! ## Costs -/

open Workers in
/-- An instance: a serial decoder costs 4 per byte, reading ahead 5, a waiting byte 1, and
    three quarters of the bytes wait. One pass over them is never more than 16/3 times as
    fast. With a window for each segment 64 workers reach 40. -/
example : (∀ (K p : Nat) (size late d r : Nat → Nat) (s : Step → Nat),
      (replayPlan K 1 d late r).Valid p s →
        (3/4 : Rat)*(total size K : Rat) ≤ (total late K : Rat) →
          speedup (4*total size K) ((replayPlan K 1 d late r).makespan s) ≤ 16/3) ∧
    ∃ K N, ∀ size late : Nat → Nat, N ≤ total size K →
      (∀ k < K, size k ≤ total size K/K+1) → (∀ k < K, late k ≤ size k) →
        (total late K : Rat) ≤ (3/4)*(total size K : Rat) →
          ∀ s, (latePlan K 1000 1 (fun k => 5*size k) late).Greedy 64 s →
            40 ≤ speedup (4*total size K)
              ((latePlan K 1000 1 (fun k => 5*size k) late).makespan s) := by
  constructor
  · intro K p size late d r s ok share
    have top := replay_ceiling (a := 4) ok (by decide) (by decide +kernel) share
    exact Rat.le_trans top (by decide +kernel)
  · obtain ⟨K,N,fast⟩ := late_no_ceiling (p := 64) (a := 4) (dc := 5) (rc := 1) (f := 3/4) 1000
      (by decide) (by decide) (by decide +kernel) (ε := 1/16) (by decide +kernel)
    exact ⟨K,N,fun size late long even part share s greedy =>
      Rat.le_trans (by decide +kernel) (fast size late long even part share s greedy)⟩

open Workers in
/-- Simulated schedules of both plans. -/
def schedules : IO Nat := do
  let mut count := 0
  for p in [1,2,4,7,16] do
    for (K,S,rc,dc,tau) in [(4,6,1,2,1),(9,4,2,1,3),(12,5,1,3,2)] do
      for seed in [:4] do
        let size (_ : Nat) := S
        let late (k : Nat) := (roll (roll (seed*131+k))/4096)%(S+1)
        let start (xs : List (Step × Nat)) (j : Step) : Nat := (xs.lookup j).getD 0
        let P := replayPlan K rc (fun k => dc*size k) late fun _ => 0
        let s := start (simulate P p P.jobs)
        verify "serial pass" (lawful P p s && rc*total late K ≤ P.makespan s &&
          dc*total size K+rc*total late K ≤ p*P.makespan s)
        let Q := latePlan K tau rc (fun k => dc*size k) late
        let s := start (simulate Q p Q.jobs)
        verify "windows only" (lawful Q p s && p*Q.makespan s ≤
          dc*total size K+rc*total late K+K*tau+(p-1)*((dc+rc)*S+K*tau))
        count := count+2
  return count

end Checks.ParallelBrotli

namespace Checks
open RCompress ParallelBrotli

def parallelBrotli : IO Unit := do
  let some codec := Brotli.standard | throw <| IO.userError "Brotli dictionary"
  let (rows,uneven,skipped) ← finders
  let (divisions,segments,waiting,short,starts) ← jobs codec
  let (t,words) ← reading codec
  let marked ← stripes codec
  let (read,open_) ← rings
  let w ← copies
  let count ← schedules
  verify "all outcomes occur" (uneven > 0 && skipped > 0 && waiting > 0 && short > 0 &&
    starts > 0 && t.done > 0 && t.blocked > 0 && t.invalid > 0 && words > 0 &&
    marked.loose > 0 && marked.damaged > 0 && marked.errors > 0 && read > 0 && open_ > 0 &&
    w.order > 0 && w.careless > 0 && 0 < w.chain && w.chain < w.copies)
  IO.println s!"checked {rows} finder rows ({uneven} uneven grids, {skipped} histories with \
    skipped positions), {divisions} job divisions of {segments} Brotli segments ({waiting} \
    waiting copies, {short} short codes, {starts} read again with the ring), \
    {t.done+t.blocked+t.invalid} meta-blocks ahead ({t.blocked} blocked, {t.invalid} \
    invalid, {words} words that depend on the position), {marked.stripes} stripes of \
    {marked.streams} streams ({marked.refused} refused, {marked.loose} wrong without the test \
    of two bytes, {marked.damaged} accepted after damage, {marked.errors} with an error), \
    {read} code lists behind unknown rings ({open_} open), {w.lists} drafts ({w.copies} \
    waiting copies, {w.chain} for the next window, {w.order} lists wrong in reverse, \
    {w.careless} without the test of own bytes) and {count} schedules"

end Checks
