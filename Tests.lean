import RCompress
import Checks.Framing
import Checks.Highway
import Checks.Sources
import Checks.Resume
import Checks.Archive
import Checks.Cuts
import Checks.Matches
import Checks.Writer
import Checks.Shortest
import Checks.Adaptive
import Checks.Group
import Checks.Aliases
import Checks.ZstdPrice
import Checks.Preview
import Checks.Gaps
import Checks.BitPath
import Checks.Staging
import Checks.Books
import Checks.Training
import Checks.HeaderRuns
import Checks.Joint
import Checks.ZeroGrid
import Checks.Refit
import Checks.Reprice
import Checks.FeeOrder
import Checks.RangeMinima
import Checks.Demand
import Checks.Partitions
import Checks.SharedSuffix
import Checks.Rings
import Checks.Refills
import Checks.Live
import Checks.WireReplay
import Checks.Scans
import Checks.ZlibStates
import Checks.Integrity
import Checks.Members
import Checks.Bank
import Checks.LiteralTrees
import Checks.Exchange
import Checks.Schedule
import Checks.Ceilings
import Checks.Forward
import Checks.FieldLayouts
import Checks.SparseFSE
import Checks.Phase
import Checks.ZstdSources
import Checks.ByteDriver
import Checks.ZstdStream
import Checks.BrotliRuns
import Checks.BrotliBooks
import Checks.TrainingBrotli
import Checks.BrotliPhrases
import Checks.RollingHistory
import Checks.RollingSplits
import Checks.Jobs
import Checks.ParallelDecoding
import Checks.ParallelLZMA
import Checks.BlockPlans

open RCompress

def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"failed {label}"

def costs : IO Unit := do
  let a : Cost := ⟨10, 4, 2⟩
  let b : Cost := ⟨12, 2, 4⟩
  check "serial composition" (a.thenDo b == ⟨22, 6, 4⟩)
  check "incomparable costs" (decide (¬a.NoWorse b ∧ ¬b.NoWorse a))
  IO.println "cost checks passed"

open RCompress.LZ

def streaming : IO Unit := do
  let p : Limits := ⟨4, 3, 258⟩
  let h : Bytes := [9, 8, 1, 2]
  let ts : List Token := [.copy 2 7, .lit 3, .copy 4 5]
  let out : Bytes := [1,2,1,2,1,2,1,3,1,2,1,3,1]
  check "overlap, literal and history boundary" (decode p h ts == some out)
  let initial := start p h out.length
  for i in [:ts.length + 1] do
    let result := chain (feed p initial (ts.take i)) fun s =>
      chain (feed p s []) fun s' => feed p s' (ts.drop i)
    match result with
    | .ok (actual, s) =>
      check "token split" (actual == out && s == ⟨[2,1,3,1], 0⟩)
    | .error e => throw <| IO.userError s!"unexpected fault {repr e}"
  for t in [Token.copy 0 3, .copy 5 3, .copy 1 0, .copy 3 2, .copy 1 259] do
    match advance p (start p (0 :: h) 300) t with
    | .error .invalid => pure ()
    | _ => throw <| IO.userError s!"accepted invalid {repr t}"
  match feed p (start p h (out.length - 1)) ts with
  | .error .outputLimit => pure ()
  | _ => throw <| IO.userError "output limit"
  match advance p initial (.copy 0 (2^48)) with
  | .error .outputLimit => pure ()
  | _ => throw <| IO.userError "limit precedence"
  check "missing history" ((decode p [] [.copy 1 3]).isNone)
  check "maximum length" (decode p [42] [.copy 1 258] == some (List.replicate 258 42))
  IO.println "overlap, malformed tokens, bounds and token splits passed"

open RCompress.Experiments

def oracleChecks : IO Unit := do
  let cases := boundedWords 10
  check "binary word coverage" (cases.length == 2047)
  let mut losses := 0
  let mut count := 0
  for s in cases do
    let all := enumerate small [] s
    count := count + all.length
    check "oracle agreement" (all.all fun ts => decode small [] ts == some s)
    let bits := simpleBits (best small [] s simpleBits)
    check "minimum" (all.all fun ts => bits ≤ simpleBits ts)
    if gap s > 0 then losses := losses + 1
  check "parse count" (count == 14801)
  check "greedy losses" (losses == 102)
  check "first greedy gap" (gap trap == 8)
  let a : Cost := ⟨12, 1, 1⟩
  let b : Cost := ⟨8, 4, 1⟩
  let c : Cost := ⟨12, 4, 1⟩
  check "frontier" (frontier [a, b, a, c] == [a,b])
  IO.println s!"oracle passed {cases.length} words, {count} parses, {losses} greedy losses"

open RCompress.Wire

def bitChecks : IO Unit := do
  let xs : List UInt8 := [0x80,0x01,0xfe,0x7f,0x81]
  for x in [:256] do
    let b := UInt8.ofNat x
    check "octet" (pack (unpack [b]) == [b])
    check "MSB-first" (readHigh 8 (high 8 x ++ [true]) == some (x,[true]))
    check "LSB-first" (readLow 8 (low 8 x ++ [false]) == some (x,[false]))
  check "wire packing" (pack (low 3 3 ++ high 8 0x71 ++ high 7 0) == [0x73,0x04,0x00])
  for k in [:8] do
    let bits := low k 85
    for n in [:6] do
      let input := xs.take n
      let full := bits ++ unpack input
      for w in [:50] do
        check "buffer semantics" (Reservoir.observe ((Reservoir.ofBits bits).request input w) ==
          readLow w full)
        check "end padding" (unpack (pack (full.take w)) == align (full.take w))
        check "combined fields" (joined (w/3) (w-w/3) full == sequential (w/3) (w-w/3) full)
  IO.println "bit order, octets, buffer and field fusion passed"

open RCompress.Deflate

def fixedChecks : IO Unit := do
  for s in [:288] do
    check "fixed alphabet" (fixedRead (fixedWord s ++ [true,false]) == some (s,[true,false]))
  for d in [1:32769] do
    let bits := emit fixedLL fixedD (some (.copy d 258))
    check "distance item" (readItem fixedLL fixedD (bits ++ [true]) ==
      some (some (.copy d 258), [true]))
  for n in [3:259] do
    let t := Token.copy 32768 n
    check "length item" (readItem fixedLL fixedD (emit fixedLL fixedD (some t)) ==
      some (some t, []))
  let invalid (fragment : Bits) := inflateFixed [] 1024
    (pack (low 3 3 ++ fragment ++ fixedWord 256)) == none
  for unused in [286,287] do
    check "reserved length" ((readItem fixedLL fixedD (fixedWord unused ++ low 32 0)).isNone)
  for unused in [30,31] do
    check "reserved offset" ((readItem fixedLL fixedD
      (fixedWord 257 ++ high 5 unused ++ low 13 0)).isNone)
  check "outside length interval" (invalid (fixedWord 284 ++ low 5 31 ++ high 5 0))
  check "unused extra pattern" ((readItem fixedLL fixedD
    (fixedWord 284 ++ low 5 31 ++ high 5 0)).isNone)
  check "initial copy" (invalid (fixedWord 257 ++ high 5 0))
  check "fixed padding" (inflateFixed [] 0 [3,252] == some [])
  check "extra byte" ((inflateFixed [] 0 [3,0,0]).isNone)
  check "reserved block" ((inflateFixed [] 0 [7,0]).isNone)
  check "limit" ((inflateFixed [] 8 (optimalFixed [] trap)).isNone)
  let refABC : Bytes := [0x73,0x74,0x72,0x76,0x84,0x21,0x00]
  let ref19 : Bytes := [0x4b,0x4c,0x4a,0x4e,0x49,0x4d,0x4b,0xcf,0xc8,0xcc,0xca,0xce,0xc9,0xcd,
    0xcb,0x2f,0x28,0x2c,0x2a,0x4e,0x1c,0x15,0xa2,0x54,0x08,0x00]
  check "gzip fixed payload" (inflateFixed [] 12 refABC == some "ABCABCABCABC".toUTF8.toList)
  check "extra bits" (inflateFixed [] 342 ref19 ==
    some (List.replicate 18 "abcdefghijklmnopqrs".toUTF8.toList).flatten)
  check "empty and nonempty truncations" ((List.range ref19.length).all fun k =>
    (inflateFixed [] 342 (ref19.take k)).isNone)
  check "preset history" (inflateFixed (List.replicate 32768 42) 258
    (serializeFixed [.copy 32768 258]) == some (List.replicate 258 42))
  check "fixed literal set" (inflateFixed [] 256 (serializeFixed
    ((List.range 256).map fun x => .lit (UInt8.ofNat x))) == some ((List.range 256).map UInt8.ofNat))
  IO.println "fixed DEFLATE alphabet, 32768 distances, 256 lengths and negative cases passed"

open RCompress.Zstd

def zstdSequenceChecks : IO Unit := do
  let seqs := fun (vs : List Nat) => vs.map fun v => Sequence.mk 0 v 3
  let localChoice := seqs [10,11,1,10]
  let cheaper := seqs [10,11,3,2]
  check "repeat reprice" (decide (reprice Nat.log2 initial localChoice = some cheaper))
  let replay := execute ⟨32,[],.rfc⟩ initial [0,1,2,3,4,5,6,7] [42] 13
  let expected : Option (Bytes × Repeats) := some ([1,2,3,3,4,5,7,1,2,3,3,4,42], ⟨7,7,8⟩)
  check "same output and continuation" (replay localChoice == expected && replay cheaper == expected)
  check "zero predecessor" ((resolve initial 0 3).isNone)
  check "zero value" ((resolve initial 1 0).isNone)
  check "repeated slot two" (resolve initial 0 1 == some ⟨4,1,8⟩)
  check "repeat upper slot" (resolve initial 0 2 == some ⟨8,1,4⟩)
  check "insufficient literals" ((execute ⟨32,[],.rfc⟩ initial [] [] 8 [⟨1,1,3⟩]).isNone)
  check "overlap" (execute ⟨32,[],.rfc⟩ initial [] [20,21] 5 [⟨1,1,3⟩] ==
    some ([20,20,20,20,21],initial))
  check "literal leftovers charged" ((execute ⟨32,[],.rfc⟩ initial [] [20,21] 4 [⟨1,1,3⟩]).isNone)
  let edge := fun rule => execute ⟨4,[5],rule⟩ initial [1,2,3,4] [] 3
  check "strict distance endpoint" ((edge .rfc (seqs [7])).isNone)
  check "inclusive distance endpoint" ((edge .inclusive (seqs [7])).isSome)
  check "dictionary through endpoint" ((edge .rfc (seqs [8])).isSome)
  check "dictionary before endpoint" ((edge .inclusive (seqs [8])).isNone)
  check "five slots" ((DP.run Nat.log2 initial fiveWitness).labels.length == 5)
  IO.println "Zstandard sequence semantics, endpoint profiles and five-state repricing passed"

def zstdFrameChecks : IO Unit := do
  for n in [:256] do
    let xs := magic ++ [UInt8.ofNat n] ++ List.replicate 13 0
    match readHeader xs with
    | some (h,_) =>
      check "reserved header" (n / 8 % 2 == 0)
      check "header checksum flag" (h.checksum == (n / 4 % 2 == 1))
    | none => check "valid header" (n / 8 % 2 == 1)
  check "HTTP window" (windowSize 104 == httpMax && windowSize 105 > httpMax)
  let read := decodePlain httpMax
  let ref : Bytes := magic ++ [0x20,1,9,0,0,65]
  check "Zstd CLI literal" (read 1 ref == some [65])
  check "unused header bit" (read 1 (magic ++ [0x30,1,9,0,0,65]) == some [65])
  check "reserved block" ((read 1 (magic ++ [0x20,1,7,0,0])).isNone)
  check "undersized window" ((read 2 (magic ++ [0x20,1,17,0,0,65,66])).isNone)
  check "wrong content size" ((read 2 (magic ++ [0x20,2,9,0,0,65])).isNone)
  check "missing last" ((read 1 (magic ++ [0x20,1,8,0,0,65])).isNone)
  check "zero-size block" (read 0 (magic ++ [0x20,0,1,0,0]) == some [])
  check "window rejection" ((read 1 (magic ++ [0,105,9,0,0,65])).isNone)
  check "window endpoint" (read 1 (magic ++ [0,104,9,0,0,65]) == some [65])
  for i in [:16] do
    let skip := little 4 (0x184d2a50+i) ++ little 4 3 ++ [7,8,9]
    check "skip" (read 2 (ref ++ skip ++ ref) == some [65,65])
    check "skip truncated" ((read 2 (skip.take 10)).isNone)
    check "total budget" ((read 1 (ref ++ skip ++ ref)).isNone)
  let large : Bytes := List.replicate 262145 0
  check "RLE multiblock" (read large.length (encodePlain large) == some large)
  check "RLE truncation" ((read 262144 (encodePlain large)).isNone)
  check "RLE encoded size" ((encodePlain large).length == 18)
  let compressed : Bytes := magic ++ [0x20,0x12,0x6d,0,0,0x38,104,101,108,108,111,32,10,1,0,49,74,17]
  check "compressed envelope" ((readFrame compressed).isSome && (read 18 compressed).isNone)
  check "truncated frames" ((List.range compressed.length).all fun n =>
    (readFrame (compressed.take n)).isNone)
  IO.println "Zstandard frames, all descriptors, RLE, skips and HTTP boundaries passed"

open RCompress.Zstd.FSE

def fseChecks : IO Unit := do
  for m in [1:514] do
    for x in [:m+1] do
      let suffix := [true,false,true]
      check "bounded FSE field" (getBound m (putBound m x ++ suffix) == some (x,suffix))
  for n in [:72] do
    let data := high n 219
    let raw := Reverse.finish data
    check "reverse sentinel" (Reverse.read raw == some data)
    check "last byte zero" ((Reverse.read (raw ++ [0])).isNone)
  for (log,counts) in [(6,defaultLL),(5,defaultOF),(6,defaultML),
      (5,[1] ++ List.replicate 26 0 ++ [-1,30]),(9,[510,1,-1]),(5,[-1,-1,30])] do
    let d : Description := ⟨log,counts⟩
    let bytes := d.bytes
    check "transmitted frequencies" (readDescription 9 256 (bytes ++ [0,33]) == some (d,[0,33]))
    check "table log" ((readDescription (log-1) 256 bytes).isNone)
    check "alphabet cap" ((readDescription 9 (counts.length-1) bytes).isNone)
    check "frequency truncation" ((List.range bytes.length).all fun n =>
      (readDescription 9 256 (bytes.take n)).isNone)
    let t := build log counts
    for s in [:counts.length] do
      if massAt counts s > 0 then
        check "layout" (t.checkLayout s)
        let index := t.compileOne s
        for y in [:t.cells.size] do
          check "table inverse" (t.linear s y == index.lookup y)
  check "one symbol table" ((readDescription 9 256 (Description.mk 5 [32]).bytes).isNone)
  IO.println "FSE truncated fields, counts, tables, inverse and sentinel checks passed"

def seqChecks : IO Unit := do
  for n in [0,1,127,128,255,256,32511,32512,98047] do
    check "variable count" (Seq.readAmount (Seq.writeAmount n ++ [42]) == some (n,[42]))
  for mode in [:256] do
    if mode % 4 != 0 then
      check "reserved mode" ((Seq.readTables (some Seq.defaults) [UInt8.ofNat mode,0,0,0]).isNone)
  check "missing prior" ((Seq.readTables none [0xfc]).isNone)
  check "repeat columns" (Seq.readTables (some Seq.defaults) [0xfc,33] == some (Seq.defaults,[33]))
  check "empty section" (Seq.readSection (some Seq.defaults) [0] == some ([],some Seq.defaults))
  check "empty section tail" ((Seq.readSection none [0,0]).isNone)
  let hello := [Sequence.mk 6 9 11]
  check "external default stream" (Seq.decodePayload Seq.defaults 1 [49,74,17] == some hello)
  check "backwards encoding" (Seq.encodePayload Seq.defaults hello == some [49,74,17])
  check "external length 257" (Seq.decodePayload Seq.defaults 1 [126,10,96,1] ==
    some [Sequence.mk 2 1 257])
  check "extra useful bit" ((Seq.decodePayload Seq.defaults 1 [0,49,74,17]).isNone)
  check "RLE columns" ((Seq.readSection none [1,0x54,1,0,0,1]).map Prod.fst ==
    some [Sequence.mk 1 1 3])
  check "bad RLE symbol" ((Seq.readSection none [1,0x54,36,0,0,1]).isNone)
  let encoded := (Description.mk 6 defaultLL).bytes ++ (Description.mk 5 defaultOF).bytes ++
    (Description.mk 6 defaultML).bytes
  check "transmitted columns" (Seq.readSection none ([1,0xa8] ++ encoded ++ [49,74,17]) ==
    some (hello,some Seq.defaults))
  for k in [3,4,12,32,35,36,43,258,259,4098,131074] do
    for paired in [true,false] do
      let qs := OffsetWire.exampleSeq k paired
      let some raw := Seq.standard qs | throw <| IO.userError "default sequence encoding"
      check "whole sequence section" (Seq.readSection none raw == some (qs,some Seq.defaults))
  IO.println "interleaved FSE payloads and all sequence table modes passed"

def literalChecks : IO Unit := do
  for n in [0,1,31,32,4095,4096,131072] do
    for k in [:2] do
      let bytes := Literals.rawHeader k n
      check "raw literal sizes" (Literals.readHeader (bytes ++ [7]) ==
        some (Literals.raw k n,[7]))
  for n in [6,1023,1024,16383,16384,131072] do
    for k in [2,3] do
      let bytes := Literals.header k n n true
      check "four-stream sizes" (Literals.readHeader (bytes ++ [2,3]) ==
        some (Literals.Header.mk k n n true,[2,3]))
  check "four-stream input minimum" ((Literals.readHeader (Literals.header 2 5 12 true)).isNone)
  check "four-stream packed minimum" ((Literals.readHeader (Literals.header 2 12 5 true)).isNone)
  check "missing repeat tree" ((Literals.read none 10 (Literals.header 3 0 1 false ++ [1])).isNone)
  check "invalid weights" ((Huffman.finish [2,2]).isNone && (Huffman.finish [1,2,2]).isNone)
  check "literal code order" (Weights.exampleRead [16,13] == some [0,1,5,4] &&
    Weights.exampleRead [1,13] == some [0,1,4,5])
  for direct in [false,true] do
    for four in [false,true] do
      let some frame := Weights.demo direct four | throw <| IO.userError "missing frame"
      let some (.standard _ [b] none,[]) := readFrame frame | throw <| IO.userError "bad frame"
      let some (out,some book,[0]) := Literals.read none 8 b.payload |
        throw <| IO.userError "bad literal stream"
      check "literal data" (out == Weights.sample)
      check "literal output cap" ((Literals.read none 7 b.payload).isNone)
      let repeated := Literals.reuse book four Weights.sample
      let some (out',some _,[]) := Literals.read (some book) 8 repeated |
        throw <| IO.userError "bad repeated stream"
      check "treeless" (out' == out)
      check "truncated literal payload" ((List.range repeated.length).all fun i =>
        (Literals.read (some book) 8 (repeated.take i)).isNone)
  IO.println "Zstandard literal headers, dual-state weights and one/four streams passed"

def decoderChecks : IO Unit := do
  for (n,crc) in [(0,1373170073),(1,3674548072),(3,2108656804),(4,1559420596),
      (8,3403357115),(16,371489842),(31,770377786),(32,1885547765),(33,589364065),
      (64,1203251737),(258,2250517443),(4096,853064667)] do
    check "Zstandard content checksum" (XXH.checksum (List.replicate n 0) == crc)
  let sample := (List.range 99).map UInt8.ofNat
  for i in [:100] do
    let partialHash := XXH.feed XXH.start (sample.take i)
    check "striped checksum" (XXH.result (XXH.feed partialHash (sample.drop i)) == XXH.hash sample)
  let hello : Bytes := magic ++ [0x20,0x12,0x6d,0,0,0x38,104,101,108,108,111,32,10,1,0,49,74,17]
  let out := "hello hello hello\n".toUTF8.toList
  check "compressed frame" (Zstd.decode http 18 hello == some out)
  check "cumulative limit" ((Zstd.decode http 35 (hello ++ hello)).isNone)
  check "multiple frames" (Zstd.decode http 36 (hello ++ hello) == some (out ++ out))
  for pair in [true,false] do
    let some raw := OffsetWire.frame 12 pair | throw <| IO.userError "missing frame"
    check "offset witness" (Zstd.decode http 56 raw == (OffsetWire.output 12 pair).map Prod.fst)
  for direct in [true,false] do
    for four in [true,false] do
      let some raw := Weights.demo direct four | throw <| IO.userError "missing weights"
      check "Huffman frame" (Zstd.decode http 8 raw == some Weights.sample)
  let checkFrame : Bytes := magic ++ [0x24,12,97,0,0] ++ "ABCABCABCABC".toUTF8.toList
  check "frame checksum" (Zstd.decode http 12 (checkFrame ++ [204,19,153,115]) ==
    some "ABCABCABCABC".toUTF8.toList)
  check "bad checksum" ((Zstd.decode http 12 (checkFrame ++ [205,19,153,115])).isNone)
  check "missing checksum" ((Zstd.decode http 12 checkFrame).isNone)
  check "missing dictionary" ((Zstd.decode http 1 (magic ++ [33,7,1,9,0,0,65])).isNone)
  check "raw dictionary minimum" ((rawDictionary [0,1,2,3,4,5,6]).isNone)
  check "public dictionary ids" (!permittedId {http with publicUse := true} 7 &&
    permittedId {http with publicUse := true} 42839)
  let dict := little 4 0xec30a437 ++ little 4 42839 ++ Weights.exampleHeader ++
    (Description.mk 5 defaultOF).bytes ++ (Description.mk 6 defaultML).bytes ++
    (Description.mk 6 defaultLL).bytes ++ little 4 1 ++ little 4 4 ++ little 4 8 ++
    Weights.sample
  check "formatted dictionary" ((readDictionary .rfc dict).map Dictionary.content == some Weights.sample)
  check "dictionary truncation" ((readDictionary .rfc (dict.take 16)).isNone)
  IO.println "Zstandard checksums, dictionary parsing and composed frame execution passed"

def runBlocks (engine : Context → Tracks → Bytes → Nat → List Block → Option (Bytes × Tracks))
    (ctx : Context) (bs : List Block) : Option (Bytes × Repeats) :=
  (engine ctx noTracks [] 35 bs).map fun (b,t) => (b,t.repeats)

def bufferChecks : IO Unit := do
  let qs := OffsetWire.exampleSeq 31 true
  let c : Context := ⟨128,[],.rfc⟩
  for k in [0,4,7,8,12,15,29,30,31,34,60,132,133,999] do
    let pool := OffsetWire.seed
    check "indexed replay equivalent" (execute c initial [] pool k qs ==
      executeIndexed c initial [] pool k qs)
  for d in [1,2,4,31,32,33,258,32768] do
    let bytes := (List.range d).map UInt8.ofNat
    let result := appendCopy bytes.toArray d 258
    check "array overlap" (result.toList == bytes ++ periodic bytes d 258)
  let first := (List.range 16).map UInt8.ofNat
  let blocks : List Block := [⟨false,0,16,first⟩,⟨false,0,16,first⟩,
    ⟨true,2,7,[0,1,84,0,0,0,1]⟩]
  for rule in [WindowRule.rfc,.inclusive] do
    let ctx : Context := ⟨16,[8,9,7],rule⟩
    let actual : Option (Bytes × Repeats) := runBlocks boundedBlocks ctx blocks
    let expected : Option (Bytes × Repeats) := some (first ++ first ++ [12,13,14],⟨4,1,8⟩)
    check "capped block history" (runBlocks Zstd.blocks ctx blocks == actual && actual == expected)
  IO.println "indexed overlap, replay and trimmed block history passed"

def dynamicChecks : IO Unit := do
  let sizes (b : Dynamic.Books) :=
    Dynamic.menu.map fun f => (Dynamic.attempt .complete b f).map List.length
  check "dense tree menu" (sizes Dynamic.dense == [some 1335,some 313,some 409])
  check "cross tree menu" (sizes Headers.crossing == [some 1107,some 99,some 104])
  check "cross boundary in one description" (Headers.emptyBlock ==
    [5,225,37,217,182,109,219,182,109,167,238,63,66])
  let data := Headers.crossHeader ++ body Headers.crossing.ll Headers.crossing.dd []
  check "cross boundary" (Dynamic.readPayload .complete [] 0 (data ++ [true]) ==
    some ([],[true]))
  let header := Dynamic.denseHeader
  check "header truncation" ((List.range header.length).all fun n =>
    (Dynamic.readHeader .complete (header.take n)).isNone)
  let run := (Dynamic.Run.mk 16 0).bits Headers.rle
  check "missing previous" ((Dynamic.readWidths Headers.rle none 3 run).isNone)
  check "repeat exceeds count" ((Dynamic.readWidths Headers.rle (some 1) 2 run).isNone)
  check "active zero copy" (Dynamic.readWidths Headers.rle (some 0) 3 run == some ([0,0,0],[]))
  check "bad literal count" ((Dynamic.readHeader .complete (List.replicate 128 true)).isNone)
  check "missing end marker" ((Dynamic.make .complete 257 (List.replicate 258 0)).isNone)
  check "oversubscribed" ((Dynamic.make .complete 257 (List.replicate 258 1)).isNone)
  check "all literals" ((Dynamic.make .complete 257 (Headers.crossing.literals ++ [0])).isSome)
  check "139 cost" ((Dynamic.DP.optimize Headers.rle none (List.replicate 139 0)).map
    List.length == some 13)
  IO.println "dynamic header costs, boundary repeat, count checks and termination passed"

def blockChecks : IO Unit := do
  let packed := MixedBlocks.raw
  let src := MixedBlocks.plain
  check "mixed DEFLATE" (inflate 12 packed == some src)
  check "mixed limit" ((inflate 11 packed).isNone)
  check "distance limit" ((Deflate.readStream .complete 3 [] 12 packed).isNone)
  check "distance endpoint" ((Deflate.readStream .complete 4 [] 12 packed).isSome)
  check "preserve container bytes" (Deflate.readStream .complete 32768 [] 12
    (packed ++ [19,42,0]) == some (src,[19,42,0]))
  check "strict raw suffix" ((inflate 12 (packed ++ [0])).isNone)
  check "truncated blocks" ((List.range packed.length).all fun k =>
    (inflate 12 (packed.take k)).isNone)
  for xs in [([] : Bytes),[1],[7,0,0],[1,0,0,0,0],[1,2,0,253,255,1],[0,0,0,255,255]] do
    check "invalid block" ((inflate 65536 xs).isNone)
  for n in [0,1,255,256,65534,65535,65536,131070,131071] do
    let xs : Bytes := List.replicate n 17
    let raw := Deflate.store xs
    check "stored sizes" (raw.length == n+5*max 1 ((n+65534)/65535))
    check "multiple stored" (inflate n raw == some xs)
  for s in [trap,([] : Bytes), MixedBlocks.plain] do
    let ts := greedy limits [] s
    let best := Deflate.select s ts
    check "block selection" (inflate s.length best == some s &&
      (Deflate.alternatives s ts).all (fun z => best.length ≤ z.length))
  IO.println "DEFLATE block composition, stored boundaries and trailing bytes passed"

def checksumChecks : IO Unit := do
  let vector := "123456789".toUTF8.toList
  check "CRC-32" (CRC.digest4 vector == 0xcbf43926 && CRC.checksum [] == 0)
  check "Adler-32" (Adler.checksum vector == 0x091e01de && Adler.checksum [] == 1)
  let sample := (List.range 513).map UInt8.ofNat
  for i in [:514] do
    let x := sample.take i
    let y := sample.drop i
    let state := CRC.run CRC.init x
    check "CRC segment" (CRC.run CRC.init sample ==
      CRC.ticks (8*y.length) state ^^^ CRC.run 0 y)
    check "CRC lanes" (CRC.checksum x == CRC.digest4 x)
    check "Adler segment" (Adler.run Adler.start sample == Adler.reduce
      (Adler.combine (Adler.run Adler.start x) (Adler.run Adler.zero y) y.length))
  for n in [5551,5552,5553,5802,5803,5804,65536] do
    let xs : Bytes := List.replicate n 255
    check "Adler fixed" (Adler.checksum xs == Adler.digest xs)
    check "Adler dynamic" (Adler.grouped true Adler.start xs == Adler.run Adler.start xs)
  check "Adler maximum start" (Adler.batchSize Adler.start == 5803)
  let mut costs : List Nat := []
  for value in ([0,1,42,127,255] : List UInt8) do
    let xs := List.replicate 131072 value
    costs := Adler.reductions true Adler.start xs :: costs
    check "fixed reductions" (Adler.reductions false Adler.start xs == 24)
  check "adaptive reductions" (costs.reverse == [23,24,24,24,24])
  IO.println "CRC lanes, Adler reduction policies and chunk composition passed"

def changeByte (xs : Bytes) (i : Nat) := xs.set i ((xs[i]?.getD 0) ^^^ 1)

def wrapperChecks : IO Unit := do
  let z : Bytes := [0x78,0x5e,0x73,4,0,0,66,0,66]
  let g : Bytes := [31,139,8,0,0,0,0,0,0,3,115,4,0,139,158,217,211,1,0,0,0]
  check "zlib reference" (Zlib.decode none 1 z == some [65])
  check "gzip reference" (Gzip.decode 1 g == some [65])
  check "zlib trailing" (Zlib.read none 1 (z ++ [42,0]) == some ([65],[42,0]) &&
    (Zlib.decode none 1 (z ++ [42,0])).isNone)
  check "zlib FCHECK" ((Zlib.decode none 1 (changeByte z 1)).isNone)
  check "zlib method" ((Zlib.decode none 1 (changeByte z 0)).isNone)
  check "zlib Adler" ((Zlib.decode none 1 (changeByte z 8)).isNone)
  check "dictionary" (Zlib.decode (some Wrappers.dictionary) 8 Wrappers.seeded == some Wrappers.message)
  check "missing zlib dictionary" ((Zlib.decode none 8 Wrappers.seeded).isNone)
  check "wrong dictionary" ((Zlib.decode (some [4,5,6,7,8]) 8 Wrappers.seeded).isNone)
  for level in [:4] do
    for preset in [true,false] do
      let h := Zlib.Header.make level preset
      check "zlib flags" (Zlib.Header.read (h.bytes ++ [7]) == some (h,[7]))
  let g2 := Wrappers.extended trap
  check "concatenation" (Gzip.decode 10 (g ++ g2) == some (65 :: trap))
  check "gzip budget" ((Gzip.decode 9 (g ++ g2)).isNone)
  check "gzip later corruption" ((Gzip.decode 10 (g ++ changeByte g2 (g2.length-8))).isNone)
  check "bad ISIZE" ((Gzip.decode 1 (changeByte g 17)).isNone)
  check "reserved flags" ((Gzip.decode 1 (g.set 3 32)).isNone)
  check "bad header CRC" ((Gzip.decode 9 (changeByte g2 28)).isNone)
  check "bad method" ((Gzip.decode 1 (g.set 2 7)).isNone)
  check "absent member" ((Gzip.decode 0 []).isNone)
  check "unterminated name" ((Gzip.terminated [42,1,19]).isNone)
  check "extra subfield" (Gzip.readSubfield Wrappers.metadata.extra ==
    some (Gzip.Subfield.mk 65 112 [1,2,3],[]))
  check "reserved extra subfield" ((Gzip.readSubfield [65,0,0,0]).isNone)
  for i in [:g2.length] do
    check "truncated member" ((Gzip.decode 9 (g2.take i)).isNone)
  for i in [:z.length] do
    check "truncated zlib" ((Zlib.decode none 1 (z.take i)).isNone)
  IO.println "gzip members, metadata, CRC, zlib dictionaries and truncation passed"

def brotliCodeChecks : IO Unit := do
  let simpleInput (ids : List Nat) (shape : Bool) :=
    low 2 1 ++ Brotli.simpleBits 7 ids shape
  for (ids,skew) in [([4],false),([2,1],false),([6,0,2],false),([3,1,2,5],true),
      ([4,0,1,2],false)] do
    let bits := simpleInput ids skew
    let some (code,[true]) := (Brotli.prefixCode 7).run (bits ++ [true]) |
      throw <| IO.userError "simple code parse"
    for id in ids do
      check "simple code round trip" (code.symbol.run (code.word id ++ [false]) == some (id,[false]))
  for ids in [[7],[0,0],[1,4,1],[3,4,2,3]] do
    check "bad simple codes" (((Brotli.prefixCode 7).run (simpleInput ids false)).isNone)
  let some (c,[false,true]) := (Brotli.prefixCode 256).run (Brotli.uniformHeader ++ [false,true]) |
    throw <| IO.userError "uniform complex code"
  for id in [:256] do
    check "complex uniform alphabet" (c.symbol.run (high 8 id) == some (id,[]))
  check "oversubscribed repetition" (((Brotli.prefixCode 255).run Brotli.uniformHeader).isNone)
  for i in [:Brotli.uniformHeader.length] do
    check "complex truncation" (((Brotli.prefixCode 256).run (Brotli.uniformHeader.take i)).isNone)
  for r in [4,8] do
    for n in [3:705] do
      let digits := Brotli.digits r n
      let total := digits.foldl (fun x y => r*(x-2)+3+y) 0
      check "Brotli cumulative runs" (total == n && digits.all (fun x => x < r))
  IO.println "Brotli singleton, permutations, complex prefix and repeat checks passed"

def dictionaryChecks : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "Brotli data CRC or shape"
  check "base word" (s.dict.get 4 0 == some "time".toUTF8.toList)
  check "fermentation" (s.dict.get 4 (1024*9) == some "Time".toUTF8.toList)
  check "ferment malformed" (Brotli.applyUnits .ferment true [65,97,234,129] == [65,65,234,129])
  check "shift positive" (Brotli.applyUnits (.shift 1) true
    [127,192,0,225,128,128,240,128,128,128] == [0,192,1,225,128,129,240,128,128,129])
  check "shift negative" (Brotli.applyUnits (.shift 65535) false [0,65] == [127,65])
  check "shift incomplete" (Brotli.applyUnits (.shift 256) true [128,240,130] == [128,240,130])
  check "invalid transform parameter" ((Brotli.sharedAction 1 1).isNone)
  for n in [4:25] do
    let count := Brotli.population Brotli.depths n
    for i in [:count] do
      let word := s.dict.words.fetch n i
      check "dictionary word" (word.length == n && s.dict.get n i == some word)
    check "offset limit" ((s.dict.get n (s.dict.capacity n)).isNone)
    for idx in [:121] do
      let some bytes := s.dict.get n ((idx+1)*count-1) | throw <| IO.userError "transform"
      check "transform length" (bytes.length ≤ 37)
  check "context census" ((Brotli.Context.states s.context).length == 3168)
  for x in Brotli.Context.octets do
    for y in Brotli.Context.octets do
      let state := Brotli.Context.shift (y.toNat*16) x
      check "context fits" (state < 4096)
      for mode in [:4] do
        check "context selector" (Brotli.Context.context state mode ==
          Brotli.contextID s.context mode x y)
  IO.println "Brotli dictionary, transforms, census and 262144 context comparisons passed"

def commandChecks : IO Unit := do
  for n in [1:257] do
    check "small integer code" (Brotli.small.run (Brotli.putSmallCount n ++ [true]) ==
      some (n,[true]))
  for i in [:704] do
    let l := Brotli.insertIndex i
    let c := Brotli.copyIndex i
    check "combined command inverse" (l < 24 && c < 24 && Brotli.combine l c (i < 128) == i)
    let some lb := Brotli.inserts[l]? | throw <| IO.userError "bad insertion index"
    let some cb := Brotli.copies[c]? | throw <| IO.userError "bad copy index"
    for q in [Brotli.Command.mk lb.base cb.base (decide (i < 128)),
        Brotli.Command.mk lb.last cb.last (decide (i < 128))] do
      check "command tails" ((Brotli.commandLengths i).run (Brotli.tailOf q ++ [true,false]) ==
        some (q,[true,false]))
  let r : Brotli.Recent := {}
  check "initial distances" (((List.range 16).map r.short) ==
    [4,11,15,16,3,5,2,6,1,7,10,12,9,13,8,14])
  check "unrepresentable distance" (((Brotli.Distances.mk 0 0 false).distance
    {r with last := 1} 4).run [] |>.isNone)
  for p in [:4] do
    for d in [:16] do
      for large in [false,true] do
        let param : Brotli.Distances := ⟨p,d*2^p,large⟩
        for tag in [16:param.alphabet] do
          if param.allowed tag then
            let n := param.bits tag
            for extra in [0,2^n-1] do
              let delta := param.resolve r tag extra
              check "distance boundaries" (param.inverse delta == (tag,extra))
              check "distance cap" (if large then delta ≤ 2^63-4 else n ≤ 24)
  let order := List.range 256
  let values := [0,1,2,1,1,1,255,0,3,4,5]
  check "MTF" (Brotli.MTF.decode order (Brotli.MTF.encode order values) == some values)
  let compact := [(2,1),(0,30),(1,1),(0,5)]
  check "fused zero runs" (Brotli.MTF.replay order compact ==
    Brotli.MTF.decode order (Brotli.MTF.expand compact))
  check "illegal index" ((Brotli.MTF.decode [0,1] [2]).isNone)
  let m := [true] ++ low 4 1 ++ low 2 1 ++ Brotli.simpleBits 4 [2,3] false ++
    [false] ++ low 2 0 ++ [true,true]
  check "context map" ((Brotli.contextMap 5 2).run m == some (#[0,0,0,0,1],[]))
  check "context overrun" (((Brotli.contextMap 3 2).run m).isNone)
  IO.println "Brotli commands, distance endpoints, block counts and compact context maps passed"

def replayChecks : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "Brotli data"
  let e := Br.standardEnv s
  let out (n : Nat) (bits : Bits) :=
    (Brotli.compressed e {} n (bits ++ [true])).map fun (h,r) =>
      (h.bytes.toList,h.recent,r)
  let recent : Brotli.Recent := {}
  let lit := Br.oneCommand 65 ⟨3,4,false⟩ 16
  check "insert-only command" (out 3 lit == some ([65,65,65],recent,[true]))
  check "insert exceeds remaining" ((out 2 lit).isNone)
  let run := Br.oneCommand 65 ⟨1,4,false⟩ 16 ++ [false]
  check "overlap distance one" (out 5 run == some (List.replicate 5 65,⟨1,4,11,15⟩,[true]))
  check "copy overrun" ((out 4 run).isNone)
  let word := Br.oneCommand 0 ⟨0,4,false⟩ 16 ++ [false]
  check "static dictionary cache" (out 4 word == some ("time".toUTF8.toList,recent,[true]))
  check "shared copy crosses into history" ((Br.sharedCopy s).map (·.bytes.toList) ==
    some [7,8,9,10,2,3,7,8,9,10,2,3,7,8])
  check "zero-output loop" ((Br.stalled s).isNone)
  for k in [1,2,31,2048] do
    check "silent finite commands" ((Br.silentThenLiteral s k).map (fun (h,r) =>
      (h.bytes.toList,r)) == some ([65],[true]))
  IO.println "Brotli insert, copy, cache and silent progress cases passed"

def streamBrotliChecks : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "Brotli data"
  let ref : List (Bytes × Bytes) := [
    ([63],[]), ([15,0,128,65,3],[65]),
    ([31,17,0,0,164,20,64,114,16,69,144,169,195,115,250,5],"hello hello hello\n".toUTF8.toList),
    ([31,11,0,0,36,131,132,134,226,147,32,52],"ABCABCABCABC".toUTF8.toList),
    ([31,2,1,0,36,0,98,177,64,120],List.replicate 259 0)]
  for (encoded,plain) in ref do
    check "Brotli reference" (Brotli.decompress s plain.length encoded == some plain)
    for n in [:encoded.length] do
      check "truncated Brotli" ((Brotli.decompress s plain.length (encoded.take n)).isNone)
    check "surplus octet" ((Brotli.decompress s plain.length (encoded ++ [0])).isNone)
    unless plain.isEmpty do
      check "output cap" ((Brotli.decompress s (plain.length-1) encoded).isNone)
  for large in [false,true] do
    for n in [10:(if large then 63 else 25)] do
      let w : Brotli.Window := ⟨n,large⟩
      let raw := pack (w.wire ++ Brotli.stop)
      check "window" (Brotli.decode s.context (Brotli.ordinary s) large 0 raw == some [])
      if large then check "large opt-in" ((Brotli.decompress s 0 raw).isNone)
  for n in [0,9,63] do
    let w : Brotli.Window := ⟨n,true⟩
    check "large window limit" (((Brotli.window true).run w.wire).isNone)
  check "reserved extension" (((Brotli.window true).run (low 8 145 ++ low 6 30)).isNone)
  let metadata := pack ([false,true,false,true,true,false,true,false] ++ low 8 1 ++ unpack [8,9])
  check "metadata discarded" (Brotli.decompress s 0 metadata == some [])
  check "noncanonical metadata" ((Brotli.decompress s 0
    (pack ([false,true,false,true,true,false,false,true] ++ low 16 0 ++ unpack [42]))).isNone)
  check "reserved metadata" ((Brotli.decompress s 0 [58]).isNone)
  check "final fill" ((Brotli.decompress s 0 [134]).isNone)
  check "stored fill" ((Brotli.decompress s 1 [0,0,144,65,3]).isNone)
  for n in [0,1,2,3,4,5,6,10,18,65,97,193,258,1090,2114,6209,6210,22594,65536,65537] do
    let plain := List.replicate n 255
    let raw := Brotli.directStore plain
    check "stored bytes" (raw.length == Brotli.storedSize n)
    check "stored blocks" (Brotli.decompress s n raw == some plain)
    let best := Brotli.Uniform.choose Brotli.Uniform.fill plain
    check "size envelope" (best.length ≤ raw.length)
    check "adaptive" (Brotli.decompress s n best == some plain)
    if n > 0 then
      let fill := Brotli.Uniform.fill 255 n
      check "singleton size" (9 ≤ fill.length && fill.length ≤ 13)
      check "singleton" (Brotli.decompress s n fill == some plain)
  for n in [65537,1048576,1048577,16777216] do
    let enc := Brotli.Uniform.fill 0 n
    check "long insertion length" (enc.length == 13)
    check "reject oversized before literal expansion" ((Brotli.decompress s (n-1) enc).isNone)
  IO.println "Brotli streams, bounds, alignment, metadata and writers passed"

open Brotli.Uniform in
def tileChecks : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "Brotli data"
  for t in Tile.menu do
    for n in [1:48] do
      let enc := t.emit 87 n
      let want := if t.fits n then some (List.replicate n 87) else none
      check "exact tile acceptance" (Brotli.decompress s n enc == want)
      check "exact recognition" ((probe enc).isSome == t.fits n)
      check "shortcut" (fast s n enc == want)
  for n in [1,2,7,14,17,18,256,2519,5038,5039,5040,65536,65537,1048576,1048577,16777216] do
    for b in ([0,128,255] : Bytes) do
      let enc := Tile.shortest b n
      check "shortcut hit" (probe enc == some (b,n))
      check "credit check" ((fast s (n-1) enc).isNone)
      check "size" (enc.length ≤ (fill b n).length)
      if n ≤ 65537 then
        check "shortcut data" (fast s n enc == some (List.replicate n b))
  for n in [1,14,256,5039] do
    let wire := Tile.shortest 65 n
    for i in [:wire.length] do
      for k in [:8] do
        let bad := wire.modify i (fun x => x ^^^ (1 <<< UInt8.ofNat k))
        check "shortcut mutation" (fast s n bad == Brotli.decompress s n bad)
  check "first gap" (Tile.best 5039 == none && (Tile.best 2519).isSome)
  check "legal exceptions" (Tile.exceptions.length == 2796)
  IO.println "Brotli exact tilings, speculative fill and mutations passed"

open Shared Experiments.SharedVectors in
def sharedChecks : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "Brotli data"
  for i in [:9] do
    let start := 128^i
    for x in [start-1,start,2*start-1,start*128-1] do
      let raw := Varint.put x
      check "varint suffix" (Varint.field.run (raw ++ [17]) == some (x,raw.length,[17]))
      check "reverse varint" (Varint.reverseRead (3 :: raw.reverse) == some ([3],x))
  check "redundant groups" (Varint.field.all (List.replicate 8 128 ++ [0]) == some 0)
  check "ninth continuation" ((Varint.field.all (List.replicate 9 128 ++ [0])).isNone)
  check "truncated varint" ((Varint.field.all [128]).isNone)
  check "large varint" ((Varint.field.all (Varint.put (2^63))).isNone)
  let raw : Shared.File := {lz := [1,2,3,4]}
  check "redundant length" (Shared.File.read true [145,0,132,0,1,2,3,4,0,0] == some raw)
  check "zero dictionary" (Shared.File.read false minimal == some {lz := []})
  let maximum : Recipes := ⟨List.replicate 255 (List.replicate 255 33),
    List.replicate 255 ⟨255,255,0⟩,[]⟩
  for d in [raw,custom,builtins,badOp allOps,badOp maximum,
      badOp ⟨[],[],[]⟩,badOp {simple with strings := [[1,2],[3]]}] do
    check "shared file" (Shared.File.read true d.put == some d)
    check "file suffix" ((Shared.File.read true (d.put ++ [1])).isNone)
  for i in [:custom.put.length] do
    check "truncated dictionary" ((Shared.File.read true (custom.put.take i)).isNone)
  for bad in [⟨[],[⟨0,0,23⟩],[]⟩,⟨[],[⟨1,0,0⟩],[]⟩,⟨[],[⟨0,1,21⟩],[0]⟩,
      ⟨[[]],[⟨0,0,0⟩],[]⟩,⟨[],[⟨0,0,22⟩],[]⟩,
      ⟨[],[⟨0,0,0⟩,⟨0,0,21⟩],[1,0]⟩,⟨List.replicate 256 [0],[],[]⟩] do
    check "illegal transform" ((Shared.File.read true (badOp bad).put).isNone)
  let invalidTables : List Tables := [
    {words := [⟨16 :: List.replicate 27 0,[]⟩]},
    {words := List.replicate 65 (words "aaaa" "bbbb")},
    {recipes := [simple],map := ⟨[],none⟩},
    {recipes := [simple],map := ⟨[⟨1,0⟩],none⟩},
    {recipes := [simple],map := ⟨[⟨0,2⟩],none⟩},
    {recipes := [simple],map := ⟨[⟨0,0⟩],some (List.replicate 64 1)⟩}]
  for tables in invalidTables do
    check "invalid dictionary map" ((Shared.File.read true (Shared.File.mk [] tables).put).isNone)
  let customRef (d : Nat) (str : String) :=
    let text := str.toUTF8.toList
    Shared.decompress s true custom.put text.length (Shared.One.emit text.length d 4) == some text
  check "context-selected affixes" (customRef 1 "(ijkl)" && customRef 2 "(mnop)")
  check "shift first and all" (customRef 3 "jjkl" && customRef 5 "hijk")
  check "overflow to next dictionaries" (customRef 9 "abcd" && customRef 11 "time")
  for n in [2,3,4,5,7,8,16,51,258] do
    for d in [1:5] do
      check "periodic prefix" (Shared.decompress s false raw.put n (Shared.One.emit n d n) ==
        some (LZ.periodic raw.lz d n))
  let xy : Shared.File := {lz := [120,121]}
  let ctrl : Shared.File := {lz := [120,121,65,66]}
  check "crossing" (Shared.inflate s xy 7 (cross 5) == some "ABCxyAB".toUTF8.toList)
  check "non-crossing" (Shared.inflate s ctrl 7 (cross 7) == some "ABCxyAB".toUTF8.toList)
  for n in [10:63] do
    check "large-window data" (Shared.inflate s raw 4 (Shared.windowStore ⟨n,true⟩ [1,2,3,4]) ==
      some [1,2,3,4])
  IO.println "Shared Brotli varints, dictionary streams, transforms, references and windows passed"

open Shared Shared.Fused in
def splitChecks : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "Brotli data"
  let a : Bytes := [65,65]
  check "one-bit witness" (Shared.One.emit 2 1 2 == [34,0,0,0,4,64,0,18,16])
  check "one-bit control" (Shared.One.emit 2 2 2 == [34,0,0,0,4,64,0,18,80])
  check "portable AA" (Shared.inflate s {lz := a} 2 (Shared.encode a.toArray 1 2) == some a)
  for d in [1,2,3,4,5,8,14,16,32,511,512,2048,65520,65521] do
    let seed := (List.range d).map fun i => UInt8.ofNat (i*29+7)
    let dict := [23,24] ++ seed
    let f : Shared.File := {lz := dict}
    for r in [0,1,2,3,7,16,69,70,134] do
      if d+r ≥ 2 then
        let out := seed ++ (List.range r).map (fun i => seed[i%d]?.getD 0)
        let result := Shared.encode dict.toArray d (d+r)
        check "split size" (result.length ≤ 22)
        check "split output" (Shared.inflate s f (d+r) result == some out)
        check "split credit" ((Shared.inflate s f (d+r-1) result).isNone)
        if d ≥ 2 && r ≥ 2 then
          let parts := Shared.Split.packPair d r
          check "baseline split" (Shared.inflate s f (d+r) parts == some out)
          for m in [Mode.explicitTag,Mode.cacheTag,Mode.implicitTag] do
            if m.enabled r then
              check "legal second command" (Shared.inflate s f (d+r) (emit m d r) == some out)
        if d ≥ 2 && r > 0 then
          let pads := Shared.Padded.emit d r 89
          check "dictionary with literal tail" (Shared.inflate s f (d+r) pads ==
            some (seed ++ List.replicate r 89))
  check "implicit endpoint" (decide (Mode.implicitTag.enabled 69) &&
    !decide (Mode.implicitTag.enabled 70))
  check "cache costs extra" ((raw .explicitTag 2 2).length < (raw .cacheTag 2 2).length)
  check "cache saves" ((raw .cacheTag 2048 2048).length < (raw .explicitTag 2048 2048).length)
  IO.println "Split and fused references, mode selection and one-byte exceptions passed"

open Shared.Routing Experiments.SharedVectors in
def routeChecks : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "Brotli data"
  let source := custom.compile s
  let table := build source.staticLists
  check "routing footprint" (table.size == 28 && table.all (·.size == 3))
  for c in [:64] do
    let some order := source.order c | throw <| IO.userError "unresolved dictionary context"
    for n in [4:32] do
      let maxId := mass n order
      for id in [0,1,2,3,4,5,6,7,8,9,10,maxId-1,maxId,maxId+1] do
        check "shared route" (resolve source table n c id == Brotli.lookup n order id)
  let routed := Shared.Routing.inflate s custom
  for (d,k) in [(1,6),(2,6),(3,4),(5,4),(9,4),(11,4),(65536,4)] do
    let word := Shared.One.emit k d 4
    check "whole-stream indexed route" (routed k word == Shared.inflate s custom k word)
    check "whole-stream indexed budget" ((routed (k-1) word).isNone)
  let t := row 4 (List.replicate 6 uniformDictionary)
  check "narrow search regression" ((focus 4 t 5 8).reads == 5 && (remap 4 t 5 8).reads == 4)
  IO.println "Shared interval routing, context permutations and prepared decoder passed"

def main : IO Unit := do
  costs
  streaming
  bitChecks
  fixedChecks
  zstdSequenceChecks
  zstdFrameChecks
  fseChecks
  seqChecks
  literalChecks
  decoderChecks
  bufferChecks
  dynamicChecks
  blockChecks
  checksumChecks
  wrapperChecks
  brotliCodeChecks
  dictionaryChecks
  commandChecks
  replayChecks
  streamBrotliChecks
  tileChecks
  sharedChecks
  splitChecks
  routeChecks
  Checks.frameFields
  Checks.frameLayout
  Checks.fixedPoints
  Checks.highway
  Checks.sourceChecks
  Checks.repeats
  Checks.resume
  Checks.archive
  Checks.cutSearch
  Checks.cutCodec
  Checks.indexedMatches
  Checks.writer
  Checks.shortest
  Checks.adaptive
  Checks.groups
  Checks.aliasSchedules
  Checks.zstdPrice
  Checks.previews
  Checks.gaps
  Checks.bitPaths
  Checks.staging
  Checks.books
  Checks.training
  Checks.headerRuns
  Checks.joint
  Checks.zeroGrid
  Checks.refit
  Checks.reprice
  Checks.feeOrder
  Checks.rangeMinima
  Checks.demand
  Checks.partitions
  Checks.sharedSuffix
  Checks.rings
  Checks.refills
  Checks.liveParser
  Checks.wireReplay
  Checks.scans
  Checks.zlibStates
  Checks.integrity
  Checks.members
  Checks.banks
  Checks.trees
  Checks.exchanges
  Checks.schedules
  Checks.ceilings
  Checks.forwardLanes
  Checks.fieldLayouts
  Checks.sparseFSE
  Checks.phasePruning
  Checks.sourceChecksZstd
  Checks.byteDriver
  Checks.zstdStream
  Checks.brotliRuns
  Checks.brotliBooks
  Checks.trainingBrotli
  Checks.brotliPhrases
  Checks.rollingHistory
  Checks.rollingSplits
  Checks.jobs
  Checks.parallelDecoding
  Checks.parallelLZMA
  Checks.blockPlans
  oracleChecks
