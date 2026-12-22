import RCompress.Algorithms.BlockWalk
import RCompress.Algorithms.PlaneDecoder
import RCompress.Formats.Deflate.SpliceMany

/-!
One DEFLATE stream read by several workers.

The tokens of a block do not depend on the output in front of it. Workers may
therefore read blocks from any bit position. The positions come from a search
for flush marks and may be wrong. The runs on the chain from bit 0 are decoded
without history in two byte planes and resolved. The result is that of the
serial reader for every set of positions, rejected inputs included. Workers off
the chain may be cancelled.
-/
namespace RCompress.Deflate.Parallel
open Wire LZ BlockWalk

variable {r : Dynamic.Rule} {w k pos : Nat} {raw h : Bytes} {ts : List Token}

/-- The block at bit `pos`. Reading it takes no output bytes. -/
def source (r : Dynamic.Rule) (raw : Bytes) : Source Token := fun pos => do
  let (last,a,ts,_) ← Splice.one r pos (8*raw.length) ((unpack raw).drop pos)
  return ⟨last,ts,pos+a.span pos⟩

theorem source_iff {b : Extent Token} : source r raw pos = some b ↔ ∃ front tail,
    (unpack raw).drop pos = front++tail ∧ Live.UnitBlock r pos b.last b.data front ∧
      b.next = pos+front.length := by
  constructor
  · intro got
    obtain ⟨⟨last,a,ts,tail⟩,hit,done⟩ := Option.bind_eq_some_iff.mp got
    cases done
    obtain ⟨valid,_,eq⟩ := Splice.one_sound hit
    exact ⟨_,tail,eq,Splice.write valid pos last,by rw [Splice.Piece.size]⟩
  · rintro ⟨front,tail,eq,unit,next⟩
    obtain ⟨a,valid,origin,rfl⟩ := Splice.reopen unit
    have bound : (a.bits pos b.last).length ≤ 8*raw.length := by
      have := congrArg List.length eq
      simp only [List.length_drop,unpack_length,List.length_append] at this
      omega
    rw [source,eq,Splice.one_read valid origin bound]
    rw [Splice.Piece.size] at next
    simp [← next]

/-- A block advances and stays in the input. -/
theorem source_step {b : Extent Token} (found : source r raw pos = some b) :
    pos < b.next ∧ b.next ≤ 8*raw.length := by
  obtain ⟨front,tail,eq,unit,next⟩ := source_iff.mp found
  obtain ⟨a,_,_,rfl⟩ := Splice.reopen unit
  have len := congrArg List.length eq
  have low := Splice.advance pos a
  simp only [List.length_drop,unpack_length,List.length_append] at len
  rw [Splice.Piece.size] at next len
  omega

theorem path_read {pos : Nat} {front tail : Bits} {ts : List Token}
    (eq : (unpack raw).drop pos = front++tail) (path : Live.Path r pos .entry front ts) :
    BlockWalk.read (8*raw.length) (source r raw) pos = some (ts,pos+front.length) := by
  obtain ⟨last,x,y,a,b,unit,later,split,rfl⟩ := Live.read_block path
  have found : source r raw pos = some ⟨last,a,pos+x.length⟩ :=
    source_iff.mpr ⟨x,y++tail,by rw [eq,split,List.append_assoc],unit,rfl⟩
  have ok := source_step found
  have short : y.length < front.length := by
    rw [split,List.length_append]
    simp only at ok
    omega
  rw [read_step found ok]
  cases last with
  | true =>
    obtain ⟨rfl,rfl⟩ := Live.ended.mp later
    simp [split]
  | false =>
    have start : (unpack raw).drop (pos+x.length) = y++tail := by
      rw [← List.drop_drop,eq,split,List.append_assoc,List.drop_left]
    simp [path_read start later,split,Nat.add_assoc]
termination_by front.length

/-- The serial walk spells the block path of the format. -/
theorem read_path {stop : Nat} :
    BlockWalk.read (8*raw.length) (source r raw) pos = some (ts,stop) ↔ ∃ front tail,
      (unpack raw).drop pos = front++tail ∧ Live.Path r pos .entry front ts ∧
        stop = pos+front.length := by
  constructor
  · intro got
    induction pos using walk.induct (size := 8*raw.length) (src := source r raw)
      generalizing ts with
    | case1 pos none => rw [BlockWalk.read,walk,none] at got;contradiction
    | case2 pos b found ok final =>
      rw [read_step found ok,ite_eq_left final] at got
      cases got
      obtain ⟨front,tail,eq,unit,next⟩ := source_iff.mp found
      rw [final] at unit
      have path := unit.then_path (Live.ended.mpr ⟨rfl,rfl⟩)
      rw [List.append_nil,List.append_nil] at path
      exact ⟨front,tail,eq,path,next⟩
    | case3 pos b found ok onward ih =>
      rw [read_step found ok,ite_eq_right onward] at got
      obtain ⟨⟨us,_⟩,later,done⟩ := Option.map_eq_some_iff.mp got
      cases done
      obtain ⟨front,tail,eq,unit,next⟩ := source_iff.mp found
      obtain ⟨back,rest,more,path,rfl⟩ := ih later
      have start : (unpack raw).drop b.next = tail := by
        rw [next,← List.drop_drop,eq,List.drop_left]
      rw [Bool.not_eq_true] at onward
      rw [onward] at unit
      rw [next] at path
      refine ⟨front++back,rest,?_,unit.then_path path,?_⟩
      · rw [eq,← start,more,List.append_assoc]
      · rw [next,List.length_append,Nat.add_assoc]
    | case4 pos b found bad => exact absurd (source_step found) bad
  · rintro ⟨front,tail,eq,path,rfl⟩
    exact path_read eq path

/-! ## The whole stream -/

/-- Follow the runs that the workers reported from bit 0 to the final block. Expand
    them, check the limit and return the bytes behind the stream as well. -/
def join (seg : Source Token) (expand : List (List Token) → Option Bytes) (k : Nat)
    (raw : Bytes) : Option (Bytes × Bytes) := do
  let runs ← walk (8*raw.length) seg 0
  let out ← expand (runs.map Extent.data)
  if out.length ≤ k then return (out,raw.drop ((behind runs+7)/8)) else none

/-- Workers start at bit 0 and at the positions in `cut`. Each one reads up to the
    final block or to a block boundary in `cut`. -/
def workers (r : Dynamic.Rule) (raw : Bytes) (cut : Nat → Bool) : Source Token :=
  jobs (8*raw.length) (source r raw) cut 0

/-- The parallel decoder: symbolic runs in two byte planes, resolved with their windows. -/
def decode (cut : Nat → Bool) (r : Dynamic.Rule) (w : Nat) (h : Bytes) (k : Nat)
    (raw : Bytes) : Option (Bytes × Bytes) :=
  join (workers r raw cut) (Provenance.Planes.decoder (Fused.policy w) 32768 h) k raw

/-- The bytes behind a stream that ends at bit `front.length`. -/
theorem split_tail {front tail : Bits} (eq : unpack raw = front++tail) {rest : Bytes} :
    rest = raw.drop ((front.length+7)/8) ↔
      ∃ xs pad, pad.length < 8 ∧ unpack xs = front++pad ∧ raw = xs++rest := by
  constructor
  · rintro rfl
    obtain ⟨pad,short,back⟩ := byteTail_spec tail
    let m := (front.length+7)/8
    have whole := congrArg List.length (eq.trans (congrArg (front++·) back))
    simp only [unpack_length,List.length_append] at whole
    have inside : (raw.take m).length = m := by rw [List.length_take];omega
    refine ⟨raw.take m,pad,short,?_,(List.take_append_drop ..).symm⟩
    have joined : unpack (raw.take m) ++ unpack (raw.drop m) =
        (front++pad) ++ unpack (byteTail tail) := by
      rw [← unpack_append,List.take_append_drop,eq,List.append_assoc,← back]
    exact List.append_inj_left joined (by
      rw [unpack_length,inside,List.length_append]
      omega)
  · rintro ⟨xs,pad,short,joined,rfl⟩
    have len := congrArg List.length joined
    rw [unpack_length,List.length_append] at len
    rw [show (front.length+7)/8 = xs.length by omega,List.drop_left]

/-- The serial decoder reads the tokens first and expands them afterwards. -/
theorem serial_read (r : Dynamic.Rule) (w : Nat) (h : Bytes) (k : Nat) (raw : Bytes) :
    readStream r w h k raw =
      (BlockWalk.read (8*raw.length) (source r raw) 0).bind fun (ts,last) =>
        (LZ.decode (Fused.policy w) h ts).bind fun out =>
          if out.length ≤ k then some (out,raw.drop ((last+7)/8)) else none := by
  apply Option.ext
  rintro ⟨out,rest⟩
  rw [stream_iff]
  constructor
  · rintro ⟨le,xs,⟨front,pad,wire,short,joined⟩,rfl⟩
    obtain ⟨ts,path,data⟩ := Live.stream_path wire
    have eq : unpack (xs++rest) = front++(pad++unpack rest) := by
      rw [unpack_append,joined,List.append_assoc]
    have walked := path_read (raw := xs++rest) (pos := 0) (by rw [List.drop_zero];exact eq) path
    have back := (split_tail eq).mpr ⟨xs,pad,short,joined,rfl⟩
    rw [walked]
    simp only [Option.bind_some,decode_iff.mpr data,le,↓reduceIte,Nat.zero_add,← back]
  · intro got
    obtain ⟨⟨ts,last⟩,walked,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,run,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨front,tail,eq,path,rfl⟩ := read_path.mp walked
    split at done
    next le =>
      cases done
      rw [List.drop_zero] at eq
      rw [Nat.zero_add]
      obtain ⟨xs,pad,short,joined,whole⟩ := (split_tail eq).mp rfl
      exact ⟨le,xs,⟨front,pad,Live.path_stream _ _ _ _ _ path (decode_iff.mp run),
        short,joined⟩,whole⟩
    next => contradiction

/-- An expansion of runs is exact when it is the serial expansion of their tokens. -/
def Exact (w : Nat) (h : Bytes) (expand : List (List Token) → Option Bytes) : Prop :=
  ∀ tss, expand tss = LZ.decode (Fused.policy w) h tss.flatten

/-- Two planes and one chain of windows. -/
theorem planes_exact (w : Nat) (h : Bytes) :
    Exact w h (Provenance.Planes.decoder (Fused.policy w) 32768 h) :=
  Provenance.Planes.decoder_decode (Nat.min_le_left ..) (Nat.le_refl _) h

/-- Windows from a balanced tree. -/
theorem tree_exact (w : Nat) (h : Bytes) :
    Exact w h (Provenance.assemble (n := 32768) Provenance.treeScan (Fused.policy w) h) :=
  fun _ => Provenance.assemble_decode Provenance.treeScan_windows (Nat.min_le_left ..)

variable {expand : List (List Token) → Option Bytes}

theorem join_read (exactly : Exact w h expand) (seg : Source Token) :
    join seg expand k raw = (BlockWalk.read (8*raw.length) seg 0).bind fun (ts,last) =>
      (LZ.decode (Fused.policy w) h ts).bind fun out =>
        if out.length ≤ k then some (out,raw.drop ((last+7)/8)) else none := by
  rw [BlockWalk.read,join]
  cases walk (8*raw.length) seg 0 with
  | none => rfl
  | some runs =>
    simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,content]
    rw [exactly]
    rfl

/-- **Any set of positions gives the serial decoder.** The set may hold wrong positions
    and may miss right ones. The equality covers the output, the bytes behind the
    stream, the history, the limit and every rejected input. -/
theorem workers_read (exactly : Exact w h expand) (cut : Nat → Bool) (k : Nat) (raw : Bytes) :
    join (workers r raw cut) expand k raw = readStream r w h k raw := by
  rw [join_read exactly,workers,read_jobs,serial_read]

theorem decode_read (cut : Nat → Bool) (r : Dynamic.Rule) (w : Nat) (h : Bytes) (k : Nat)
    (raw : Bytes) : decode cut r w h k raw = readStream r w h k raw :=
  workers_read (planes_exact w h) cut k raw

/-- **An accepted parallel result is the serial result, whatever the workers did.** They
    may start anywhere, stop at any block boundary, fail or give up. Every report has
    to be a run of blocks that was read from its start. -/
theorem join_sound (exactly : Exact w h expand) {seg : Source Token}
    (honest : ∀ i c, seg i = some c → Run (8*raw.length) (source r raw) i c)
    {out rest : Bytes} (got : join seg expand k raw = some (out,rest)) :
    readStream r w h k raw = some (out,rest) := by
  rw [join_read exactly] at got
  obtain ⟨x,run,more⟩ := Option.bind_eq_some_iff.mp got
  rw [serial_read,read_honest honest run]
  exact more

theorem workers_run {cut : Nat → Bool} {i : Nat} {c : Extent Token}
    (found : workers r raw cut i = some c) : Run (8*raw.length) (source r raw) i c := by
  unfold workers jobs at found
  split at found
  · exact work_run found
  · contradiction

/-- **Only the runs on the chain have to arrive.** All other workers may be cancelled at
    any time or report another run that they read. The workers on the chain have to
    report whenever the serial decoder accepts the input. -/
theorem chain_read (exactly : Exact w h expand) (cut : Nat → Bool) {seg : Source Token}
    (honest : ∀ i c, seg i = some c → Run (8*raw.length) (source r raw) i c)
    (arrive : (readStream r w h k raw).isSome → ∀ runs,
      walk (8*raw.length) (workers r raw cut) 0 = some runs →
        ∀ i, ∀ c ∈ runs, workers r raw cut i = some c → seg i = some c) :
    join seg expand k raw = readStream r w h k raw := by
  apply Option.ext
  rintro ⟨out,rest⟩
  refine ⟨join_sound exactly honest,fun got => ?_⟩
  have kept := arrive (Option.isSome_iff_exists.mpr ⟨_,got⟩)
  rw [← workers_read exactly cut] at got
  obtain ⟨runs,chain,more⟩ := Option.bind_eq_some_iff.mp got
  rw [join,walk_same chain (kept runs chain)]
  exact more

/-- **A worker may give up when its run exceeds the output limit.** The memory of a
    worker at a wrong position is bounded by the limit without any other change. -/
theorem limited_read (exactly : Exact w h expand) (cut : Nat → Bool) (k : Nat) (raw : Bytes) :
    join (fun i => (workers r raw cut i).filter fun c => (c.data.map Token.size).sum ≤ k)
      expand k raw = readStream r w h k raw := by
  refine chain_read exactly cut
    (fun i c kept => workers_run (Option.filter_eq_some_iff.mp kept).1)
    fun accepted runs chain i c mem found => ?_
  obtain ⟨⟨out,rest⟩,got⟩ := Option.isSome_iff_exists.mp accepted
  rw [← workers_read exactly cut] at got
  obtain ⟨_,same,more⟩ := Option.bind_eq_some_iff.mp got
  cases chain.symm.trans same
  obtain ⟨a,all,done⟩ := Option.bind_eq_some_iff.mp more
  split at done
  next le =>
    rw [exactly,← Provenance.replay_decode] at all
    have total := Provenance.replay_length all
    have small : (c.data.map Token.size).sum ≤ k := by
      obtain ⟨xs,ys,rfl⟩ := List.append_of_mem mem
      simp at total
      omega
    exact Option.filter_eq_some_iff.mpr ⟨found,by simpa using small⟩
  next => contradiction

end RCompress.Deflate.Parallel
