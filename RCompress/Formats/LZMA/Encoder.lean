import RCompress.Algorithms.BoundedEffect
import RCompress.Algorithms.LaneFinder
import RCompress.Formats.LZMA.RangeCoder
import RCompress.Formats.LZMA.States

/-!
An LZMA encoder in parallel phases that writes the bytes of the serial one.

The serial encoder inserts every position into the trees, parses one segment after
another and encodes it with the state and the probabilities that the segments in front
of it left behind. The parallel encoder searches in lanes, parses every segment from the
reports of its lane, finds the state and the probabilities in front of every segment by
two scans and encodes every segment on its own. Both write the same bytes for every
choice of lanes, workers and scan trees. A serial decoder that carries the probabilities
from chunk to chunk reads the bits of all segments back.

An encoder may have several finders, for example trees for four bytes and tables of newest
positions for two and three. The parser is an arbitrary function of a segment and the
matches of all finders, and the map from tokens to contexts is arbitrary as well. A segment
may give many chunks. Neither the ratio nor the speed is part of the statements.
-/
namespace RCompress.LZMA
open TreeFinder Carried ClassSplit TreeScan

variable {I C T Q E B S : Type} [DecidableEq C] [DecidableEq E]

/-- The parts of the encoder. `I` names the finders. `Q` is what the tokens carry from segment
    to segment, which is the state of the automaton and the last distances. -/
structure Encoder (I C T Q E B : Type) where
  finder : I → Finder
  /-- Every finder has classes of its own. -/
  kind : I → Nat → C
  window : Nat
  /-- Tokens of a segment from its first position and the matches that every finder reports at
      its positions. -/
  parse : Nat → (I → List (List (Nat × Nat))) → List T
  move : Q → T → Q
  /-- Contexts and bits of a token. -/
  events : Q → T → List (E × Bool)
  /-- The bytes of a segment. The coder starts afresh with every segment. -/
  coder : List ((E × Bool) × Prob) → List B

/-- What the finders report, position by position. -/
abbrev Reports (I : Type) := I → List (Nat × List (Nat × Nat))

/-- The matches of n positions from s on in the reports of every finder. -/
def read (log : Reports I) (s n : Nat) (i : I) : List (List (Nat × Nat)) :=
  let own := log i
  (List.range' s n).map fun p => (own.lookup p).getD []

/-- Finders that start with empty trees at `start` and insert `count` positions. `order` is
    the order in which the workers of each finder do that. -/
structure Lane (I : Type) where
  start : Nat
  count : Nat
  order : I → List Nat

namespace Encoder

variable (e : Encoder I C T Q E B)

/-- The reports of all finders. -/
def search (order : I → List Nat) : Reports I := fun i =>
  (forest (e.finder i) (e.kind i) e.window).log (fun _ => .nil) (order i)

/-- What a segment does to the state of the tokens. -/
def effect (ts : List T) (q : Q) : Q := ts.foldl e.move q

/-- The events of a list of tokens. -/
def expand (q : Q) : List T → List (E × Bool)
  | [] => []
  | t::ts => e.events q t++expand (e.move q t) ts

/-- The serial encoder behind one search of the whole input. A segment is given by its first
    position and its length. -/
def serial (log : Reports I) :
    Q → (E → Prob) → List (Nat × Nat) → List B
  | _, _, [] => []
  | q, st, (s,n)::segs =>
    let ts := e.parse s (read log s n)
    let es := e.expand q ts
    e.coder (trail st es)++serial log (e.effect ts q) (after st es) segs

/-- The tokens of every segment from the reports of its lane. -/
def tokens (lane : Nat → Lane I) (segs : List (Nat × Nat)) : List (List T) :=
  segs.map fun x => e.parse x.1 (read (e.search (lane x.1).order) x.1 x.2)

/-- The events of every segment from the state in front of it. -/
def allEvents (starts : List Q) (tokens : List (List T)) : List (List (E × Bool)) :=
  List.zipWith e.expand starts tokens

/-- The same with the states from a scan. The tree combines the effects of the segments. -/
def scanned (lane : Nat → Lane I) (q : Q) (states : Bracket (Q → Q)) (segs : List (Nat × Nat)) :
    List (List (E × Bool)) :=
  e.allEvents (states.scan (fun f g => g ∘ f) (fun f q => f q) q) (e.tokens lane segs)

/-- The parallel encoder. `starts` has the probabilities in front of every segment. -/
def parallel (lane : Nat → Lane I) (q : Q) (states : Bracket (Q → Q)) (starts : List (E → Prob))
    (segs : List (Nat × Nat)) : List B :=
  separate e.coder starts (e.scanned lane q states segs)

end Encoder

/-- A lane serves a segment if it starts one window before it, covers it and keeps the order
    inside every class of every finder. -/
structure Lane.Serves (l : Lane I) (e : Encoder I C T Q E B) (s n : Nat) : Prop where
  early : l.start ≤ s-e.window
  covers : s+n ≤ l.start+l.count
  keeps : ∀ i c, (forest (e.finder i) (e.kind i) e.window).part c (l.order i) =
    (forest (e.finder i) (e.kind i) e.window).part c (List.range' l.start l.count)

theorem lookup_map {A : Type} {f : Nat → A} {ps : List Nat} {p : Nat} (mem : p ∈ ps) :
    (ps.map fun q => (q,f q)).lookup p = some (f p) := by
  induction ps with
  | nil => contradiction
  | cons q ps ih =>
    rw [List.map_cons,List.lookup_cons]
    by_cases same : p = q
    · subst same
      simp
    · rcases List.mem_cons.mp mem with rfl | later
      · exact absurd rfl same
      · rw [beq_eq_false_iff_ne.mpr same]
        exact ih later

variable {e : Encoder I C T Q E B} {l : Lane I} {s n p : Nat}

/-- A schedule that keeps the order inside every class has the positions of the list. -/
theorem order_mem {P : Type} {M : Machine P C S B} {sched ps : List P}
    (same : ∀ c, M.part c sched = M.part c ps) (x : P) : x ∈ sched ↔ x ∈ ps := by
  have := congrArg (x ∈ ·) (same (M.kind x))
  simpa [Machine.part] using this

omit [DecidableEq E] in
/-- **A lane gives a segment the matches of the serial finders.** -/
theorem read_lane (serves : l.Serves e s n) : read (e.search l.order) s n =
    fun i => (List.range' s n).map (answer (e.finder i) (e.kind i) e.window) := by
  funext i
  refine List.map_congr_left fun p mem => ?_
  have range := List.mem_range'_1.mp mem
  have early := serves.early
  have covers := serves.covers
  have inside : p ∈ l.order i := (order_mem (serves.keeps i) p).mpr
    (List.mem_range'_1.mpr (by omega))
  rw [Encoder.search,forest_log (serves.keeps i),lookup_map inside,Option.getD_some,answer]
  exact lane_start (before_up (e.kind i) p).1 (before_up (e.kind i) p).2 (by omega)

omit [DecidableEq E] in
/-- The one search of the whole input is a lane for every segment. -/
theorem serial_serves {N : Nat} (inside : s+n ≤ N) :
    (Lane.mk 0 N fun _ => List.range N).Serves e s n :=
  ⟨Nat.zero_le _,by simpa using inside,fun i c => by rw [List.range_eq_range']⟩

/-- **The parallel encoder writes the serial bytes.** Lanes start one window before the
    segments that they serve, their workers divide the classes in any way that keeps the order
    inside every class, and the scan over the states has a tree of any shape. The scan over
    the probabilities may be any method that finds the serial ones. No state is reset between
    the segments. -/
theorem parallel_serial {N : Nat} {lane : Nat → Lane I} {segs : List (Nat × Nat)}
    (inside : ∀ x ∈ segs, x.1+x.2 ≤ N) (serves : ∀ x ∈ segs, (lane x.1).Serves e x.1 x.2)
    (q : Q) (st : E → Prob) (states : Bracket (Q → Q))
    (leaves : states.leaves = (e.tokens lane segs).map e.effect) {starts : List (E → Prob)}
    (found : starts = serialStarts st (e.scanned lane q states segs)) :
    e.parallel lane q states starts segs =
      e.serial (e.search fun _ => List.range N) q st segs := by
  rw [Encoder.parallel,found,separate_serial,Encoder.scanned]
  rw [scan_states (mul := fun f g : Q → Q => g ∘ f) (run := fun f q => f q)
    (fun _ _ _ => rfl) states q,leaves]
  clear leaves found
  induction segs generalizing q st with
  | nil => rfl
  | cons x segs ih =>
    have next := fun q st => ih (fun y mem => inside y (List.mem_cons_of_mem _ mem))
      (fun y mem => serves y (List.mem_cons_of_mem _ mem)) q st
    have same : read (e.search (lane x.1).order) x.1 x.2 =
        read (e.search fun _ => List.range N) x.1 x.2 := by
      rw [read_lane (serves x List.mem_cons_self),
        read_lane (l := ⟨0,N,fun _ => List.range N⟩) (serial_serves (inside x List.mem_cons_self))]
    rw [Encoder.tokens,List.map_cons,List.map_cons,TreeScan.states,Encoder.allEvents,
      List.zipWith_cons_cons,Carried.serial,Encoder.serial,same]
    exact congrArg _ (next _ _)

/-- The same with a scan over bounded effects, again with a tree of any shape. -/
theorem parallel_bounded {N : Nat} {lane : Nat → Lane I} {segs : List (Nat × Nat)}
    (inside : ∀ x ∈ segs, x.1+x.2 ≤ N) (serves : ∀ x ∈ segs, (lane x.1).Serves e x.1 x.2)
    (q : Q) (st : E → Prob) (states : Bracket (Q → Q))
    (leaves : states.leaves = (e.tokens lane segs).map e.effect) (probs : Bracket (E → Sealed))
    (effects : probs.leaves = (e.scanned lane q states segs).map condense) :
    e.parallel lane q states
      (probs.scan (fun a b c => (a c).mul (b c)) (fun a st c => (a c).act (st c)) st) segs =
        e.serial (e.search fun _ => List.range N) q st segs :=
  parallel_serial inside serves q st states leaves (bounded_scan probs _ effects st)

/-! ## Units that are chosen after the search -/

/-- Drop the matches that reach back before u. The list belongs to the positions from s on. -/
def ownMatches (u s : Nat) (found : List (List (Nat × Nat))) : List (List (Nat × Nat)) :=
  found.zipIdx.map fun x => x.1.takeWhile fun y => decide (y.2 ≤ s+x.2-u)

/-- The encoder of a unit that starts at u. Its finders are those of the whole input. -/
def Encoder.unit (e : Encoder I C T Q E B) (u : Nat) : Encoder I C T Q E B :=
  {e with parse := fun s found => e.parse s fun i => ownMatches u s (found i)}

omit [DecidableEq C] [DecidableEq E] in
theorem unit_expand (e : Encoder I C T Q E B) (u : Nat) (q : Q) (ts : List T) :
    (e.unit u).expand q ts = e.expand q ts := by
  induction ts generalizing q with
  | nil => rfl
  | cons t ts ih => exact congrArg _ (ih _)

omit [DecidableEq E] in
/-- What is left of the reports of the whole input is what finders report that start at u. -/
theorem read_unit {N u : Nat} (first : u ≤ s) (last : s+n ≤ N) (i : I) :
    ownMatches u s (read (e.search fun _ => List.range N) s n i) =
      read (e.search fun _ => List.range' u (N-u)) s n i := by
  rw [read_lane (l := ⟨0,N,fun _ => List.range N⟩) (serial_serves last)]
  have late : read (e.search fun _ => List.range' u (N-u)) s n i = (List.range' s n).map
      fun p => (e.finder i).found e.window u p (before (e.kind i) p) := by
    refine List.map_congr_left fun p mem => ?_
    have range := List.mem_range'_1.mp mem
    rw [Encoder.search,forest_log fun _ => rfl,
      lookup_map (List.mem_range'_1.mpr (by omega)),Option.getD_some]
  rw [late]
  refine List.ext_getElem (by simp [ownMatches]) fun k _ _ => ?_
  simp only [ownMatches,List.getElem_map,List.getElem_zipIdx,List.getElem_range',Nat.zero_add,
    Nat.one_mul]
  exact (unit_answer (by omega)).symm

/-- **A unit can be chosen after the search.** The lanes do not know where units start. A unit
    that starts at u only drops the matches that reach back before u. Its bytes are those of
    a serial encoder whose finders start at u with empty trees. -/
theorem unit_serial {N u : Nat} {lane : Nat → Lane I} {segs : List (Nat × Nat)}
    (within : ∀ x ∈ segs, u ≤ x.1 ∧ x.1+x.2 ≤ N)
    (serves : ∀ x ∈ segs, (lane x.1).Serves e x.1 x.2) (q : Q) (st : E → Prob)
    (states : Bracket (Q → Q))
    (leaves : states.leaves = ((e.unit u).tokens lane segs).map e.effect)
    {starts : List (E → Prob)}
    (found : starts = serialStarts st ((e.unit u).scanned lane q states segs)) :
    (e.unit u).parallel lane q states starts segs =
      e.serial (e.search fun _ => List.range' u (N-u)) q st segs := by
  rw [parallel_serial (e := e.unit u) (N := N) (fun x mem => (within x mem).2)
    (fun x mem => ⟨(serves x mem).early,(serves x mem).covers,(serves x mem).keeps⟩)
    q st states leaves found]
  clear leaves found serves
  induction segs generalizing q st with
  | nil => rfl
  | cons x segs ih =>
    have own := within x List.mem_cons_self
    have same : (e.unit u).parse x.1
        (read ((e.unit u).search fun _ => List.range N) x.1 x.2) =
          e.parse x.1 (read (e.search fun _ => List.range' u (N-u)) x.1 x.2) :=
      congrArg _ (funext fun i => read_unit own.1 own.2 i)
    rw [Encoder.serial,Encoder.serial,same]
    simp only [unit_expand]
    exact congrArg _ (ih (fun y mem => within y (List.mem_cons_of_mem _ mem)) _ _)

/-! ## Summaries before the state is known -/

omit [DecidableEq C] [DecidableEq E] in
/-- The events of an encoder that carries the state of LZMA and the last distances. A token
    may contain its position. -/
theorem expand_spelled (e : Encoder I C T (Fin 12 × Recent Nat) E B) (move : T → Move)
    (f : Fin 12 → Option Nat × Option Nat → T → List (E × Bool))
    (moves : ∀ q t, e.move q t = (next q.1 (move t).kind,q.2.push id (move t)))
    (events : ∀ q t, e.events q t = f q.1 (q.2.reuse (move t),q.2.peek q.1 (move t)) t)
    (q : Fin 12 × Recent Nat) (ts : List T) :
    e.expand q ts = (spelled move f q.1 q.2 ts).flatten := by
  induction ts generalizing q with
  | nil => rfl
  | cons t ts ih => rw [Encoder.expand,ih,events,moves,spelled,List.flatten_cons]

omit [DecidableEq C] [DecidableEq E] in
/-- **Only four tokens wait for the state.** Let no token of a segment repeat a distance from
    before the segment. The events behind the fourth token are the same for all states and
    distances in front of the segment. A worker can summarize them at once, and a step of the
    scan adds the events of at most four tokens. -/
theorem expand_same (e : Encoder I C T (Fin 12 × Recent Nat) E B) (move : T → Move)
    (f : Fin 12 → Option Nat × Option Nat → T → List (E × Bool))
    (moves : ∀ q t, e.move q t = (next q.1 (move t).kind,q.2.push id (move t)))
    (events : ∀ q t, e.events q t = f q.1 (q.2.reuse (move t),q.2.peek q.1 (move t)) t)
    (ts : List T)
    (own : ∀ x ∈ reads .new 0 unknown (ts.map move), ∀ o, x.1 = some o → o.isOld = false) :
    ∃ rest, ∀ q, e.expand q ts = e.expand q (ts.take 4)++rest := by
  refine ⟨((spelled move f 0 ⟨1,1,1,1⟩ ts).drop 4).flatten,fun q => ?_⟩
  rw [expand_spelled e move f moves events,expand_spelled e move f moves events,
    spelled_same move f 0 q.1 ⟨1,1,1,1⟩ q.2 ts own,← spelled_take,← List.flatten_append,
    List.take_append_drop]

/-! ## The coder of LZMA and the serial decoder -/

/-- The weight of an event. The context `none` stands for bits with equal parts. -/
def weigh : Option E → Prob → Weight
  | none, _ => .direct
  | some _, p => .adaptive p.1

/-- The range coder of LZMA on the events of one chunk. -/
def chunk (es : List ((Option E × Bool) × Prob)) : Bytes :=
  write (es.map fun x => (weigh x.1.1 x.2,x.1.2))

/-- A syntax says which context the next bit has. It follows from the bits before. -/
structure Syntax (S E : Type) where
  context : S → Option E
  step : S → Bool → S

namespace Syntax

/-- The events that belong to a list of bits. -/
def events (g : Syntax S E) : S → List Bool → List (Option E × Bool)
  | _, [] => []
  | s, b::bits => (g.context s,b)::events g (g.step s b) bits

/-- The events of consecutive segments. The syntax goes on from segment to segment. -/
def segments (g : Syntax S E) : S → List (List Bool) → List (List (Option E × Bool))
  | _, [] => []
  | s, bits::parts => g.events s bits::segments g (bits.foldl g.step s) parts

/-- What a decoder knows between two bits: the place in the syntax and all probabilities. -/
def source (g : Syntax S E) : Source (S × (Option E → Prob)) where
  weight x := weigh (g.context x.1) (x.2 (g.context x.1))
  step x b := (g.step x.1 b,after x.2 [(g.context x.1,b)])

variable {g : Syntax S E} {x : S} {st : Option E → Prob} {bits : List Bool}

omit [DecidableEq E] in
theorem weigh_fair (c : Option E) (p : Prob) : (weigh c p).Fair := by
  cases c with
  | none => trivial
  | some => exact p.2

/-- The decoder weighs the bits as the encoder does. -/
theorem source_mark : g.source.mark (x,st) bits =
    (trail st (g.events x bits)).map fun y => (weigh y.1.1 y.2,y.1.2) := by
  induction bits generalizing x st with
  | nil => rfl
  | cons b bits ih =>
    rw [Source.mark,events,trail,Machine.log,List.map_cons]
    exact congrArg _ (ih (x := g.step x b))

theorem source_run : bits.foldl g.source.step (x,st) =
    (bits.foldl g.step x,after st (g.events x bits)) := by
  induction bits generalizing x st with
  | nil => rfl
  | cons b bits ih => exact ih (x := g.step x b)

end Syntax

/-- The serial decoder of consecutive chunks. The probabilities go on from chunk to chunk, and
    the range decoder starts afresh. Every chunk has to end with the code 0. The numbers of bits
    are given. A decoder of LZMA takes the end of a chunk from the size in its header. -/
def Source.chunks (m : Source S) : S → List Nat → Bytes → Option (List (List Bool) × Bytes)
  | _, [], bytes => some ([],bytes)
  | s, n::ns, bytes => do
    let r ← Reader.start bytes
    let (bits,s,r) ← m.readMany n s r
    if r.code = 0 then
      let (more,rest) ← chunks m s ns r.rest
      return (bits::more,rest)
    else none

/-- **The chunks decode one after another.** The probabilities in front of a chunk are those
    behind the chunk before it. -/
theorem chunks_read {g : Syntax S E} (x : S) (st : Option E → Prob) (parts : List (List Bool))
    (tail : Bytes) : g.source.chunks (x,st) (parts.map List.length)
      (Carried.serial chunk st (g.segments x parts)++tail) = some (parts,tail) := by
  induction parts generalizing x st with
  | nil => rfl
  | cons bits parts ih =>
    have fair : ∀ y, (g.source.weight y).Fair := fun y => Syntax.weigh_fair ..
    have marks : ∀ y ∈ g.source.mark (x,st) bits, y.1.Fair := by
      rw [Syntax.source_mark]
      intro y mem
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
      exact Syntax.weigh_fair ..
    have next := ih (bits.foldl g.step x) (after st (g.events x bits))
    obtain ⟨r,R,start,read⟩ := round_trip fair (x,st) bits
      (Carried.serial chunk (after st (g.events x bits))
        (g.segments (bits.foldl g.step x) parts)++tail)
    rw [List.map_cons,Source.chunks,Syntax.segments,Carried.serial,List.append_assoc,chunk,
      ← Syntax.source_mark,write_eq marks,start]
    simp only [Option.bind_eq_bind,Option.bind_some,read,Syntax.source_run,↓reduceIte,next,
      Option.pure_def]

/-- **The parallel LZMA encoder has a serial decoder.** With the range coder of LZMA and
    events that follow a syntax, a decoder without any knowledge of the lanes reads the bits
    of all segments back. -/
theorem parallel_decodes {e : Encoder I C T Q (Option E) UInt8} {lane : Nat → Lane I}
    {segs : List (Nat × Nat)} (coder : e.coder = chunk) (q : Q) (st : Option E → Prob)
    (states : Bracket (Q → Q)) {starts : List (Option E → Prob)}
    (found : starts = serialStarts st (e.scanned lane q states segs)) (g : Syntax S E) (x : S)
    (parts : List (List Bool)) (bits : e.scanned lane q states segs = g.segments x parts)
    (tail : Bytes) : g.source.chunks (x,st) (parts.map List.length)
      (e.parallel lane q states starts segs++tail) = some (parts,tail) := by
  rw [Encoder.parallel,found,separate_serial,coder,bits]
  exact chunks_read x st parts tail

/-! ## Segments with many chunks -/

/-- The bytes of a segment that is divided into chunks. LZMA2 allows 64 KiB of code and 2 MiB
    of output in a chunk. Where a chunk ends therefore depends on the probabilities, and
    `cut` may read them. -/
def chunked (cut : List ((Option E × Bool) × Prob) → List (List ((Option E × Bool) × Prob)))
    (es : List ((Option E × Bool) × Prob)) : Bytes := ((cut es).map chunk).flatten

namespace Syntax

variable {g : Syntax S E}

omit [DecidableEq E] in
@[simp] theorem events_bits (x : S) (bits : List Bool) :
    (g.events x bits).map Prod.snd = bits := by
  induction bits generalizing x with
  | nil => rfl
  | cons b bits ih => rw [events,List.map_cons,ih]

omit [DecidableEq E] in
theorem events_append (x : S) (bits more : List Bool) : g.events x (bits++more) =
    g.events x bits++g.events (bits.foldl g.step x) more := by
  induction bits generalizing x with
  | nil => rfl
  | cons b bits ih => exact congrArg (_::·) (ih _)

omit [DecidableEq E] in
theorem segments_flatten (x : S) (parts : List (List Bool)) :
    (g.segments x parts).flatten = g.events x parts.flatten := by
  induction parts generalizing x with
  | nil => rfl
  | cons bits parts ih => rw [segments,List.flatten_cons,ih,List.flatten_cons,events_append]

omit [DecidableEq E] in
/-- Any division of the events of a syntax is a list of segments of it. -/
theorem segments_division (es : List (List (Option E × Bool))) (x : S) (bits : List Bool)
    (eq : es.flatten = g.events x bits) : es = g.segments x (es.map (·.map Prod.snd)) := by
  induction es generalizing x bits with
  | nil => rfl
  | cons e es ih =>
    have split : bits = e.map Prod.snd++es.flatten.map Prod.snd := by
      rw [← events_bits (g := g) x bits,← eq,List.flatten_cons,List.map_append]
    rw [split,events_append,List.flatten_cons] at eq
    have parts := List.append_inj eq (by
      rw [← List.length_map (f := Prod.snd) (as := g.events _ _),events_bits,List.length_map])
    rw [List.map_cons,segments,← parts.1,← ih _ _ parts.2]

end Syntax

/-- **The limits of a chunk do not limit a segment.** Every segment may be divided into chunks
    at positions that depend on the probabilities. A serial decoder reads the bits of the
    whole input back. -/
theorem parallel_chunks {e : Encoder I C T Q (Option E) UInt8} {lane : Nat → Lane I}
    {segs : List (Nat × Nat)}
    {cut : List ((Option E × Bool) × Prob) → List (List ((Option E × Bool) × Prob))}
    (whole : ∀ es, (cut es).flatten = es) (coder : e.coder = chunked cut) (q : Q)
    (st : Option E → Prob) (states : Bracket (Q → Q)) {starts : List (Option E → Prob)}
    (found : starts = serialStarts st (e.scanned lane q states segs)) (g : Syntax S E) (x : S)
    (bits : List Bool) (follows : (e.scanned lane q states segs).flatten = g.events x bits)
    (tail : Bytes) : ∃ parts : List (List Bool), parts.flatten = bits ∧
      g.source.chunks (x,st) (parts.map List.length)
        (e.parallel lane q states starts segs++tail) = some (parts,tail) := by
  obtain ⟨bytes,events⟩ := serial_pieces chunk whole st (e.scanned lane q states segs)
  rw [follows] at events
  have form := Syntax.segments_division _ x bits events
  refine ⟨(pieces cut st (e.scanned lane q states segs)).map (·.map Prod.snd),?_,?_⟩
  · rw [← List.map_flatten,events,Syntax.events_bits]
  · rw [Encoder.parallel,found,separate_serial,coder]
    change g.source.chunks _ _ (Carried.serial (fun es => ((cut es).map chunk).flatten) _ _++_) = _
    rw [bytes]
    conv => lhs;arg 4;arg 1;rw [form]
    exact chunks_read x st _ tail

end RCompress.LZMA
