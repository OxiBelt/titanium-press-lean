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

The parser is an arbitrary function of a segment and its matches, and so is the map from
tokens to contexts. Neither the ratio nor the speed is part of the statements.
-/
namespace RCompress.LZMA
open TreeFinder Carried ClassSplit TreeScan

variable {C T Q E B S : Type} [DecidableEq C] [DecidableEq E]

/-- The parts of the encoder. `Q` is what the tokens carry from segment to segment, which is
    the state of the automaton and the last distances. -/
structure Encoder (C T Q E B : Type) where
  finder : Finder
  kind : Nat → C
  window : Nat
  /-- Tokens of a segment from its first position and the matches of all its positions. -/
  parse : Nat → List (List (Nat × Nat)) → List T
  move : Q → T → Q
  /-- Contexts and bits of a token. -/
  events : Q → T → List (E × Bool)
  /-- The bytes of a segment. The coder starts afresh with every segment. -/
  coder : List ((E × Bool) × Prob) → List B

/-- The matches of n positions from s on in the reports of a finder. -/
def read (log : List (Nat × List (Nat × Nat))) (s n : Nat) : List (List (Nat × Nat)) :=
  (List.range' s n).map fun p => (log.lookup p).getD []

/-- A finder that starts with empty trees at `start` and inserts `count` positions. `order` is
    the order in which its workers do that. -/
structure Lane where
  start : Nat
  count : Nat
  order : List Nat

namespace Encoder

variable (e : Encoder C T Q E B)

/-- The reports of one finder. -/
def search (order : List Nat) : List (Nat × List (Nat × Nat)) :=
  (forest e.finder e.kind e.window).log (fun _ => .nil) order

/-- What a segment does to the state of the tokens. -/
def effect (ts : List T) (q : Q) : Q := ts.foldl e.move q

/-- The events of a list of tokens. -/
def expand (q : Q) : List T → List (E × Bool)
  | [] => []
  | t::ts => e.events q t++expand (e.move q t) ts

/-- The serial encoder behind one search of the whole input. A segment is given by its first
    position and its length. -/
def serial (log : List (Nat × List (Nat × Nat))) :
    Q → (E → Prob) → List (Nat × Nat) → List B
  | _, _, [] => []
  | q, st, (s,n)::segs =>
    let ts := e.parse s (read log s n)
    let es := e.expand q ts
    e.coder (trail st es)++serial log (e.effect ts q) (after st es) segs

/-- The tokens of every segment from the reports of its lane. -/
def tokens (lane : Nat → Lane) (segs : List (Nat × Nat)) : List (List T) :=
  segs.map fun x => e.parse x.1 (read (e.search (lane x.1).order) x.1 x.2)

/-- The events of every segment from the state in front of it. -/
def allEvents (starts : List Q) (tokens : List (List T)) : List (List (E × Bool)) :=
  List.zipWith e.expand starts tokens

/-- The same with the states from a scan. The tree combines the effects of the segments. -/
def scanned (lane : Nat → Lane) (q : Q) (states : Bracket (Q → Q)) (segs : List (Nat × Nat)) :
    List (List (E × Bool)) :=
  e.allEvents (states.scan (fun f g => g ∘ f) (fun f q => f q) q) (e.tokens lane segs)

/-- The parallel encoder. `starts` has the probabilities in front of every segment. -/
def parallel (lane : Nat → Lane) (q : Q) (states : Bracket (Q → Q)) (starts : List (E → Prob))
    (segs : List (Nat × Nat)) : List B :=
  separate e.coder starts (e.scanned lane q states segs)

end Encoder

/-- A lane serves a segment if it starts one window before it, covers it and keeps the order
    inside every class. -/
structure Lane.Serves (l : Lane) (e : Encoder C T Q E B) (s n : Nat) : Prop where
  early : l.start ≤ s-e.window
  covers : s+n ≤ l.start+l.count
  keeps : ∀ c, (forest e.finder e.kind e.window).part c l.order =
    (forest e.finder e.kind e.window).part c (List.range' l.start l.count)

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

variable {e : Encoder C T Q E B} {l : Lane} {s n p : Nat}

/-- A schedule that keeps the order inside every class has the positions of the list. -/
theorem order_mem {P : Type} {M : Machine P C S B} {sched ps : List P}
    (same : ∀ c, M.part c sched = M.part c ps) (x : P) : x ∈ sched ↔ x ∈ ps := by
  have := congrArg (x ∈ ·) (same (M.kind x))
  simpa [Machine.part] using this

omit [DecidableEq E] in
/-- **A lane gives a segment the matches of the serial finder.** -/
theorem read_lane (serves : l.Serves e s n) :
    read (e.search l.order) s n =
      (List.range' s n).map (answer e.finder e.kind e.window) := by
  refine List.map_congr_left fun p mem => ?_
  have range := List.mem_range'_1.mp mem
  have early := serves.early
  have covers := serves.covers
  have inside : p ∈ l.order := (order_mem serves.keeps p).mpr
    (List.mem_range'_1.mpr (by omega))
  rw [Encoder.search,forest_log serves.keeps,lookup_map inside,Option.getD_some,answer]
  exact lane_start (before_up e.kind p).1 (before_up e.kind p).2 (by omega)

omit [DecidableEq E] in
/-- The one search of the whole input is a lane for every segment. -/
theorem serial_serves {N : Nat} (inside : s+n ≤ N) :
    (Lane.mk 0 N (List.range N)).Serves e s n :=
  ⟨Nat.zero_le _,by simpa using inside,fun c => by rw [List.range_eq_range']⟩

/-- **The parallel encoder writes the serial bytes.** Lanes start one window before the
    segments that they serve, their workers divide the classes in any way that keeps the order
    inside every class, and the scan over the states has a tree of any shape. The scan over
    the probabilities may be any method that finds the serial ones. No state is reset between
    the segments. -/
theorem parallel_serial {N : Nat} {lane : Nat → Lane} {segs : List (Nat × Nat)}
    (inside : ∀ x ∈ segs, x.1+x.2 ≤ N) (serves : ∀ x ∈ segs, (lane x.1).Serves e x.1 x.2)
    (q : Q) (st : E → Prob) (states : Bracket (Q → Q))
    (leaves : states.leaves = (e.tokens lane segs).map e.effect) {starts : List (E → Prob)}
    (found : starts = serialStarts st (e.scanned lane q states segs)) :
    e.parallel lane q states starts segs = e.serial (e.search (List.range N)) q st segs := by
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
        read (e.search (List.range N)) x.1 x.2 := by
      rw [read_lane (serves x List.mem_cons_self),
        read_lane (l := ⟨0,N,List.range N⟩) (serial_serves (inside x List.mem_cons_self))]
    rw [Encoder.tokens,List.map_cons,List.map_cons,TreeScan.states,Encoder.allEvents,
      List.zipWith_cons_cons,Carried.serial,Encoder.serial,same]
    exact congrArg _ (next _ _)

/-- The same with a scan over bounded effects, again with a tree of any shape. -/
theorem parallel_bounded {N : Nat} {lane : Nat → Lane} {segs : List (Nat × Nat)}
    (inside : ∀ x ∈ segs, x.1+x.2 ≤ N) (serves : ∀ x ∈ segs, (lane x.1).Serves e x.1 x.2)
    (q : Q) (st : E → Prob) (states : Bracket (Q → Q))
    (leaves : states.leaves = (e.tokens lane segs).map e.effect) (probs : Bracket (E → Sealed))
    (effects : probs.leaves = (e.scanned lane q states segs).map condense) :
    e.parallel lane q states
      (probs.scan (fun a b c => (a c).mul (b c)) (fun a st c => (a c).act (st c)) st) segs =
        e.serial (e.search (List.range N)) q st segs :=
  parallel_serial inside serves q st states leaves (bounded_scan probs _ effects st)

/-! ## Summaries before the state is known -/

omit [DecidableEq C] [DecidableEq E] in
/-- The events of an encoder that carries the state of LZMA and the last distances. A token
    may contain its position. -/
theorem expand_spelled (e : Encoder C T (Fin 12 × Recent Nat) E B) (move : T → Move)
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
theorem expand_same (e : Encoder C T (Fin 12 × Recent Nat) E B) (move : T → Move)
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
theorem parallel_decodes {e : Encoder C T Q (Option E) UInt8} {lane : Nat → Lane}
    {segs : List (Nat × Nat)} (coder : e.coder = chunk) (q : Q) (st : Option E → Prob)
    (states : Bracket (Q → Q)) {starts : List (Option E → Prob)}
    (found : starts = serialStarts st (e.scanned lane q states segs)) (g : Syntax S E) (x : S)
    (parts : List (List Bool)) (bits : e.scanned lane q states segs = g.segments x parts)
    (tail : Bytes) : g.source.chunks (x,st) (parts.map List.length)
      (e.parallel lane q states starts segs++tail) = some (parts,tail) := by
  rw [Encoder.parallel,found,separate_serial,coder,bits]
  exact chunks_read x st parts tail

end RCompress.LZMA
