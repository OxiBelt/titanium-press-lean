import RCompress.Algorithms.CarriedModel
import RCompress.Algorithms.Provenance
import RCompress.Formats.LZMA.RangeCoder
import RCompress.Formats.LZMA.States

/-!
Why an LZMA chunk cannot be decoded without its window.

A chunk of DEFLATE tokens can be replayed over bytes and references to an unknown
window. LZMA reads a literal with probabilities that earlier bytes select. These are the
top lc bits of the byte in front of the literal and, behind a copy, the byte at the last
distance. The window therefore decides which bits the range decoder sees, and not only
which bytes are copied. For every lc there is a chunk that is valid behind two windows
and has a literal that differs. The byte occurs in neither window. No list of bytes and
references gives both results. This holds although the chunk starts with a fresh state
and fresh probabilities.

The decoder below handles literals and short repeats for lp = 0 and pb = 2.
-/
namespace RCompress.LZMA
open Carried LZ LZ.Provenance

/-- The contexts that literals and short repeats use. -/
inductive Place where
  /-- Literal or copy, by the state and the position modulo four. -/
  | flag (state align : Nat)
  /-- The next two flags of a copy: a new or an earlier distance, the last or an older one. -/
  | again (which state : Nat)
  /-- One byte from the last distance or more. -/
  | long (state align : Nat)
  /-- A bit of a literal, by the top bits of the byte in front of it and a node. The node has
      the bits that were read so far with a one in front of them, and behind a copy also the
      next bit of the byte at the last distance. -/
  | tree (group node : Nat)
  deriving Repr, DecidableEq

/-- What the next bit belongs to. -/
inductive Stage where
  | flag | again | last | long
  /-- `same` holds behind a copy as long as all bits agree with the byte at the last
      distance. -/
  | literal (node : Nat) (same : Bool)
  deriving Repr, DecidableEq

/-- The decoder between two bits. The last distance is one, as a state reset leaves it. The
    byte in front is then also the byte at the last distance. -/
structure Small where
  lc : Nat
  position : Nat
  last : UInt8
  state : Fin 12 := 0
  stage : Stage := .flag
  /-- A token came that is neither a literal nor a short repeat. -/
  other : Bool := false
  out : Bytes := []
  /-- Probabilities that differ from the initial one, the latest first. -/
  changed : List (Place × Nat) := []
  deriving Repr, DecidableEq

namespace Small

/-- The bit of the byte at the last distance that belongs to a node. -/
def known (s : Small) (node : Nat) : Nat := s.last.toNat/2^(7-node.log2)%2

def place (s : Small) : Place := match s.stage with
  | .flag => .flag s.state.val (s.position%4)
  | .again => .again 0 s.state.val
  | .last => .again 1 s.state.val
  | .long => .long s.state.val (s.position%4)
  | .literal node same => .tree (s.last.toNat/2^(8-s.lc))
    (if same then 256*(1+s.known node)+node else node)

def probability (s : Small) : Nat := (s.changed.lookup s.place).getD 1024

/-- A token is complete. It gives one byte. -/
def finish (s : Small) (kind : Kind) (x : UInt8) : Small :=
  {s with position := s.position+1,last := x,state := next s.state kind,stage := .flag,
          out := s.out++[x]}

def step (s : Small) (b : Bool) : Small :=
  let s := {s with changed := (s.place,adapt b s.probability)::s.changed}
  match s.stage with
  | .flag => {s with stage := if b then .again else .literal 1 (decide (7 ≤ s.state))}
  | .again => {s with stage := .last,other := s.other || !b}
  | .last => {s with stage := .long,other := s.other || b}
  | .long => {s with other := s.other || b}.finish .short s.last
  | .literal node same =>
    if node < 128 then
      {s with stage := .literal (2*node+b.toNat) (same && s.known node == b.toNat)}
    else s.finish .literal (UInt8.ofNat (2*node+b.toNat))

/-- Read bits until there are n bytes. -/
def read (n : Nat) : Nat → Small → Reader → Option (Small × Reader)
  | 0, _, _ => none
  | fuel+1, s, r =>
    if s.out.length = n then some (s,r)
    else do
      let (b,r) ← r.read (.adaptive s.probability)
      read n fuel (s.step b) r

end Small

/-- Decode n bytes of literals and short repeats. The state and all probabilities are fresh.
    The code must end at zero and the chunk must be used up. -/
def bytesFrom (lc align : Nat) (last : UInt8) (n : Nat) (chunk : Bytes) : Option Bytes := do
  let r ← Reader.start chunk
  let (s,r) ← Small.read n (9*n+1) {lc,position := align,last} r
  if s.other = false ∧ r.code = 0 ∧ r.rest = [] then some s.out else none

/-- The same behind a window. -/
def behind (lc : Nat) (window : Bytes) (n : Nat) (chunk : Bytes) : Option Bytes :=
  bytesFrom lc (window.length%4) (window.getLast?.getD 0) n chunk

/-- Two literals. The byte in front of the first one selects its contexts. -/
def sample : Bytes := [0,1,32,252,0,0,0]

theorem sample_reads : ∀ lc < 9, 0 < lc → ∀ align < 4,
    bytesFrom lc align 2 2 sample = some [2,128] ∧
      bytesFrom lc align 225 2 sample = some [2,132] := by
  decide +kernel

/-- A short repeat and two literals. The byte at the last distance selects the contexts of the
    first literal. -/
def flat : Bytes := [0,192,0,128,0,0,0]

theorem flat_reads : ∀ align < 4, bytesFrom 0 align 64 3 flat = some [64,0,32] ∧
    bytesFrom 0 align 16 3 flat = some [16,0,33] := by
  decide +kernel

variable {n : Nat}

/-- Two outputs that differ in a byte that the first window does not hold have no symbolic
    form in common. -/
theorem no_common {w w' : Vector UInt8 n} {out out' : Bytes} {j : Nat} {x y : UInt8}
    (hx : out[j]? = some x) (hy : out'[j]? = some y) (ne : x ≠ y) (new : x ∉ w) :
    ¬∃ s : List (Sym n), s.map (resolve w) = out ∧ s.map (resolve w') = out' := by
  rintro ⟨s,rfl,rfl⟩
  rw [List.getElem?_map,Option.map_eq_some_iff] at hx hy
  obtain ⟨a,at_,rfl⟩ := hx
  obtain ⟨b,at',rfl⟩ := hy
  rw [at_] at at'
  cases at'
  cases a with
  | byte => exact ne rfl
  | ref i => exact new (by simp [resolve])

/-- **No symbolic decoding of LZMA literals.** For every lc and every size of the window there
    are two windows and one chunk that is valid behind both. The outputs differ in a byte that
    neither window holds, and no list of bytes and references to the window gives both. -/
theorem window_decides {lc : Nat} (le : lc ≤ 8) (pos : 0 < n) :
    ∃ (w w' : Vector UInt8 n) (k : Nat) (chunk out out' : Bytes),
      behind lc w.toList k chunk = some out ∧ behind lc w'.toList k chunk = some out' ∧
        (∃ (j : Nat) (x y : UInt8), out[j]? = some x ∧ out'[j]? = some y ∧ x ≠ y ∧
          (x ∉ w ∧ x ∉ w') ∧ y ∉ w ∧ y ∉ w') ∧
        ¬∃ s : List (Sym n), s.map (resolve w) = out ∧ s.map (resolve w') = out' := by
  have align : n%4 < 4 := Nat.mod_lt _ (by omega)
  have full : n ≠ 0 := Nat.ne_of_gt pos
  by_cases zero : lc = 0
  · subst zero
    obtain ⟨one,two⟩ := flat_reads (n%4) align
    refine ⟨.replicate n 64,.replicate n 16,3,flat,[64,0,32],[16,0,33],?_,?_,
      ⟨2,32,33,rfl,rfl,by decide,by simp,by simp⟩,?_⟩
    · simpa [behind,List.getLast?_replicate,full] using one
    · simpa [behind,List.getLast?_replicate,full] using two
    · refine no_common (j := 2) (x := 32) (y := 33) rfl rfl (by decide) ?_
      simp
  · obtain ⟨one,two⟩ := sample_reads lc (by omega) (by omega) (n%4) align
    refine ⟨.replicate n 2,.replicate n 225,2,sample,[2,128],[2,132],?_,?_,
      ⟨1,128,132,rfl,rfl,by decide,by simp,by simp⟩,?_⟩
    · simpa [behind,List.getLast?_replicate,full] using one
    · simpa [behind,List.getLast?_replicate,full] using two
    · refine no_common (j := 1) (x := 128) (y := 132) rfl rfl (by decide) ?_
      simp

/-- The contrast. A list of DEFLATE tokens has one symbolic form for all windows. It exists
    before any window is known. -/
theorem tokens_symbols {p : Limits} {ts : List Token} {a a' : Bytes} {w w' : Vector UInt8 n}
    (le : p.window ≤ n) (one : Expands p w.toList ts a) (two : Expands p w'.toList ts a') :
    ∃ s : List (Sym n), trace p n ts = some s ∧ s.map (resolve w) = a ∧
      s.map (resolve w') = a' := by
  have whole (v : Vector UInt8 n) : frame n v.toList = v := by
    rw [← Vector.toList_inj,frame_long (by simp)]
    simp [retain]
  obtain ⟨s,ok,_,rfl⟩ := (expands_trace le).mp one
  obtain ⟨s',ok',_,rfl⟩ := (expands_trace le).mp two
  rw [ok] at ok'
  cases ok'
  exact ⟨s,ok,by rw [whole],by rw [whole]⟩

end RCompress.LZMA
