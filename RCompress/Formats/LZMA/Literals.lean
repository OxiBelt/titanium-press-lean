import RCompress.Algorithms.CarriedModel
import RCompress.Algorithms.Provenance
import RCompress.Formats.LZMA.RangeCoder

/-!
Why an LZMA chunk cannot be decoded without its window.

A chunk of DEFLATE tokens can be replayed over bytes and references to an unknown
window. LZMA reads a literal with probabilities that the byte in front of it selects.
The window therefore decides which bits the range decoder sees, and not only which
bytes are copied. One chunk of seven bytes is valid behind two windows and has a
different second byte behind each. The byte occurs in neither window. No list of bytes
and references gives both results. This holds although the chunk starts with fresh
probabilities.

The decoder below handles the literals of LZMA with lc = 3, lp = 0 and pb = 2.
-/
namespace RCompress.LZMA
open Carried LZ LZ.Provenance

/-- The contexts that a run of literals uses. -/
inductive Place where
  /-- Literal or copy, by the position modulo four. -/
  | flag (align : Nat)
  /-- A bit of a literal, by the top three bits of the byte in front of it and the bits that
      were read so far with a one in front of them. -/
  | tree (group node : Nat)
  deriving Repr, DecidableEq

/-- The decoder of literals between two bits. -/
structure Plain where
  position : Nat
  last : UInt8
  /-- Zero in front of a flag. -/
  node : Nat
  /-- A flag announced a copy. -/
  copies : Bool
  out : Bytes
  /-- Probabilities that differ from the initial one, the latest first. -/
  changed : List (Place × Nat)
  deriving Repr, DecidableEq

namespace Plain

def place (s : Plain) : Place :=
  if s.node = 0 then .flag (s.position%4) else .tree (s.last.toNat/32) s.node

def probability (s : Plain) : Nat := (s.changed.lookup s.place).getD 1024

def step (s : Plain) (b : Bool) : Plain :=
  let changed := (s.place,adapt b s.probability)::s.changed
  if s.node = 0 then {s with node := 1,copies := s.copies || b,changed}
  else if s.node < 128 then {s with node := 2*s.node+b.toNat,changed}
  else
    let x := UInt8.ofNat (2*s.node+b.toNat)
    ⟨s.position+1,x,0,s.copies,s.out++[x],changed⟩

def source : Source Plain := ⟨fun s => .adaptive s.probability,step⟩

end Plain

/-- Decode n literals behind a window. All probabilities are fresh. The code must end at
    zero and the chunk must be used up. -/
def literalsFrom (align : Nat) (last : UInt8) (n : Nat) (chunk : Bytes) : Option Bytes := do
  let r ← Reader.start chunk
  let (_,s,r) ← Plain.source.readMany (9*n) ⟨align,last,0,false,[],[]⟩ r
  if s.copies = false ∧ r.code = 0 ∧ r.rest = [] then some s.out else none

def literals (window : Bytes) (n : Nat) (chunk : Bytes) : Option Bytes :=
  literalsFrom (window.length%4) (window.getLast?.getD 0) n chunk

/-- The bytes of the example. -/
def sample : Bytes := [0,1,32,252,0,0,0]

theorem sample_reads : ∀ align < 4,
    literalsFrom align 10 2 sample = some [2,128] ∧
      literalsFrom align 97 2 sample = some [2,132] := by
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

/-- **No symbolic decoding of LZMA literals.** For every size of the window there are two
    windows and one chunk that is valid behind both. No list of bytes and references to the
    window gives both outputs. -/
theorem window_decides (pos : 0 < n) : ∃ (w w' : Vector UInt8 n) (chunk out out' : Bytes),
    literals w.toList 2 chunk = some out ∧ literals w'.toList 2 chunk = some out' ∧
      ¬∃ s : List (Sym n), s.map (resolve w) = out ∧ s.map (resolve w') = out' := by
  refine ⟨.replicate n 10,.replicate n 97,sample,[2,128],[2,132],?_,?_,?_⟩
  · have := (sample_reads (n%4) (Nat.mod_lt _ (by omega))).1
    simpa [literals,List.getLast?_replicate,Nat.ne_of_gt pos] using this
  · have := (sample_reads (n%4) (Nat.mod_lt _ (by omega))).2
    simpa [literals,List.getLast?_replicate,Nat.ne_of_gt pos] using this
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
