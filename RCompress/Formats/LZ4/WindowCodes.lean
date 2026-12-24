import RCompress.Algorithms.WindowMaps
import RCompress.Formats.LZ4.LinkedParts

/-!
One number of two bytes for each symbol, with one that is shared.

Two bytes have room for the 256 byte values and 65280 positions of a window. LZ4 needs
more, so here the positions 0 to 256, the oldest ones, share the number 256. A worker that
moves these numbers cannot tell the shared positions apart. It does not have to if none of
the last n numbers is the shared one. Then the window behind the part follows from the window
in front of it by one lookup for each number.

The numbers serve the windows only, so a worker keeps no more than the last n of them. The
output comes from a second pass: the serial decoder with the window in front of the part.
It also finds every error. A part with a shared number at its end costs time, because the
next part then waits for its output, and never a wrong byte.
-/
namespace RCompress.LZ.Provenance

variable {p : Limits} {n : Nat} {ts : List Token} {tss : List (List Token)} {h a : Bytes}

/-- A byte is its value and a position above 256 its index. All others are 256. -/
def Sym.code : Sym n → Nat
  | .byte b => b.toNat
  | .ref i => max i 256

/-- The byte for a number, unless that is 256. One table does it: the window with the byte
    values in its first 256 places. -/
def spell (w : Vector UInt8 n) (c : Nat) : UInt8 :=
  if c < 256 then UInt8.ofNat c else w[c]?.getD 0

theorem code_fits (le : n ≤ 65536) (x : Sym n) : x.code < 65536 := by
  cases x with
  | byte b => have := b.toNat_lt;simp only [Sym.code];omega
  | ref i => have := i.isLt;simp only [Sym.code];omega

theorem spell_code (w : Vector UInt8 n) (x : Sym n) (own : x.code ≠ 256) :
    spell w x.code = resolve w x := by
  cases x with
  | byte b => simp [spell,Sym.code,resolve,b.toNat_lt]
  | ref i =>
    have far : 256 < i.val := by simp only [Sym.code] at own;omega
    have eq : Sym.code (.ref i) = i.val := by simp only [Sym.code];omega
    rw [eq,spell,ite_eq_right (by omega)]
    simp [resolve]

/-- The replay of a worker that moves numbers instead of symbols. -/
def codes (p : Limits) (n : Nat) (ts : List Token) : Option (List Nat) :=
  replay p (fun b => b.toNat) ((unknown n).toList.map Sym.code) ts

theorem codes_trace : codes p n ts = (trace p n ts).map (List.map Sym.code) :=
  replay_map (lit := Sym.byte) Sym.code _

/-- The last n numbers, those of the unknown window included. -/
def codeTail (n : Nat) (cs : List Nat) : Vector Nat n := slide ((unknown n).map Sym.code) cs

theorem codeTail_map (s : List (Sym n)) :
    codeTail n (s.map Sym.code) = (tailOf s).map Sym.code := slide_map Sym.code (unknown n) s

/-- **Numbers without a shared one give the next window.** `h` is all output in front of the
    part and `a` that of the part. -/
theorem window_codes (le : p.window ≤ n) (ok : Expands p h ts a) :
    ∃ cs, codes p n ts = some cs ∧ (256 ∉ codeTail n cs →
      frame n (h++a) = (codeTail n cs).map (spell (frame n h))) := by
  obtain ⟨s,run,_,rfl⟩ := (expands_trace le).mp ok
  refine ⟨s.map Sym.code,by rw [codes_trace,run];rfl,fun own => ?_⟩
  rw [codeTail_map] at own ⊢
  rw [frame_carry,carry,Vector.map_map]
  apply Vector.map_congr_left
  intro x mem
  exact (spell_code _ x fun shared => own (Vector.mem_map.mpr ⟨x,mem,shared⟩)).symm

/-- When all of them are bytes, the window in front of the part does not matter, and a worker
    can go on behind the part at once. -/
theorem window_known (le : p.window ≤ n) (ok : Expands p h ts a) :
    ∃ cs, codes p n ts = some cs ∧ ((∀ c ∈ codeTail n cs, c < 256) →
      frame n (h++a) = (codeTail n cs).map UInt8.ofNat) := by
  obtain ⟨cs,run,right⟩ := window_codes le ok
  refine ⟨cs,run,fun known => ?_⟩
  rw [right fun mem => Nat.lt_irrefl _ (known _ mem)]
  apply Vector.map_congr_left
  intro c mem
  rw [spell,ite_eq_left (known c mem)]

/-! ## The second pass -/

/-- The window and the length of the history are all that the serial decoder needs. -/
theorem decode_recent (le : p.window ≤ n) (h : Bytes) (ts : List Token) :
    decode p ((frame n h).toList.drop (n-h.length)) ts = decode p h ts := by
  rcases Nat.le_total h.length n with short | long
  · rw [frame_short short,List.drop_append_of_le_length (by simp)]
    simp
  · rw [frame_long long,Nat.sub_eq_zero_of_le long,List.drop_zero,retain]
    conv => rhs;rw [← List.take_append_drop (h.length-n) h]
    rw [← replay_decode,← replay_decode]
    exact (replay_front _ _ (by rw [List.length_drop];omega)).symm

/-- The window behind a part, as a chain of workers finds it: from the numbers of the part if
    none of them is shared, otherwise from its output `a`. -/
def next (p : Limits) (w : Vector UInt8 n) (ts : List Token) (a : Bytes) : Vector UInt8 n :=
  match codes p n ts with
  | some cs => if 256 ∉ codeTail n cs then (codeTail n cs).map (spell w) else slide w a
  | none => slide w a

theorem next_right (le : p.window ≤ n) (ok : Expands p h ts a) :
    next p (frame n h) ts a = frame n (h++a) := by
  obtain ⟨cs,run,right⟩ := window_codes le ok
  simp only [next,run]
  split
  next own => exact (right own).symm
  next => exact (frame_append n h a).symm

/-- Every part is decoded by the serial decoder behind its window alone. `k` counts the bytes
    in front of the part. -/
def second (p : Limits) : Nat → Vector UInt8 n → List (List Token) → Option Bytes
  | _,_,[] => some []
  | k,w,ts::tss => do
    let a ← decode p (w.toList.drop (n-k)) ts
    let b ← second p (k+a.length) (next p w ts a) tss
    return a++b

/-- **Both passes together are the serial decoder**, for every division into parts, with the
    same rejected streams, and whichever windows come from the numbers. -/
theorem second_serial (le : p.window ≤ n) (h : Bytes) (tss : List (List Token)) :
    second p h.length (frame n h) tss = decode p h tss.flatten := by
  induction tss generalizing h with
  | nil => rfl
  | cons ts tss ih =>
    rw [second,decode_recent le,List.flatten_cons]
    apply Option.ext
    intro out
    rw [← replay_decode (ts := ts++_),replay_append]
    simp only [replay_decode,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq]
    constructor
    · rintro ⟨a,first,b,rest,rfl⟩
      rw [next_right le (decode_iff.mp first),← List.length_append,ih] at rest
      exact ⟨a,b,first,rest,rfl⟩
    · rintro ⟨a,b,first,rest,rfl⟩
      refine ⟨a,first,b,?_,rfl⟩
      rwa [next_right le (decode_iff.mp first),← List.length_append,ih]

end RCompress.LZ.Provenance

namespace RCompress.LZ4
open LZ LZ.Provenance

/-- **Linked blocks with one number of two bytes for each symbol.** Every run of blocks is
    decoded by the serial decoder behind the last 65536 bytes, which the chain finds ahead of
    the output where no number is shared. -/
theorem linked_codes (size : Nat) (h : Bytes) (runs : List (List Token)) :
    second (n := 65536) (limits size) h.length (frame 65536 h) runs =
      decode (limits size) h runs.flatten :=
  second_serial (by simp [limits]) h runs

/-- The numbers fit in two bytes. -/
theorem linked_fits (x : Sym 65536) : x.code < 65536 := code_fits (Nat.le_refl _) x

end RCompress.LZ4
