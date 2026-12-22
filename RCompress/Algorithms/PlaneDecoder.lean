import RCompress.Algorithms.WindowMaps
import RCompress.Core.PlaceBytes

/-!
The parallel decoder on bytes alone.

Every step of the symbolic decoder is written here with two byte planes, two
dummy windows and one lookup table per window. The symbol type does not occur
in the definitions, so a port can compare itself with them step by step. The
result is the serial decoder, including the inputs it rejects.
-/
namespace RCompress.LZ.Provenance
open TreeScan

variable {p : Limits} {n : Nat} {ts : List Token} {h : Bytes}

/-- One chunk decoded without its history. -/
structure Planes where
  low : Bytes
  high : Bytes
  deriving Repr, DecidableEq

namespace Planes

/-- A worker runs the ordinary byte decoder on both planes. -/
def read (p : Limits) (n : Nat) (ts : List Token) : Option Planes := do
  let low ← decode p (lowWindow n).toList ts
  let high ← decode p (highWindow n).toList (ts.map blank)
  return ⟨low,high⟩

/-- The window behind a chunk: the last n pairs, dummy windows included, through
    the table of the window in front of it. -/
def next (c : Planes) (w : Vector UInt8 n) : Vector UInt8 n :=
  Vector.zipWith (look w) (slide (lowWindow n) c.low) (slide (highWindow n) c.high)

/-- The output bytes of a chunk. -/
def output (c : Planes) (w : Vector UInt8 n) : Bytes := List.zipWith (look w) c.low c.high

/-- No pair names one of the k oldest window positions. -/
def known (k : Nat) (c : Planes) : Bool :=
  (List.zipWith word c.low c.high).all fun x => x < 256 || 32768+k ≤ x

/-- The high planes of the last n pairs are zero. -/
def clean (n : Nat) (c : Planes) : Bool := (slide (highWindow n) c.high).toList.all (· == 0)

/-- Check and resolve the chunks along the serial chain of windows. `base` counts
    the bytes in front of the first chunk. -/
def chain (base : Nat) (w : Vector UInt8 n) : List Planes → Option Bytes
  | [] => some []
  | c::cs =>
    if c.known (n-base) then
      (chain (base+c.low.length) (c.next w) cs).map (c.output w ++ ·)
    else none

/-- Decode all chunks without history, then resolve them. -/
def decoder (p : Limits) (n : Nat) (h : Bytes) (tss : List (List Token)) : Option Bytes := do
  let cs ← tss.mapM (read p n)
  chain h.length (frame n h) cs

/-! ## Correctness -/

/-- The planes of a symbolic chunk. -/
def ofSym (s : List (Sym n)) : Planes := ⟨s.map Sym.low,s.map Sym.high⟩

theorem read_trace (ts : List Token) : read p n ts = (trace p n ts).map ofSym := by
  rw [read,low_plane,high_plane]
  cases trace p n ts <;> rfl

theorem next_carry (small : n ≤ 32768) (s : List (Sym n)) (w : Vector UInt8 n) :
    (ofSym s).next w = carry (tailOf s) w := by
  rw [carry_planes small,(tail_planes s).1,(tail_planes s).2]
  rfl

theorem output_resolve (small : n ≤ 32768) (s : List (Sym n)) (w : Vector UInt8 n) :
    (ofSym s).output w = s.map (resolve w) := by
  rw [output,ofSym,zip_planes]
  exact List.map_congr_left fun x _ => look_resolve small w x

theorem known_iff (small : n ≤ 32768) (k : Nat) (s : List (Sym n)) :
    (ofSym s).known k = true ↔ Known k s := by
  rw [known,ofSym,zip_planes,List.all_eq_true]
  constructor
  · intro ok i mem
    have := ok _ (List.mem_map_of_mem mem)
    rw [word_ref small] at this
    simp only [Bool.or_eq_true,decide_eq_true_eq] at this
    omega
  · intro ok k at_
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp at_
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    cases x with
    | byte b => rw [word_byte];have := b.toNat_lt;omega
    | ref i => rw [word_ref small];have := ok i mem;omega

/-- The test on the high plane finds the clean tails. -/
theorem clean_iff (small : n ≤ 32768) (s : List (Sym n)) :
    (ofSym s).clean n = true ↔ Clean (tailOf s) := by
  rw [clean,ofSym,← (tail_planes s).2,clean_list,List.all_eq_true,Vector.toList_map]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,beq_iff_eq,
    high_zero small]

theorem chain_fill (small : n ≤ 32768) (base : Nat) (w : Vector UInt8 n)
    (ss : List (List (Sym n))) : chain base w (ss.map ofSym) =
      if Admitted n base ss then some (fill (windows w (ss.map tailOf)) ss) else none := by
  induction ss generalizing base w with
  | nil => rfl
  | cons s ss ih =>
    have len : (ofSym s).low.length = s.length := List.length_map ..
    rw [List.map_cons,chain,next_carry small,output_resolve small,ih,len]
    simp only [known_iff small]
    by_cases first : Known (n-base) s
    · rw [ite_eq_left first]
      by_cases rest : Admitted n (base+s.length) ss
      · have all : Admitted n base (s::ss) := ⟨first,rest⟩
        rw [ite_eq_left rest,ite_eq_left all]
        rfl
      · have no : ¬Admitted n base (s::ss) := fun x => rest x.2
        rw [ite_eq_right rest,ite_eq_right no]
        rfl
    · have no : ¬Admitted n base (s::ss) := fun x => first x.1
      rw [ite_eq_right first,ite_eq_right no]

/-- **The decoder on two byte planes is the serial decoder.** -/
theorem decoder_decode (le : p.window ≤ n) (small : n ≤ 32768) (h : Bytes)
    (tss : List (List Token)) : decoder p n h tss = decode p h tss.flatten := by
  rw [← assemble_decode (n := n) (scan := windows) (fun _ _ => rfl) le]
  have all : tss.mapM (read p n) = (tss.mapM (trace p n)).map (List.map ofSym) := by
    induction tss with
    | nil => rfl
    | cons ts tss ih =>
      rw [List.mapM_cons,List.mapM_cons,ih,read_trace]
      cases trace p n ts <;> cases tss.mapM (trace p n) <;> rfl
  rw [decoder,all,assemble]
  cases tss.mapM (trace p n) with
  | none => rfl
  | some ss => exact chain_fill small _ _ ss

/-! ## Rounds -/

/-- Only the last n bytes of the history matter. -/
theorem decode_retain (le : p.window ≤ n) (h : Bytes) (ts : List Token) :
    decode p (retain n h) ts = decode p h ts := by
  rw [← replay_decode,← replay_decode]
  by_cases long : n ≤ h.length
  · conv => rhs;rw [← List.take_append_drop (h.length-n) h]
    exact (replay_front _ (retain n h) (by rw [retain_length];omega)).symm
  · rw [retain,show h.length-n = 0 by omega,List.drop_zero]

theorem decode_append (h : Bytes) (ts us : List Token) : decode p h (ts++us) =
    (decode p h ts).bind fun a => (decode p (h++a) us).map (a ++ ·) := by
  apply Option.ext
  intro out
  simp only [← replay_decode,replay_append,Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨a,b,first,rest,rfl⟩
    exact ⟨a,first,b,rest,rfl⟩
  · rintro ⟨a,first,b,rest,rfl⟩
    exact ⟨a,b,first,rest,rfl⟩

/-- **Rounds.** Chunks can be decoded in rounds. A round needs the last n bytes of the
    output in front of it and nothing else. -/
theorem decoder_rounds (le : p.window ≤ n) (small : n ≤ 32768) (h : Bytes)
    (tss uss : List (List Token)) : decoder p n h (tss++uss) =
      (decoder p n h tss).bind fun a => (decoder p n (retain n (h++a)) uss).map (a ++ ·) := by
  simp only [decoder_decode le small,List.flatten_append,decode_append,decode_retain le]

/-- The first chunk of a round has its history. The ordinary decoder is enough for it. -/
theorem decoder_first (le : p.window ≤ n) (small : n ≤ 32768) (h : Bytes)
    (ts : List Token) (tss : List (List Token)) : decoder p n h (ts::tss) =
      (decode p h ts).bind fun a => (decoder p n (retain n (h++a)) tss).map (a ++ ·) := by
  simp only [decoder_decode le small,List.flatten_cons,decode_append,decode_retain le]

/-! ## Writing the output -/

/-- The length does not depend on the window, so all offsets are known before it is. -/
theorem output_length (c : Planes) (w : Vector UInt8 n) :
    (c.output w).length = min c.low.length c.high.length := List.length_zipWith

/-- The output bytes of every chunk, resolved with the chain of windows. -/
def pieces (w : Vector UInt8 n) : List Planes → List Bytes
  | [] => []
  | c::cs => c.output w :: pieces (c.next w) cs

theorem chain_pieces {base : Nat} {w : Vector UInt8 n} {cs : List Planes} {out : Bytes}
    (got : chain base w cs = some out) : out = (pieces w cs).flatten := by
  induction cs generalizing base w out with
  | nil => cases got;rfl
  | cons c cs ih =>
    rw [chain] at got
    split at got
    · obtain ⟨rest,later,rfl⟩ := Option.map_eq_some_iff.mp got
      rw [ih later]
      rfl
    · contradiction

/-- **Chunks may be resolved and written in any order.** A chunk needs its two planes, the
    window in front of it and its offset. When all chunks are written, the buffer holds
    the output of the serial decoder. -/
theorem decoder_placed (le : p.window ≤ n) (small : n ≤ 32768) {tss : List (List Token)}
    {cs : List Planes} {out buf : Bytes} {jobs : List (Nat × Bytes)}
    (serial : decode p h tss.flatten = some out) (run : tss.mapM (read p n) = some cs)
    (perm : jobs.Perm (Wire.starts 0 (pieces (frame n h) cs)))
    (room : buf.length = out.length) : Wire.placeAll buf jobs = out := by
  rw [← decoder_decode le small,decoder,run] at serial
  have eq := chain_pieces serial
  rw [eq] at room ⊢
  exact Wire.place_exact perm room

/-! ## Combined maps for a tree -/

/-- Two chunks combined without a window. Bytes stay, references are looked up in
    both planes of the earlier tail. A tree reads two tables where a chain reads one. -/
def combine (a b : Vector UInt8 n × Vector UInt8 n) : Vector UInt8 n × Vector UInt8 n :=
  (Vector.zipWith (look a.1) b.1 b.2,
    Vector.zipWith (fun low high => if high = 0 then 0 else look a.2 low high) b.1 b.2)

theorem combine_compose (small : n ≤ 32768) (a b : Tail n) :
    combine (a.map Sym.low,a.map Sym.high) (b.map Sym.low,b.map Sym.high) =
      ((compose a b).map Sym.low,(compose a b).map Sym.high) := by
  rw [combine,Prod.mk.injEq]
  constructor <;> ext i hi <;>
    simp only [Vector.getElem_zipWith,Vector.getElem_map,compose]
  · rw [look_resolve small]
    cases b[i] <;> simp [resolve,through,Sym.low]
  · split
    next zero =>
      obtain ⟨c,eq⟩ := (high_zero small _).mp zero
      rw [eq]
      rfl
    next live =>
      rw [look_resolve small]
      cases eq : b[i] with
      | byte c => rw [eq] at live;exact absurd rfl live
      | ref j => simp [resolve,through]

end Planes
end RCompress.LZ.Provenance
