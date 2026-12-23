import RCompress.Core.TreeScan
import RCompress.Algorithms.ClassSplit

/-!
Adaptive probabilities that are carried from segment to segment.

LZMA has one probability per context. A bit moves the probability of its context by
1/32 of the distance to the end of the range. A segment is a list of contexts and
bits. What it does to one context depends on the bits of that context only, and the
map from the old to the new probability is monotone. If the two ends of the range
arrive at the same value, all starts do, and the segment determines the probability
without knowing the start. Otherwise the recorded bits are replayed. After 148 bits at
most 32 values are left, so a table of constant size can take the place of the bits.

Effects of neighbouring segments combine before any probability is known. A prefix
scan of any shape gives every segment the probabilities of the serial run. Every
segment is then encoded on its own. The coder is an arbitrary function of the
probabilities and bits of a segment, so the statements cover a range coder that
starts afresh with every segment. The module makes no claim about speed.
-/
namespace RCompress.Carried
open TreeScan ClassSplit

variable {C B : Type} [DecidableEq C] {bits more : List Bool} {p q g n : Nat} {b : Bool}

/-! ## One probability -/

/-- One adaptive step of LZMA with 11-bit probabilities and shift 5. The probability is
    that of a zero. -/
def adapt (b : Bool) (p : Nat) : Nat := if b then p-p/32 else p+(2048-p)/32

/-- The probability after a list of bits. -/
def drive (bits : List Bool) (p : Nat) : Nat := bits.foldl (fun p b => adapt b p) p

@[simp] theorem drive_nil (p : Nat) : drive [] p = p := rfl

@[simp] theorem drive_cons (b : Bool) (bits : List Bool) (p : Nat) :
    drive (b::bits) p = drive bits (adapt b p) := rfl

theorem drive_append (bits more : List Bool) (p : Nat) :
    drive (bits++more) p = drive more (drive bits p) := List.foldl_append ..

/-- The range that LZMA never leaves. -/
def Inside (p : Nat) : Prop := 31 ≤ p ∧ p ≤ 2017

instance (p : Nat) : Decidable (Inside p) := by unfold Inside;infer_instance

theorem adapt_inside (b : Bool) (inside : Inside p) : Inside (adapt b p) := by
  unfold Inside adapt at *
  split <;> omega

/-- **Probabilities stay in 31, …, 2017.** The initial value is 1024. -/
theorem drive_inside (bits : List Bool) (inside : Inside p) : Inside (drive bits p) := by
  induction bits generalizing p with
  | nil => exact inside
  | cons b bits ih => exact ih (adapt_inside b inside)

/-- Both ends of the range are reached and are fixed. -/
theorem ends : drive (List.replicate 127 true) 1024 = 31 ∧ adapt true 31 = 31 ∧
    drive (List.replicate 127 false) 1024 = 2017 ∧ adapt false 2017 = 2017 := by
  decide +kernel

theorem adapt_mono (b : Bool) (le : p ≤ q) (small : q ≤ 2048) : adapt b p ≤ adapt b q := by
  unfold adapt
  split <;> omega

theorem adapt_small (b : Bool) (small : p ≤ 2048) : adapt b p ≤ 2048 := by
  unfold adapt
  split <;> omega

/-- **Every list of bits is a monotone map.** -/
theorem drive_mono (bits : List Bool) (le : p ≤ q) (small : q ≤ 2048) :
    drive bits p ≤ drive bits q := by
  induction bits generalizing p q with
  | nil => exact le
  | cons b bits ih => exact ih (adapt_mono b le small) (adapt_small b small)

/-- **If the two ends meet, the start does not matter.** -/
theorem drive_meet (meet : drive bits 31 = drive bits 2017) (inside : Inside p) :
    drive bits p = drive bits 31 := by
  have low := drive_mono bits inside.1 (by have := inside.2;omega)
  have high := drive_mono bits inside.2 (by omega)
  omega

/-! ## How close the ends come -/

/-- One step takes at least 1/32 of the gap between two probabilities. -/
theorem adapt_gap (b : Bool) (le : p ≤ q) (small : q ≤ 2048) (gap : q-p ≤ g) :
    adapt b q-adapt b p ≤ adapt true g := by
  unfold adapt
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem drive_gap (bits : List Bool) (le : p ≤ q) (small : q ≤ 2048) (gap : q-p ≤ g)
    (cap : g ≤ 2048) :
    drive bits q-drive bits p ≤ drive (List.replicate bits.length true) g := by
  induction bits generalizing p q g with
  | nil => exact gap
  | cons b bits ih =>
    exact ih (adapt_mono b le small) (adapt_small b small) (adapt_gap b le small gap)
      (adapt_small true cap)

theorem drive_true_low (n : Nat) (low : p ≤ 31) : drive (List.replicate n true) p ≤ 31 := by
  induction n generalizing p with
  | zero => exact low
  | succ n ih =>
    refine ih ?_
    simp only [adapt,↓reduceIte]
    omega

/-- **After 148 bits at most 32 values are left**, whatever the bits are. -/
theorem drive_close (long : 148 ≤ bits.length) : drive bits 2017 ≤ drive bits 31+31 := by
  have gap := drive_gap bits (p := 31) (q := 2017) (g := 1986) (by omega) (by omega) (by omega)
    (by omega)
  have settle : drive (List.replicate 148 true) 1986 = 31 := by decide +kernel
  rw [show bits.length = 148+(bits.length-148) by omega,← List.replicate_append_replicate,
    drive_append,settle] at gap
  have := drive_true_low (bits.length-148) (Nat.le_refl 31)
  omega

/-- n times a one followed by a zero. -/
def flips (n : Nat) : List Bool := (List.replicate n [true,false]).flatten

/-- **The ends need not meet.** Alternating bits keep them 30 apart for ever. No bound on
    the length of a segment settles every context. -/
theorem flips_open (n : Nat) : drive (flips (n+65)) 31 = 1025 ∧
    drive (flips (n+65)) 2017 = 1055 := by
  have turn (n p : Nat) : drive (flips (n+1)) p = drive (flips n) (drive [true,false] p) := by
    rw [flips,List.replicate_succ,List.flatten_cons,drive_append]
    rfl
  have stay (n p : Nat) (fix : drive [true,false] p = p) : drive (flips n) p = p := by
    induction n with
    | zero => rfl
    | succ n ih => rw [turn,fix,ih]
  have both (m p : Nat) : drive (flips (n+m)) p = drive (flips n) (drive (flips m) p) := by
    rw [flips,Nat.add_comm,← List.replicate_append_replicate,List.flatten_append,drive_append]
    rfl
  have low : drive (flips 65) 31 = 1025 := by decide +kernel
  have high : drive (flips 65) 2017 = 1055 := by decide +kernel
  rw [both,both,low,high]
  exact ⟨stay n 1025 (by decide),stay n 1055 (by decide)⟩

/-! ## A table of constant size -/

/-- The effect of a long list of bits: its first 148 bits, the lowest value behind them,
    and what the rest makes of the 32 values from there on. -/
structure Table where
  front : List Bool
  base : Nat
  values : List Nat
  deriving Repr, DecidableEq

def tabulate (bits : List Bool) : Table :=
  let front := bits.take 148
  let base := drive front 31
  ⟨front,base,(List.range 32).map fun i => drive (bits.drop 148) (base+i)⟩

def Table.act (t : Table) (p : Nat) : Nat := t.values[drive t.front p-t.base]?.getD 0

/-- Append bits. Only the 32 values move. -/
def Table.extend (t : Table) (more : List Bool) : Table :=
  {t with values := t.values.map (drive more)}

/-- **A bounded summary.** One table answers for every start, however long the list is. -/
theorem table_act (long : 148 ≤ bits.length) (inside : Inside p) :
    (tabulate bits).act p = drive bits p ∧ (tabulate bits).front.length = 148 ∧
      (tabulate bits).values.length = 32 := by
  have front : (bits.take 148).length = 148 := by rw [List.length_take];omega
  refine ⟨?_,front,by simp [tabulate]⟩
  have low := drive_mono (bits.take 148) inside.1 (by have := inside.2;omega)
  have high := drive_mono (bits.take 148) inside.2 (by omega)
  have close := drive_close (bits := bits.take 148) (by omega)
  have lt : drive (bits.take 148) p-drive (bits.take 148) 31 < 32 := by omega
  rw [Table.act,tabulate]
  simp only [List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.getD_some]
  rw [show drive (bits.take 148) 31+(drive (bits.take 148) p-drive (bits.take 148) 31) =
    drive (bits.take 148) p by omega,← drive_append,List.take_append_drop]

theorem table_extend (long : 148 ≤ bits.length) :
    (tabulate bits).extend more = tabulate (bits++more) := by
  unfold Table.extend tabulate
  simp only [List.take_append_of_le_length long,List.drop_append_of_le_length long,
    List.map_map,Table.mk.injEq,true_and]
  refine List.map_congr_left fun i _ => ?_
  exact (drive_append ..).symm

/-! ## Effects of a segment on one context -/

/-- A probability that the model can reach. -/
abbrev Prob := {p : Nat // Inside p}

def fresh : Prob := ⟨1024,by decide⟩

def follow (bits : List Bool) (p : Prob) : Prob := ⟨drive bits p.1,drive_inside bits p.2⟩

/-- What a segment does to one context. Either the final value is known, or the bits are
    replayed when the start is known. -/
inductive Effect where
  | known (value : Prob)
  | replay (bits : List Bool)

namespace Effect

def act : Effect → Prob → Prob
  | known v, _ => v
  | replay bits, p => follow bits p

/-- The effect is known if the two ends of the range meet. -/
def ofBits (bits : List Bool) : Effect :=
  if drive bits 31 = drive bits 2017 then known (follow bits fresh) else replay bits

/-- The effect of two neighbouring segments. -/
def mul : Effect → Effect → Effect
  | _, known v => known v
  | known v, replay bits => known (follow bits v)
  | replay bits, replay more => ofBits (bits++more)

theorem act_bits (bits : List Bool) (p : Prob) : (ofBits bits).act p = follow bits p := by
  unfold ofBits
  split
  next meet =>
    refine Subtype.ext ?_
    exact (drive_meet meet fresh.2).trans (drive_meet meet p.2).symm
  next => rfl

theorem act_mul (a b : Effect) (p : Prob) : (mul a b).act p = b.act (a.act p) := by
  cases b with
  | known v => cases a <;> rfl
  | replay more =>
    cases a with
    | known v => rfl
    | replay bits =>
      rw [mul,act_bits]
      exact Subtype.ext (drive_append ..)

end Effect

/-! ## Segments -/

/-- The probabilities of all contexts as one machine with a state per context. The report
    is the probability in front of the event. -/
def model : Machine (C×Bool) C Prob Prob where
  kind := Prod.fst
  start := fresh
  step p e := follow [e.2] p
  report p _ := p

/-- The bits of one context. -/
def bitsOf (c : C) (seg : List (C×Bool)) : List Bool :=
  ((model.part c seg)).map Prod.snd

/-- The probabilities behind a segment. -/
def after (st : C → Prob) (seg : List (C×Bool)) : C → Prob := model.run st seg

/-- Every event of a segment with the probability in front of it. -/
def trail (st : C → Prob) (seg : List (C×Bool)) : List ((C×Bool)×Prob) := model.log st seg

/-- **A context sees its own bits only.** -/
theorem after_context (st : C → Prob) (seg : List (C×Bool)) (c : C) :
    after st seg c = follow (bitsOf c seg) (st c) := by
  rw [after,run_part,bitsOf]
  generalize model.part c seg = es
  generalize st c = p
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    rw [Machine.chain,List.foldl_cons]
    refine (ih _).trans ?_
    exact Subtype.ext rfl

abbrev Summary (C : Type) := C → Effect

/-- What a worker finds out about a segment without the probabilities in front of it. -/
def summarize (seg : List (C×Bool)) : Summary C := fun c => Effect.ofBits (bitsOf c seg)

namespace Summary

def mul (a b : Summary C) : Summary C := fun c => (a c).mul (b c)

def act (a : Summary C) (st : C → Prob) : C → Prob := fun c => (a c).act (st c)

omit [DecidableEq C] in
theorem act_mul (a b : Summary C) (st : C → Prob) : (mul a b).act st = b.act (a.act st) :=
  funext fun c => Effect.act_mul (a c) (b c) (st c)

end Summary

theorem act_summary (seg : List (C×Bool)) (st : C → Prob) :
    (summarize seg).act st = after st seg := by
  funext c
  rw [after_context]
  exact Effect.act_bits ..

/-! ## The scan and the encoder -/

/-- The probabilities in front of every segment in the serial run. -/
def serialStarts (st : C → Prob) (segs : List (List (C×Bool))) : List (C → Prob) :=
  states (fun seg st => after st seg) st segs

/-- **Every scan finds the serial probabilities.** The tree may be a chain, balanced or of
    any other shape. No segment needs the probabilities in front of it for its summary. -/
theorem scan_starts (t : Bracket (Summary C)) (segs : List (List (C×Bool)))
    (leaves : t.leaves = segs.map summarize) (st : C → Prob) :
    t.scan Summary.mul Summary.act st = serialStarts st segs := by
  rw [scan_states Summary.act_mul,leaves,serialStarts]
  clear leaves
  induction segs generalizing st with
  | nil => rfl
  | cons seg segs ih => rw [List.map_cons,states,states,act_summary,ih]

/-- The serial encoder. The coder starts afresh with every segment. The probabilities do
    not. -/
def serial (coder : List ((C×Bool)×Prob) → List B) (st : C → Prob) :
    List (List (C×Bool)) → List B
  | [] => []
  | seg::segs => coder (trail st seg)++serial coder (after st seg) segs

/-- Every segment encoded on its own from given probabilities. -/
def separate (coder : List ((C×Bool)×Prob) → List B) (starts : List (C → Prob))
    (segs : List (List (C×Bool))) : List B :=
  (List.zipWith (fun st seg => coder (trail st seg)) starts segs).flatten

/-- From the serial probabilities every segment gives its part of the serial bytes. `coder` is
    any function of the events of one segment and their probabilities. -/
theorem separate_serial (coder : List ((C×Bool)×Prob) → List B) (st : C → Prob)
    (segs : List (List (C×Bool))) :
    separate coder (serialStarts st segs) segs = serial coder st segs := by
  induction segs generalizing st with
  | nil => rfl
  | cons seg segs ih =>
    rw [serialStarts,states,serial,separate,List.zipWith_cons_cons,List.flatten_cons]
    exact congrArg _ (ih _)

/-- **The parallel encoder writes the serial bytes.** -/
theorem encode_scan (coder : List ((C×Bool)×Prob) → List B) (t : Bracket (Summary C))
    (segs : List (List (C×Bool))) (leaves : t.leaves = segs.map summarize) (st : C → Prob) :
    separate coder (t.scan Summary.mul Summary.act st) segs = serial coder st segs := by
  rw [scan_starts t segs leaves,separate_serial]

omit [DecidableEq C] in
/-- A state reset is an effect that is known everywhere. The scan needs nothing in front
    of it. -/
theorem reset_absorbs (a : Summary C) (v : C → Prob) :
    Summary.mul a (fun c => .known (v c)) = fun c => .known (v c) := by
  funext c
  unfold Summary.mul
  cases a c <;> rfl

end RCompress.Carried
