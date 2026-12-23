import RCompress.Algorithms.CarriedModel

/-!
Effects of bounded size for carried probabilities.

Recorded bits describe what a segment does to a context, but their number grows with the
segment, and the ends of the range need not meet. This module keeps at most 147 bits, or
the first 148 bits and a table of 32 values. The form is closed under the combination of
neighbouring segments. A scan with these effects finds the serial probabilities as well.
One step of the scan therefore does a bounded amount of work per context, however long
the segments are. The module makes no claim about speed.
-/
namespace RCompress.Carried
open TreeScan

variable {C : Type} [DecidableEq C] {bits more : List Bool} {p : Nat}

/-- The entry for a value behind the recorded bits. -/
def Table.last (t : Table) (v : Nat) : Nat := t.values[v-t.base]?.getD 0

theorem Table.act_last (t : Table) (p : Nat) : t.act p = t.last (drive t.front p) := rfl

/-- Apply a map to the values of a table. -/
def Table.andThen (t : Table) (f : Nat → Nat) : Table := {t with values := t.values.map f}

/-- The effect of a list of bits in bounded space. -/
inductive Compact where
  | brief (bits : List Bool)
  | table (t : Table)
  deriving Repr, DecidableEq

namespace Compact

def act : Compact → Nat → Nat
  | brief bits, p => drive bits p
  | table t, p => t.act p

/-- Recorded bits and values. -/
def size : Compact → Nat
  | brief bits => bits.length
  | table t => t.front.length+t.values.length

def ofBits (bits : List Bool) : Compact :=
  if bits.length < 148 then brief bits else table (tabulate bits)

/-- The effect of two neighbouring segments. At most 32 values are moved. -/
def mul : Compact → Compact → Compact
  | brief bits, brief more => ofBits (bits++more)
  | table t, brief more => table (t.andThen (drive more))
  | brief bits, table u => table ((tabulate (bits++u.front)).andThen u.last)
  | table t, table u => table (t.andThen u.act)

/-- The effect stands for a list of bits. -/
def Holds : Compact → List Bool → Prop
  | brief own, bits => own = bits ∧ bits.length < 148
  | table t, bits => t.front.length = 148 ∧ t.values.length = 32 ∧
      t.base = drive t.front 31 ∧ ∀ p, Inside p → t.act p = drive bits p

theorem holds_act {c : Compact} (holds : c.Holds bits) (inside : Inside p) :
    c.act p = drive bits p := by
  cases c with
  | brief own => rw [act,holds.1]
  | table t => exact holds.2.2.2 p inside

/-- **Bounded size.** At most 148 recorded bits and 32 values, for any number of bits. -/
theorem holds_size {c : Compact} (holds : c.Holds bits) : c.size ≤ 148+32 := by
  cases c with
  | brief own =>
    obtain ⟨rfl,short⟩ := holds
    simp only [size]
    omega
  | table t =>
    obtain ⟨front,values,_⟩ := holds
    simp only [size]
    omega

theorem holds_table (long : 148 ≤ bits.length) : (table (tabulate bits)).Holds bits := by
  have sizes := table_act (p := 1024) long (by decide)
  exact ⟨sizes.2.1,sizes.2.2,rfl,fun p inside => (table_act long inside).1⟩

theorem holds_bits (bits : List Bool) : (ofBits bits).Holds bits := by
  unfold ofBits
  split
  next short => exact ⟨rfl,short⟩
  next long => exact holds_table (Nat.le_of_not_lt long)

/-- A map behind a table is a map of its values. -/
theorem holds_then {t : Table} {f : Nat → Nat} (holds : (table t).Holds bits)
    (then_ : ∀ p, Inside p → f (drive bits p) = drive (bits++more) p) :
    (table (t.andThen f)).Holds (bits++more) := by
  obtain ⟨front,values,base,same⟩ := holds
  refine ⟨front,by simp [Table.andThen,values],base,fun p inside => ?_⟩
  rw [← then_ p inside,← same p inside]
  have low := drive_mono t.front inside.1 (by have := inside.2;omega)
  have high := drive_mono t.front inside.2 (by omega)
  have close := drive_close (bits := t.front) (by omega)
  have lt : drive t.front p-t.base < t.values.length := by omega
  rw [Table.act,Table.act,Table.andThen]
  simp only [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some]

/-- **The bounded form is closed under combination.** -/
theorem holds_mul {a b : Compact} (left : a.Holds bits) (right : b.Holds more) :
    (mul a b).Holds (bits++more) := by
  cases a with
  | brief own =>
    obtain ⟨rfl,_⟩ := left
    cases b with
    | brief own =>
      obtain ⟨rfl,_⟩ := right
      exact holds_bits _
    | table u =>
      obtain ⟨front,values,base,same⟩ := right
      have start := holds_table (bits := own++u.front) (by rw [List.length_append];omega)
      obtain ⟨h1,h2,h3,h4⟩ := start
      refine ⟨h1,by simp [Table.andThen,h2],h3,fun p inside => ?_⟩
      have lt : drive (tabulate (own++u.front)).front p-(tabulate (own++u.front)).base <
          (tabulate (own++u.front)).values.length := by
        have low := drive_mono (tabulate (own++u.front)).front inside.1
          (by have := inside.2;omega)
        have high := drive_mono (tabulate (own++u.front)).front inside.2 (by omega)
        have close := drive_close (bits := (tabulate (own++u.front)).front) (by omega)
        omega
      have reach := h4 p inside
      rw [Table.act] at reach ⊢
      rw [List.getElem?_eq_getElem lt,Option.getD_some] at reach
      simp only [Table.andThen,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,
        Option.getD_some]
      rw [reach,drive_append,← Table.act_last,same _ (drive_inside own inside),drive_append]
  | table t =>
    cases b with
    | brief own =>
      obtain ⟨rfl,_⟩ := right
      exact holds_then left fun p _ => (drive_append ..).symm
    | table u =>
      refine holds_then left fun p inside => ?_
      rw [right.2.2.2 _ (drive_inside bits inside),drive_append]

end Compact

/-- An effect together with the fact that it stands for some bits. The bits are not part of
    the data. -/
def Sealed := {c : Compact // ∃ bits, c.Holds bits}

namespace Sealed

def ofBits (bits : List Bool) : Sealed := ⟨.ofBits bits,bits,Compact.holds_bits bits⟩

def act (a : Sealed) (p : Prob) : Prob := ⟨a.1.act p.1,by
  obtain ⟨bits,holds⟩ := a.2
  rw [Compact.holds_act holds p.2]
  exact drive_inside bits p.2⟩

def mul (a b : Sealed) : Sealed := ⟨a.1.mul b.1,by
  obtain ⟨x,left⟩ := a.2
  obtain ⟨y,right⟩ := b.2
  exact ⟨x++y,Compact.holds_mul left right⟩⟩

theorem act_mul (a b : Sealed) (p : Prob) : (mul a b).act p = b.act (a.act p) := by
  obtain ⟨x,left⟩ := a.2
  obtain ⟨y,right⟩ := b.2
  refine Subtype.ext ?_
  change (a.1.mul b.1).act p.1 = b.1.act (a.1.act p.1)
  rw [Compact.holds_act (Compact.holds_mul left right) p.2,Compact.holds_act left p.2,
    Compact.holds_act right (drive_inside x p.2),drive_append]

theorem act_bits (bits : List Bool) (p : Prob) : (ofBits bits).act p = follow bits p :=
  Subtype.ext (Compact.holds_act (Compact.holds_bits bits) p.2)

/-- Every effect fits into 180 entries, at every node of a scan. -/
theorem size_le (a : Sealed) : a.1.size ≤ 180 := by
  obtain ⟨_,holds⟩ := a.2
  exact Compact.holds_size holds

end Sealed

/-- What a worker finds out about a segment, in bounded space per context. -/
def condense (seg : List (C×Bool)) : C → Sealed := fun c => .ofBits (bitsOf c seg)

/-- **A scan with bounded effects finds the serial probabilities.** Its tree may have any
    shape. The work of a step does not grow with the segments. -/
theorem bounded_scan (t : Bracket (C → Sealed)) (segs : List (List (C×Bool)))
    (leaves : t.leaves = segs.map condense) (st : C → Prob) :
    t.scan (fun a b c => (a c).mul (b c)) (fun a st c => (a c).act (st c)) st =
      serialStarts st segs := by
  rw [scan_states fun a b st => funext fun c => Sealed.act_mul (a c) (b c) (st c),leaves,
    serialStarts]
  clear leaves
  induction segs generalizing st with
  | nil => rfl
  | cons seg segs ih =>
    have one : (fun c => (condense seg c).act (st c)) = after st seg := by
      funext c
      rw [after_context,condense,Sealed.act_bits]
    rw [List.map_cons,states,states,ih,one]

/-- The parallel encoder with bounded effects writes the serial bytes. -/
theorem encode_bounded {B : Type} (coder : List ((C×Bool)×Prob) → List B)
    (t : Bracket (C → Sealed)) (segs : List (List (C×Bool)))
    (leaves : t.leaves = segs.map condense) (st : C → Prob) :
    separate coder (t.scan (fun a b c => (a c).mul (b c)) (fun a st c => (a c).act (st c)) st)
      segs = serial coder st segs := by
  rw [bounded_scan t segs leaves,separate_serial]

end RCompress.Carried
