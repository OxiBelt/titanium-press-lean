import RCompress.Formats.Brotli.Distance

/-!
Distance codes behind an unknown ring.

A short distance code refers to one of the last four distances. A worker that
starts in the middle of a stream does not know them. It can still read a segment
if every short code of the segment refers to a distance that the segment has
recorded itself. Then its distances are those of the serial reader, whatever the
ring in front was. If a code refers to an unknown entry, then its distance is
open: two rings in front lead to two distances.

The ring behind a segment is known where the segment has recorded distances. The
other entries are the newest entries of the ring in front, so a chain of segments
needs one small step for each segment to find all rings.

An entry is not recorded for the code 0 and not for a dictionary word. Whether a
distance names a dictionary word depends on how far a copy can reach at its
place, which each use states here. `ReadAhead` derives it from the position.
-/
namespace RCompress.Brotli

/-- The last four distances, of which some may be unknown. -/
structure Partial where
  last : Option Nat := none
  second : Option Nat := none
  third : Option Nat := none
  fourth : Option Nat := none
  deriving DecidableEq, Repr, BEq

namespace Partial

/-- A ring of which everything is known. -/
def known (r : Recent) : Partial := ⟨some r.last,some r.second,some r.third,some r.fourth⟩

/-- The known entries, and those of another ring where nothing is known. -/
def fill (q : Partial) (r : Recent) : Recent :=
  ⟨q.last.getD r.last,q.second.getD r.second,q.third.getD r.third,q.fourth.getD r.fourth⟩

/-- A real ring has every entry that is known. -/
def Agrees (q : Partial) (r : Recent) : Prop := q.fill r = r

instance (q : Partial) (r : Recent) : Decidable (q.Agrees r) :=
  inferInstanceAs (Decidable (q.fill r = r))

/-- Whether the entry that a code refers to is known. Codes from 16 on name their
    distance themselves. -/
def sees (q : Partial) (code : Nat) : Bool :=
  match code with
  | 0 => q.last.isSome
  | 1 => q.second.isSome
  | 2 => q.third.isSome
  | 3 => q.fourth.isSome
  | k => if k < 10 then q.last.isSome else if k < 16 then q.second.isSome else true

/-- The distance of a code, if the entry that it refers to is known. -/
def resolve (p : Distances) (q : Partial) (code extra : Nat) : Option Nat :=
  if q.sees code then some (p.resolve (q.fill {}) code extra) else none

def record (q : Partial) (code distance : Nat) : Partial :=
  if code = 0 then q else ⟨some distance,q.last,q.second,q.third⟩

variable {q : Partial} {r : Recent} {p : Distances} {code extra d : Nat}

theorem agrees_iff : q.Agrees r ↔
    (∀ x, q.last = some x → r.last = x) ∧ (∀ x, q.second = some x → r.second = x) ∧
    (∀ x, q.third = some x → r.third = x) ∧ (∀ x, q.fourth = some x → r.fourth = x) := by
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨w,x,y,z⟩ := r
  simp only [Agrees,fill,Recent.mk.injEq]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [eq_comm]

/-- Nothing known agrees with every ring. -/
@[simp] theorem agrees_unknown (r : Recent) : ({} : Partial).Agrees r := rfl

@[simp] theorem agrees_known (r s : Recent) : (known r).Agrees s ↔ r = s := Iff.rfl

theorem agrees_self (r : Recent) : (known r).Agrees r := rfl

/-- Two rings that agree on what a code refers to give it the same distance. -/
theorem short_fill (agree : q.Agrees r) (ok : q.sees code) (s : Recent) :
    p.resolve (q.fill s) code extra = p.resolve r code extra := by
  obtain ⟨a,b,c,d⟩ := q
  obtain ⟨w,x,y,z⟩ := r
  simp only [Agrees,fill,Recent.mk.injEq] at agree
  obtain ⟨h1,h2,h3,h4⟩ := agree
  unfold sees at ok
  simp only [Distances.resolve]
  split
  next small =>
    unfold Recent.short
    split at ok
    · obtain ⟨_,rfl⟩ := Option.isSome_iff_exists.mp ok; exact h1
    · obtain ⟨_,rfl⟩ := Option.isSome_iff_exists.mp ok; exact h2
    · obtain ⟨_,rfl⟩ := Option.isSome_iff_exists.mp ok; exact h3
    · obtain ⟨_,rfl⟩ := Option.isSome_iff_exists.mp ok; exact h4
    · split at ok
      next near =>
        obtain ⟨_,rfl⟩ := Option.isSome_iff_exists.mp ok
        have : _ = w := h1
        simp only [fill,near,↓reduceIte,Option.getD_some] at this ⊢
        rw [this]
      next near =>
        obtain ⟨_,rfl⟩ := Option.isSome_iff_exists.mp ok
        have : _ = x := h2
        simp only [fill,near,↓reduceIte,Option.getD_some] at this ⊢
        rw [this]
  next => rfl

theorem resolve_agrees (agree : q.Agrees r) (ok : q.resolve p code extra = some d) :
    p.resolve r code extra = d := by
  unfold resolve at ok
  split at ok
  next sees => cases ok; exact (short_fill agree sees _).symm
  next => contradiction

@[simp] theorem sees_known (r : Recent) (code : Nat) : (known r).sees code = true := by
  unfold sees known
  split <;> simp

theorem resolve_known (r : Recent) :
    (known r).resolve p code extra = some (p.resolve r code extra) := by
  rw [resolve,ite_eq_left (sees_known ..)]
  rfl

theorem record_agrees (agree : q.Agrees r) :
    (q.record code d).Agrees (r.record code d) := by
  unfold record Recent.record
  split
  · exact agree
  · simp only [Agrees,fill,Recent.mk.injEq] at agree ⊢
    exact ⟨rfl,(Recent.mk.inj agree).1,(Recent.mk.inj agree).2.1,(Recent.mk.inj agree).2.2.1⟩

theorem record_known (r : Recent) :
    (known r).record code d = known (r.record code d) := by
  unfold record Recent.record
  split <;> rfl

/-! ## A list of distance codes -/

/-- One distance of a segment: its code, its extra bits, and how far a copy can
    reach at this place. A longer distance names a dictionary word. -/
structure Use where
  code : Nat
  extra : Nat
  reach : Nat
  deriving DecidableEq, Repr

end Partial

open Partial (Use)

/-- The serial reader: all distances and the ring behind them. A distance of zero
    is not allowed. -/
def Recent.run (p : Distances) (r : Recent) : List Use → Option (List Nat × Recent)
  | [] => some ([],r)
  | u::us =>
    let d := p.resolve r u.code u.extra
    if d = 0 then none else
      (Recent.run p (if d ≤ u.reach then r.record u.code d else r) us).map
        fun (ds,s) => (d::ds,s)

namespace Partial

/-- The same with unknown entries. It stops where a code refers to one. -/
def run (p : Distances) (q : Partial) : List Use → Option (List Nat × Partial)
  | [] => some ([],q)
  | u::us => do
    let d ← q.resolve p u.code u.extra
    if d = 0 then none else
      (run p (if d ≤ u.reach then q.record u.code d else q) us).map
        fun (ds,s) => (d::ds,s)

variable {q s : Partial} {r t : Recent} {p : Distances} {us : List Use} {ds : List Nat} {u : Use}

theorem run_cons : q.run p (u::us) = some (ds,s) ↔
    ∃ d es, q.resolve p u.code u.extra = some d ∧ d ≠ 0 ∧ ds = d::es ∧
      (if d ≤ u.reach then q.record u.code d else q).run p us = some (es,s) := by
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨d,got,more⟩
    split at more
    next => contradiction
    next pos =>
      obtain ⟨⟨es,_⟩,rest,eq⟩ := Option.map_eq_some_iff.mp more
      cases eq
      exact ⟨d,es,got,pos,rfl,rest⟩
  · rintro ⟨d,es,got,pos,rfl,rest⟩
    exact ⟨d,got,by rw [ite_eq_right pos,rest];rfl⟩

theorem serial_cons : r.run p (u::us) = some (ds,t) ↔
    ∃ es, p.resolve r u.code u.extra ≠ 0 ∧ ds = p.resolve r u.code u.extra :: es ∧
      (if p.resolve r u.code u.extra ≤ u.reach
        then r.record u.code (p.resolve r u.code u.extra) else r).run p us = some (es,t) := by
  simp only [Recent.run]
  constructor
  · intro more
    split at more
    next => contradiction
    next pos =>
      obtain ⟨⟨es,_⟩,rest,eq⟩ := Option.map_eq_some_iff.mp more
      cases eq
      exact ⟨es,pos,rfl,rest⟩
  · rintro ⟨es,pos,rfl,rest⟩
    rw [ite_eq_right pos,rest]
    rfl

/-- **Codes that refer to known entries only.** The distances are those of the
    serial reader for every ring in front that agrees with what is known, and the
    ring behind agrees with what is known there. -/
theorem run_agrees (agree : q.Agrees r) (ok : q.run p us = some (ds,s)) :
    ∃ t, r.run p us = some (ds,t) ∧ s.Agrees t := by
  induction us generalizing q r ds with
  | nil => cases ok; exact ⟨r,rfl,agree⟩
  | cons u us ih =>
    obtain ⟨d,es,got,pos,rfl,rest⟩ := run_cons.mp ok
    have same := resolve_agrees agree got
    have next : (if d ≤ u.reach then q.record u.code d else q).Agrees
        (if d ≤ u.reach then r.record u.code d else r) := by
      split
      · exact record_agrees agree
      · exact agree
    obtain ⟨t,later,behind⟩ := ih next rest
    exact ⟨t,serial_cons.mpr ⟨es,by rwa [same],by rw [same],by rwa [same]⟩,behind⟩

/-- With a known ring this is the serial reader, failures included. -/
theorem run_known (r : Recent) :
    (known r).run p us = (r.run p us).map fun (ds,t) => (ds,known t) := by
  induction us generalizing r with
  | nil => rfl
  | cons u us ih =>
    simp only [run,Recent.run,resolve_known,Option.bind_eq_bind,Option.bind_some]
    split
    · rfl
    · have move : (if p.resolve r u.code u.extra ≤ u.reach
          then (known r).record u.code (p.resolve r u.code u.extra) else known r) =
          known (if p.resolve r u.code u.extra ≤ u.reach
            then r.record u.code (p.resolve r u.code u.extra) else r) := by
        split
        · exact record_known r
        · rfl
      rw [move,ih,Option.map_map,Option.map_map]
      rfl

/-! ## The ring behind a segment -/

/-- The known entries are the newest ones. This holds behind every segment. -/
def Front (q : Partial) : Prop :=
  (q.second.isSome → q.last.isSome) ∧ (q.third.isSome → q.second.isSome) ∧
    (q.fourth.isSome → q.third.isSome)

/-- The entries that a segment has recorded, and behind them the newest entries of
    the ring in front of it. -/
def over (q : Partial) (r : Recent) : Recent :=
  match q.last,q.second,q.third,q.fourth with
  | none,_,_,_ => r
  | some a,none,_,_ => ⟨a,r.last,r.second,r.third⟩
  | some a,some b,none,_ => ⟨a,b,r.last,r.second⟩
  | some a,some b,some c,none => ⟨a,b,c,r.last⟩
  | some a,some b,some c,some d => ⟨a,b,c,d⟩

theorem front_unknown : ({} : Partial).Front := by simp [Front]

theorem front_known (r : Recent) : (known r).Front := by simp [Front,known]

@[simp] theorem over_known (r s : Recent) : (known r).over s = r := rfl

theorem over_agrees (front : q.Front) (r : Recent) : q.Agrees (q.over r) := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Front,Agrees,over,fill]

theorem record_front (front : q.Front) (code d : Nat) : (q.record code d).Front := by
  unfold record
  split
  · exact front
  · exact ⟨fun _ => rfl,front.1,front.2.1⟩

theorem record_over (front : q.Front) (r : Recent) (code d : Nat) :
    (q.over r).record code d = (q.record code d).over r := by
  obtain ⟨a,b,c,e⟩ := q
  unfold record Recent.record
  split
  · rfl
  · cases a <;> cases b <;> cases c <;> cases e <;> simp_all [Front,over]

/-- **The exact ring behind.** A segment that was read behind an unknown ring gives
    the serial distances and the serial ring for every ring in front. -/
theorem run_over (front : q.Front) (ok : q.run p us = some (ds,s)) (r : Recent) :
    (q.over r).run p us = some (ds,s.over r) ∧ s.Front := by
  induction us generalizing q ds with
  | nil => cases ok; exact ⟨rfl,front⟩
  | cons u us ih =>
    obtain ⟨d,es,got,pos,rfl,rest⟩ := run_cons.mp ok
    have same := resolve_agrees (over_agrees front r) got
    have move : (if d ≤ u.reach then (q.over r).record u.code d else q.over r) =
        (if d ≤ u.reach then q.record u.code d else q).over r := by
      split
      · exact record_over front r _ _
      · rfl
    have next : (if d ≤ u.reach then q.record u.code d else q).Front := by
      split
      · exact record_front front _ _
      · exact front
    obtain ⟨later,behind⟩ := ih next rest
    exact ⟨serial_cons.mpr ⟨es,by rwa [same],by rw [same],by rwa [same,move]⟩,behind⟩

/-! ## An unknown entry leaves the distance open -/

theorem fill_agrees (q : Partial) (r : Recent) : q.Agrees (q.fill r) := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem record_back {code d : Nat} (agree : (q.record code d).Agrees t) :
    ∃ r, q.Agrees r ∧ r.record code d = t := by
  unfold record at agree
  split at agree
  next zero => exact ⟨t,agree,by rw [Recent.record,ite_eq_left zero]⟩
  next some_ =>
    obtain ⟨h1,h2,h3,h4⟩ := agrees_iff.mp agree
    refine ⟨⟨t.second,t.third,t.fourth,q.fourth.getD 0⟩,agrees_iff.mpr ⟨h2,h3,h4,?_⟩,?_⟩
    · intro x known
      simp [known]
    · rw [Recent.record,ite_eq_right some_,← h1 d rfl]

/-- Every ring that agrees behind a segment belongs to some ring in front of it. -/
theorem run_back (ok : q.run p us = some (ds,s)) (agree : s.Agrees t) :
    ∃ r, q.Agrees r ∧ r.run p us = some (ds,t) := by
  induction us generalizing q ds with
  | nil => cases ok; exact ⟨t,agree,rfl⟩
  | cons u us ih =>
    obtain ⟨d,es,got,pos,rfl,rest⟩ := run_cons.mp ok
    obtain ⟨m,next,later⟩ := ih rest
    obtain ⟨r,front,move⟩ : ∃ r, q.Agrees r ∧
        (if d ≤ u.reach then r.record u.code d else r) = m := by
      split at next
      next near =>
        obtain ⟨r,front,eq⟩ := record_back next
        exact ⟨r,front,by rw [ite_eq_left near,eq]⟩
      next far => exact ⟨m,next,ite_eq_right far⟩
    have same := resolve_agrees front got
    exact ⟨r,front,serial_cons.mpr ⟨es,by rwa [same],by rw [same],by rwa [same,move]⟩⟩

theorem serial_append (vs : List Use) : r.run p (us++vs) = (r.run p us).bind fun (ds,s) =>
    (s.run p vs).map fun (es,t) => (ds++es,t) := by
  induction us generalizing r with
  | nil => simp [Recent.run]
  | cons u us ih =>
    simp only [List.cons_append,Recent.run]
    split
    · rfl
    · rw [ih]
      cases Recent.run p _ us with
      | none => rfl
      | some x =>
        simp only [Option.map_some,Option.bind_some]
        cases Recent.run p x.2 vs <;> rfl

/-- A code that refers to an unknown entry has two distances. -/
theorem short_open {code extra : Nat} (blind : q.sees code = false) :
    ∃ a b, q.Agrees a ∧ q.Agrees b ∧ p.resolve a code extra ≠ 0 ∧
      p.resolve b code extra ≠ 0 ∧ p.resolve a code extra ≠ p.resolve b code extra := by
  refine ⟨q.fill ⟨10,10,10,10⟩,q.fill ⟨20,20,20,20⟩,fill_agrees ..,fill_agrees ..,?_⟩
  have small : code < 16 := by
    unfold sees at blind
    split at blind <;> grind
  obtain ⟨a,b,c,d⟩ := q
  simp only [Distances.resolve,small,↓reduceIte,Recent.short,fill]
  unfold sees at blind
  split at blind
  · cases a <;> simp_all
  · cases b <;> simp_all
  · cases c <;> simp_all
  · cases d <;> simp_all
  · split at blind
    next near =>
      cases a with
      | some => contradiction
      | none => simp only [near,↓reduceIte,Option.getD_none]; grind
    next far =>
      cases b with
      | some => contradiction
      | none => simp only [far,↓reduceIte,Option.getD_none]; grind

/-- **The condition cannot be dropped.** If the next code of a segment refers to an
    unknown entry, then two rings in front give the same distances before it and
    different ones for it. -/
theorem run_open (ok : q.run p us = some (ds,s)) (blind : s.sees u.code = false) :
    ∃ r₁ r₂ a b, q.Agrees r₁ ∧ q.Agrees r₂ ∧ a ≠ b ∧
      (r₁.run p (us++[u])).map Prod.fst = some (ds++[a]) ∧
      (r₂.run p (us++[u])).map Prod.fst = some (ds++[b]) := by
  obtain ⟨m,n,agree,agree',pos,pos',differ⟩ :=
    short_open (p := p) (code := u.code) (extra := u.extra) blind
  obtain ⟨r₁,front,run⟩ := run_back ok agree
  obtain ⟨r₂,front',run'⟩ := run_back ok agree'
  exact ⟨r₁,r₂,_,_,front,front',differ,by simp [serial_append,run,Recent.run,pos],
    by simp [serial_append,run',Recent.run,pos']⟩

end Partial
end RCompress.Brotli
