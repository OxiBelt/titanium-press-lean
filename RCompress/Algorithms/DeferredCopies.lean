import RCompress.Algorithms.Provenance

/-!
Copies that wait for the window.

A worker executes the tokens of a segment without the bytes in front of it. A byte is
known if it is a literal or a copy of known bytes. A copy that touches an unknown byte
goes on a list, and its bytes stay open. Later, when the bytes in front of the segment
are there, the copies of the list run within the buffer.

`settle_right` is the general fact: a list of copies may run in every order in which
each copy finds its source bytes in place, and it may be a part of all copies. A copy
may read bytes that it has written itself, so it runs from its first to its last byte.
In the order of the places this always holds. `settle_draft` is the case of one segment
and `settle_segments` the case of one serial pass over all segments.

The tokens may come from any format. In Brotli the bytes of a dictionary word are
literals here. The statements are about lists of bytes. They make no claim about speed.
-/
namespace RCompress.LZ.Deferred
open Provenance

/-! ## Copies within a buffer -/

/-- A copy that waits: where its bytes go, how far back they come from, and how many
    they are. -/
structure Patch where
  place : Nat
  distance : Nat
  length : Nat
  deriving Repr, DecidableEq

def Patch.Covers (c : Patch) (i : Nat) : Prop := c.place ≤ i ∧ i < c.place+c.length

instance (c : Patch) (i : Nat) : Decidable (c.Covers i) := by
  unfold Patch.Covers
  infer_instance

/-- Copy n bytes within a buffer, one after the other. If the distance is shorter than
    the length, then the copy reads bytes that it has written itself. -/
def move (buf : Bytes) (place d : Nat) : Nat → Bytes
  | 0 => buf
  | n+1 => move (buf.set place (buf[place-d]?.getD 0)) (place+1) d n

def Patch.run (buf : Bytes) (c : Patch) : Bytes := move buf c.place c.distance c.length

/-- Run a list of waiting copies. -/
def settle (buf : Bytes) (cs : List Patch) : Bytes := cs.foldl Patch.run buf

/-- In the finished output every byte of the copy equals the byte at its distance. -/
structure Patch.Fits (full : Bytes) (c : Patch) : Prop where
  positive : 0 < c.distance
  inside : c.distance ≤ c.place
  room : c.place+c.length ≤ full.length
  same : ∀ i, i < c.length → full[c.place+i]? = full[c.place+i-c.distance]?

variable {full buf : Bytes} {place d n : Nat} {c : Patch} {cs ds : List Patch}

@[simp] theorem move_length : (move buf place d n).length = buf.length := by
  induction n generalizing buf place with
  | zero => rfl
  | succ n ih => rw [move,ih,List.length_set]

/-- A copy changes no byte outside its place. -/
theorem move_outside {j : Nat} (out : j < place ∨ place+n ≤ j) :
    (move buf place d n)[j]? = buf[j]? := by
  induction n generalizing buf place with
  | zero => rfl
  | succ n ih => rw [move,ih (by omega),List.getElem?_set_ne (by omega)]

/-- If the source bytes in front of its place are right, then a copy writes the right
    bytes, also when it overlaps itself. -/
theorem move_right (len : buf.length = full.length) (positive : 0 < d) (inside : d ≤ place)
    (room : place+n ≤ full.length)
    (same : ∀ i, i < n → full[place+i]? = full[place+i-d]?)
    (source : ∀ i, i < n → place+i-d < place → buf[place+i-d]? = full[place+i-d]?)
    {j : Nat} (low : place ≤ j) (high : j < place+n) :
    (move buf place d n)[j]? = full[j]? := by
  induction n generalizing buf place with
  | zero => omega
  | succ n ih =>
    have first : buf[place-d]?.getD 0 = full[place]'(by omega) := by
      have a := source 0 (by omega) (by omega)
      have b := same 0 (by omega)
      rw [Nat.add_zero] at a b
      rw [a,← b,List.getElem?_eq_getElem (by omega),Option.getD_some]
    rw [move,first]
    by_cases here : j = place
    · subst here
      rw [move_outside (by omega),List.getElem?_set_self (by omega),
        List.getElem?_eq_getElem (by omega)]
    · refine ih (by rw [List.length_set,len]) (by omega) (by omega) ?_ ?_ (by omega) (by omega)
      · intro i lt
        have := same (i+1) (by omega)
        rwa [show place+(i+1) = place+1+i by omega] at this
      · intro i lt front
        by_cases own : place+1+i-d = place
        · rw [own,List.getElem?_set_self (by omega),List.getElem?_eq_getElem (by omega)]
        · rw [List.getElem?_set_ne (by omega)]
          have := source (i+1) (by omega) (by omega)
          rwa [show place+(i+1) = place+1+i by omega] at this

@[simp] theorem settle_nil : settle buf [] = buf := rfl

@[simp] theorem settle_cons : settle buf (c::cs) = settle (c.run buf) cs := rfl

theorem settle_append : settle buf (cs++ds) = settle (settle buf cs) ds :=
  List.foldl_append ..

@[simp] theorem settle_length : (settle buf cs).length = buf.length := by
  induction cs generalizing buf with
  | nil => rfl
  | cons c cs ih => rw [settle_cons,ih,Patch.run,move_length]

theorem settle_outside {j : Nat} (out : ∀ c ∈ cs, ¬c.Covers j) :
    (settle buf cs)[j]? = buf[j]? := by
  induction cs generalizing buf with
  | nil => rfl
  | cons c cs ih =>
    rw [List.forall_mem_cons] at out
    have := out.1
    unfold Patch.Covers at this
    rw [settle_cons,ih out.2,Patch.run,move_outside (by omega)]

/-! ## Schedules -/

/-- Every copy finds its source bytes right: they were right before, an earlier copy of
    the list has written them, or it writes them itself. -/
def Ready (right : Nat → Prop) : List Patch → Prop
  | [] => True
  | c::cs => (∀ i, i < c.length → right (c.place+i-c.distance) ∨
      c.place ≤ c.place+i-c.distance) ∧ Ready (fun j => right j ∨ c.Covers j) cs

theorem Ready.mono {a b : Nat → Prop} (le : ∀ j, a j → b j) (ready : Ready a cs) :
    Ready b cs := by
  induction cs generalizing a b with
  | nil => trivial
  | cons c cs ih =>
    exact ⟨fun i lt => (ready.1 i lt).imp_left (le _),ih (fun j => Or.imp_left (le j)) ready.2⟩

/-- **Any order that respects the sources.** The bytes that were right stay right, and
    every byte that a copy of the list covers becomes right. -/
theorem settle_right {right : Nat → Prop} (len : buf.length = full.length)
    (fits : ∀ c ∈ cs, c.Fits full) (ready : Ready right cs)
    (start : ∀ j, right j → buf[j]? = full[j]?) {j : Nat}
    (at_ : right j ∨ ∃ c ∈ cs, c.Covers j) : (settle buf cs)[j]? = full[j]? := by
  induction cs generalizing buf right with
  | nil => exact start j (at_.resolve_right (by simp))
  | cons c cs ih =>
    rw [List.forall_mem_cons] at fits
    have wrote (j : Nat) (new : right j ∨ c.Covers j) : (c.run buf)[j]? = full[j]? := by
      by_cases own : c.Covers j
      · refine move_right len fits.1.positive fits.1.inside fits.1.room fits.1.same ?_ own.1 own.2
        intro i lt front
        exact start _ ((ready.1 i lt).resolve_right (by omega))
      · have := own
        unfold Patch.Covers at this
        rw [Patch.run,move_outside (by omega)]
        exact start j (new.resolve_right own)
    rw [settle_cons]
    refine ih (by rw [Patch.run,move_length,len]) fits.2 ready.2 wrote ?_
    rcases at_ with old | ⟨x,mem,cover⟩
    · exact .inl (.inl old)
    · rcases List.mem_cons.mp mem with rfl | later
      · exact .inl (.inr cover)
      · exact .inr ⟨x,later,cover⟩

/-- Copies in the order of their places, one behind the other. -/
def Ordered (cs : List Patch) : Prop := cs.Pairwise fun a b => a.place+a.length ≤ b.place

/-- In the order of the places every source is ready. -/
theorem ordered_ready {right : Nat → Prop} (ordered : Ordered cs)
    (fits : ∀ c ∈ cs, c.Fits full)
    (start : ∀ j, j < full.length → (∀ c ∈ cs, ¬c.Covers j) → right j) : Ready right cs := by
  induction cs generalizing right with
  | nil => trivial
  | cons c cs ih =>
    rw [Ordered,List.pairwise_cons] at ordered
    rw [List.forall_mem_cons] at fits
    have := fits.1.positive
    have := fits.1.room
    refine ⟨fun i lt => ?_,ih ordered.2 fits.2 fun j small free => ?_⟩
    · by_cases own : c.place ≤ c.place+i-c.distance
      · exact .inr own
      · refine .inl (start _ (by omega)
          (List.forall_mem_cons.mpr ⟨fun x => own x.1,fun x mem y => ?_⟩))
        have := ordered.1 x mem
        have := y.1
        omega
    · by_cases own : c.Covers j
      · exact .inr own
      · exact .inl (start j small (List.forall_mem_cons.mpr ⟨own,free⟩))

/-- **The list in order.** On a buffer whose other bytes are in place, the waiting copies
    give the finished output. -/
theorem settle_ordered (len : buf.length = full.length) (ordered : Ordered cs)
    (fits : ∀ c ∈ cs, c.Fits full)
    (start : ∀ j, (∀ c ∈ cs, ¬c.Covers j) → buf[j]? = full[j]?) : settle buf cs = full := by
  apply List.ext_getElem?
  intro j
  refine settle_right (right := fun j => ∀ c ∈ cs, ¬c.Covers j) len fits
    (ordered_ready ordered fits fun _ _ free => free) start ?_
  by_cases free : ∀ c ∈ cs, ¬c.Covers j
  · exact .inl free
  · simp only [Classical.not_forall,Classical.not_not] at free
    obtain ⟨c,mem,cover⟩ := free
    exact .inr ⟨c,mem,cover⟩

/-! ## A segment without its window -/

/-- A byte of the segment, or `none` while it waits. -/
abbrev Cell := Option UInt8

/-- A copy touches an unknown byte if it reaches before the segment or reads a byte that
    waits. -/
def touches (cells : List Cell) (d n : Nat) : Bool :=
  decide (cells.length < d) || (pull cells d n).any Option.isNone

/-- What a worker does with a segment before it has the window. The rule says which copies
    wait. The worker writes all other bytes and keeps the waiting copies in a list. Places
    count from the start of the segment. -/
def draft (rule : List Cell → Nat → Nat → Bool) (cells : List Cell) :
    List Token → List Cell × List Patch
  | [] => (cells,[])
  | .lit b :: ts => draft rule (cells++[some b]) ts
  | .copy d n :: ts =>
    if rule cells d n then
      let (out,cs) := draft rule (cells++List.replicate n none) ts
      (out,⟨cells.length,d,n⟩::cs)
    else draft rule (cells++pull cells d n) ts

/-- No copy that touches an unknown byte passes. A rule may let more copies wait. -/
def Careful (rule : List Cell → Nat → Nat → Bool) : Prop :=
  ∀ cells d n, touches cells d n = true → rule cells d n = true

theorem careful_touches : Careful touches := fun _ _ _ yes => yes

/-- The cells that are known are the bytes of the output. -/
structure Shows (cells : List Cell) (a : Bytes) : Prop where
  size : cells.length = a.length
  known : ∀ (i : Nat) (b : UInt8), cells[i]? = some (some b) → a[i]? = some b

def Patch.shift (k : Nat) (c : Patch) : Patch := {c with place := k+c.place}

variable {cells : List Cell} {a b h out : Bytes} {p : Limits} {ts : List Token}
  {rule : List Cell → Nat → Nat → Bool}

theorem Shows.bytes (ok : Shows cells a) (b : Bytes) : Shows (cells++b.map some) (a++b) := by
  refine ⟨by simp [ok.size],fun i x got => ?_⟩
  by_cases old : i < cells.length
  · rw [List.getElem?_append_left old] at got
    rw [List.getElem?_append_left (ok.size ▸ old)]
    exact ok.known i x got
  · rw [List.getElem?_append_right (by omega),List.getElem?_map] at got
    rw [List.getElem?_append_right (ok.size ▸ (by omega)),← ok.size]
    simpa using got

theorem Shows.waits (ok : Shows cells a) (b : Bytes) :
    Shows (cells++List.replicate b.length none) (a++b) := by
  refine ⟨by simp [ok.size],fun i x got => ?_⟩
  by_cases old : i < cells.length
  · rw [List.getElem?_append_left old] at got
    rw [List.getElem?_append_left (ok.size ▸ old)]
    exact ok.known i x got
  · rw [List.getElem?_append_right (by omega),List.getElem?_replicate] at got
    split at got <;> simp at got

/-- A copy of known cells gives known cells with the right bytes. -/
theorem pull_known (ok : Shows cells a) (h : Bytes) (positive : 0 < d) (inside : d ≤ cells.length)
    (clear : (pull cells d n).any Option.isNone = false) :
    pull cells d n = (scalar (h++a) d n).map some := by
  induction n generalizing cells a with
  | zero => rfl
  | succ n ih =>
    have lt : cells.length-d < cells.length := by omega
    rw [pull,List.getElem?_eq_getElem lt] at clear ⊢
    simp only [List.any_cons,Bool.or_eq_false_iff] at clear
    cases cell : cells[cells.length-d] with
    | none => rw [cell] at clear; simp at clear
    | some x =>
      have byte := ok.known _ x (by rw [List.getElem?_eq_getElem lt,cell])
      have source : (h++a)[(h++a).length-d]? = some x := by
        rw [List.length_append,List.getElem?_append_right (by rw [← ok.size];omega),← byte]
        congr 1
        rw [← ok.size]
        omega
      rw [cell] at clear
      have next := ih (ok.bytes [x]) (by simp;omega) clear.2
      rw [List.map_singleton,← List.append_assoc] at next
      simp only [scalar,source,Option.getD_some,List.map_cons]
      rw [next]

theorem Shows.pull (ok : Shows cells a) (h : Bytes) (copy : Copy (h++a) d b)
    (positive : 0 < d) (inside : d ≤ cells.length)
    (clear : (pull cells d b.length).any Option.isNone = false) :
    cells++pull cells d b.length = cells++b.map some := by
  rw [pull_known ok h positive inside clear,← copy.unique]

/-- What the draft of a segment guarantees: the known cells are right, the waiting copies
    are copies of the finished output in the order of their places, and every other cell
    that they do not cover is known. -/
theorem draft_spec (careful : Careful rule) (shows_ : Shows cells a)
    (run : Expands p (h++a) ts b) :
    Shows (draft rule cells ts).1 (a++b) ∧
    (∀ c ∈ (draft rule cells ts).2,
      a.length ≤ c.place ∧ (c.shift h.length).Fits (h++(a++b))) ∧
    Ordered (draft rule cells ts).2 ∧
    ∀ i, (draft rule cells ts).1[i]? = some none →
      cells[i]? = some none ∨ ∃ c ∈ (draft rule cells ts).2, c.Covers i := by
  induction ts generalizing cells a b with
  | nil =>
    rw [expands_nil] at run
    subst run
    rw [List.append_nil]
    exact ⟨shows_,by simp [draft],.nil,fun i none_ => .inl none_⟩
  | cons t ts ih =>
    obtain ⟨first,rest,step,later,rfl⟩ := expands_cons.mp run
    rw [List.append_assoc] at later
    rw [← List.append_assoc a first rest]
    cases t with
    | lit x =>
      cases (step : first = [x])
      obtain ⟨h1,h2,h3,h4⟩ := ih (shows_.bytes [x]) later
      refine ⟨h1,fun c mem => ⟨?_,(h2 c mem).2⟩,h3,fun i none_ => (h4 i none_).imp_left ?_⟩
      · have := (h2 c mem).1
        rw [List.length_append] at this
        omega
      · intro got
        by_cases old : i < cells.length
        · rwa [List.getElem?_append_left old] at got
        · rw [List.getElem?_append_right (by omega),List.map_singleton,
            List.getElem?_singleton] at got
          split at got <;> simp at got
    | copy d n =>
      obtain ⟨_,size,copy⟩ := (step : Range p d n ∧ first.length = n ∧ Copy (h++a) d first)
      subst size
      unfold draft
      cases wait : rule cells d first.length with
      | true =>
        obtain ⟨h1,h2,h3,h4⟩ := ih (shows_.waits first) later
        simp only [↓reduceIte]
        refine ⟨h1,List.forall_mem_cons.mpr ⟨⟨by rw [shows_.size];exact Nat.le_refl _,?_⟩,
          fun c mem => ⟨?_,(h2 c mem).2⟩⟩,List.pairwise_cons.mpr ⟨fun c mem => ?_,h3⟩,?_⟩
        · obtain ⟨positive,inside,same⟩ := copy
          rw [List.length_append] at inside
          refine ⟨positive,?_,?_,?_⟩
          · simp only [Patch.shift]
            rw [shows_.size]
            exact inside
          · simp only [Patch.shift,List.length_append]
            rw [shows_.size]
            omega
          · intro i lt
            simp only [Patch.shift] at lt ⊢
            have full : h++(a++first++rest) = (h++a++first)++rest := by
              simp only [List.append_assoc]
            have source := same i lt
            have to : ((h++a++first)++rest)[h.length+a.length+i]? = first[i]? := by
              rw [List.getElem?_append_left (by simp only [List.length_append];omega),
                List.getElem?_append_right (by simp only [List.length_append];omega)]
              congr 1
              simp only [List.length_append]
              omega
            have from_ : ((h++a++first)++rest)[h.length+a.length+i-d]? =
                (h++a++first)[(h++a).length-d+i]? := by
              rw [List.getElem?_append_left (by simp only [List.length_append];omega)]
              congr 1
              simp only [List.length_append]
              omega
            rw [full,shows_.size,to,from_,source]
        · have := (h2 c mem).1
          rw [List.length_append] at this
          omega
        · have := (h2 c mem).1
          rw [List.length_append] at this
          rw [shows_.size]
          exact this
        · intro i none_
          rcases h4 i none_ with old | ⟨c,mem,cover⟩
          · by_cases front : i < cells.length
            · rw [List.getElem?_append_left front] at old
              exact .inl old
            · refine .inr ⟨_,List.mem_cons_self,by simp only;omega,?_⟩
              have inside := (List.getElem?_eq_some_iff.mp old).1
              rw [List.length_append,List.length_replicate] at inside
              exact inside
          · exact .inr ⟨c,List.mem_cons_of_mem _ mem,cover⟩
      | false =>
        have clear : touches cells d first.length = false := by
          cases eq : touches cells d first.length with
          | false => rfl
          | true => rw [careful _ _ _ eq] at wait; contradiction
        simp only [touches,Bool.or_eq_false_iff,decide_eq_false_iff_not,Nat.not_lt] at clear
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [shows_.pull h copy copy.1 clear.1 clear.2]
        obtain ⟨h1,h2,h3,h4⟩ := ih (shows_.bytes first) later
        refine ⟨h1,fun c mem => ⟨?_,(h2 c mem).2⟩,h3,fun i none_ => (h4 i none_).imp_left ?_⟩
        · have := (h2 c mem).1
          rw [List.length_append] at this
          omega
        · intro got
          by_cases old : i < cells.length
          · rwa [List.getElem?_append_left old] at got
          · rw [List.getElem?_append_right (by omega),List.getElem?_map] at got
            simp at got

/-! ## The waiting copies behind the window -/

theorem Patch.Fits.append (ok : c.Fits full) (more : Bytes) : c.Fits (full++more) := by
  have room := ok.room
  refine ⟨ok.positive,ok.inside,by rw [List.length_append];omega,fun i lt => ?_⟩
  rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  exact ok.same i lt

/-- The waiting copies of a segment, placed behind the bytes in front of it, are copies
    of the finished output in the order of their places. -/
theorem draft_fits (careful : Careful rule) (run : Expands p h ts out) :
    Ordered ((draft rule [] ts).2.map (Patch.shift h.length)) ∧
      ∀ c ∈ (draft rule [] ts).2.map (Patch.shift h.length), c.Fits (h++out) := by
  obtain ⟨_,fits,ordered,_⟩ := draft_spec (cells := []) (a := []) careful
    ⟨rfl,by simp⟩ (by simpa using run)
  constructor
  · refine List.pairwise_map.mpr (ordered.imp fun {a b} le => ?_)
    simp only [Patch.shift]
    omega
  · intro c mem
    obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
    exact (fits x at_).2

/-- A buffer with the bytes in front and the known cells is right wherever no copy waits. -/
theorem draft_open (careful : Careful rule) (run : Expands p h ts out)
    (front : ∀ i, i < h.length → buf[i]? = h[i]?)
    (known : ∀ (i : Nat) (b : UInt8), (draft rule [] ts).1[i]? = some (some b) →
      buf[h.length+i]? = some b) {j : Nat} (small : j < (h++out).length)
    (free : ∀ c ∈ (draft rule [] ts).2.map (Patch.shift h.length), ¬c.Covers j) :
    buf[j]? = (h++out)[j]? := by
  obtain ⟨shown,_,_,waits⟩ := draft_spec (cells := []) (a := []) careful
    ⟨rfl,by simp⟩ (by simpa using run)
  rw [List.nil_append] at shown
  by_cases low : j < h.length
  · rw [front j low,List.getElem?_append_left low]
  · obtain ⟨i,rfl⟩ : ∃ i, j = h.length+i := ⟨j-h.length,by omega⟩
    have inside : i < (draft rule [] ts).1.length := by
      rw [List.length_append] at small
      rw [shown.size]
      omega
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    cases cell : (draft rule [] ts).1[i] with
    | some b =>
      have at_ : (draft rule [] ts).1[i]? = some (some b) := by
        rw [List.getElem?_eq_getElem inside,cell]
      rw [known i b at_,shown.known i b at_]
    | none =>
      have at_ : (draft rule [] ts).1[i]? = some none := by
        rw [List.getElem?_eq_getElem inside,cell]
      rcases waits i at_ with old | ⟨c,mem,cover⟩
      · simp at old
      · refine absurd ?_ (free _ (List.mem_map_of_mem mem))
        have := cover.1
        have := cover.2
        unfold Patch.Covers Patch.shift
        dsimp only
        omega

/-- One segment within a longer buffer. The bytes in front of the segment are right, and
    so are its known cells. Then its waiting copies make the whole segment right, and
    they change nothing behind it. -/
theorem settle_segment (careful : Careful rule) (run : Expands p h ts out) {more : Bytes}
    (len : buf.length = (h++out++more).length)
    (front : ∀ i, i < h.length → buf[i]? = h[i]?)
    (known : ∀ (i : Nat) (b : UInt8), (draft rule [] ts).1[i]? = some (some b) →
      buf[h.length+i]? = some b) :
    let done := settle buf ((draft rule [] ts).2.map (Patch.shift h.length))
    (∀ j, j < h.length+out.length → done[j]? = (h++out)[j]?) ∧
    ∀ j, h.length+out.length ≤ j → done[j]? = buf[j]? := by
  obtain ⟨ordered,fits⟩ := draft_fits careful run
  constructor
  · intro j lt
    let right := fun j => j < (h++out).length ∧
      ∀ c ∈ (draft rule [] ts).2.map (Patch.shift h.length), ¬c.Covers j
    have ready : Ready right ((draft rule [] ts).2.map (Patch.shift h.length)) :=
      ordered_ready ordered fits fun j small free => ⟨small,free⟩
    have start (j : Nat) (ok : right j) : buf[j]? = (h++out++more)[j]? := by
      rw [List.getElem?_append_left ok.1]
      exact draft_open careful run front known ok.1 ok.2
    have small : j < (h++out).length := by rw [List.length_append];exact lt
    rw [settle_right len (fun c mem => (fits c mem).append more) ready start (j := j) ?_,
      List.getElem?_append_left small]
    by_cases free : ∀ c ∈ (draft rule [] ts).2.map (Patch.shift h.length), ¬c.Covers j
    · exact .inl ⟨small,free⟩
    · simp only [Classical.not_forall,Classical.not_not] at free
      obtain ⟨c,mem,cover⟩ := free
      exact .inr ⟨c,mem,cover⟩
  · intro j le
    apply settle_outside
    intro c mem cover
    have := (fits c mem).room
    rw [List.length_append] at this
    have := cover.2
    omega

/-- **Waiting copies are exact.** A worker executes a segment without the window. Later a
    buffer holds the bytes in front of the segment and the known bytes of the segment.
    The places of the waiting bytes may hold anything. Running the waiting copies in
    their order gives the serial output, whatever overlaps. -/
theorem settle_draft (careful : Careful rule) (run : Expands p h ts out)
    (len : buf.length = h.length+out.length)
    (front : ∀ i, i < h.length → buf[i]? = h[i]?)
    (known : ∀ (i : Nat) (b : UInt8), (draft rule [] ts).1[i]? = some (some b) →
      buf[h.length+i]? = some b) :
    settle buf ((draft rule [] ts).2.map (Patch.shift h.length)) = h++out := by
  obtain ⟨inside,_⟩ := settle_segment careful run (more := []) (by simpa using len) front known
  apply List.ext_getElem?
  intro j
  by_cases small : j < h.length+out.length
  · exact inside j small
  · rw [List.getElem?_eq_none (by rw [settle_length];omega),
      List.getElem?_eq_none (by rw [List.length_append];omega)]

/-- The cells of a draft and its history give a buffer. Waiting bytes are zero here. -/
def fresh (h : Bytes) (cells : List Cell) : Bytes := h ++ cells.map (·.getD 0)

/-- Finish a drafted segment behind a window. -/
def finish (rule : List Cell → Nat → Nat → Bool) (w : Bytes) (ts : List Token) : Bytes :=
  let (cells,cs) := draft rule [] ts
  (settle (fresh w cells) (cs.map (Patch.shift w.length))).drop w.length

theorem draft_length (careful : Careful rule) (run : Expands p h ts out) :
    (draft rule [] ts).1.length = out.length := by
  have spec := draft_spec (cells := []) (a := []) careful ⟨rfl,by simp⟩ (by simpa using run)
  simpa using spec.1.size

theorem finish_exact (careful : Careful rule) (run : Expands p h ts out) :
    finish rule h ts = out := by
  have done := settle_draft careful run (buf := fresh h (draft rule [] ts).1)
    (by simp [fresh,draft_length careful run])
    (fun i lt => by rw [fresh,List.getElem?_append_left lt])
    (fun i b cell => by
      rw [fresh,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
        List.getElem?_map,cell]
      rfl)
  simp only [finish,done]
  simp

theorem expands_retain {w : Nat} (le : p.window ≤ w) (run : Expands p h ts out) :
    Expands p (retain w h) ts out := by
  rw [← replay_iff] at run ⊢
  by_cases long : w ≤ h.length
  · rw [← run]
    conv => rhs;rw [← List.take_append_drop (h.length-w) h]
    exact (replay_front _ (retain w h) (by rw [retain_length];omega)).symm
  · rwa [retain,show h.length-w = 0 by omega,List.drop_zero]

/-- The last window of the bytes in front is enough. -/
theorem finish_retain {w : Nat} (careful : Careful rule) (le : p.window ≤ w)
    (run : Expands p h ts out) : finish rule (retain w h) ts = out :=
  finish_exact careful (expands_retain le run)

/-! ## All segments in order -/

/-- The cells of all segments, one behind the other. -/
def cellsOf (rule : List Cell → Nat → Nat → Bool) (tss : List (List Token)) : List Cell :=
  (tss.map fun ts => (draft rule [] ts).1).flatten

/-- The waiting copies of all segments with their places in the whole output. -/
def listsOf (rule : List Cell → Nat → Nat → Bool) : Nat → List (List Token) → List Patch
  | _, [] => []
  | base, ts::tss => (draft rule [] ts).2.map (Patch.shift base) ++
      listsOf rule (base+(draft rule [] ts).1.length) tss

/-- **One serial pass over the waiting copies of all segments.** All workers write their
    known bytes at the same time. Then one worker runs the waiting copies, segment by
    segment. The buffer ends as the serial output. -/
theorem settle_segments (careful : Careful rule) {tss : List (List Token)}
    (run : Expands p h tss.flatten out) (len : buf.length = h.length+out.length)
    (front : ∀ i, i < h.length → buf[i]? = h[i]?)
    (known : ∀ (i : Nat) (b : UInt8), (cellsOf rule tss)[i]? = some (some b) →
      buf[h.length+i]? = some b) :
    settle buf (listsOf rule h.length tss) = h++out := by
  induction tss generalizing h out buf with
  | nil =>
    rw [List.flatten_nil,expands_nil] at run
    subst run
    apply List.ext_getElem?
    intro j
    rw [List.append_nil]
    by_cases small : j < h.length
    · exact front j small
    · rw [List.getElem?_eq_none (by simp [listsOf,len];omega),List.getElem?_eq_none (by omega)]
  | cons ts tss ih =>
    rw [List.flatten_cons,← replay_iff,replay_append] at run
    obtain ⟨a,b,first,rest,rfl⟩ := run
    rw [replay_iff] at first rest
    have size := draft_length careful first
    have cells : cellsOf rule (ts::tss) = (draft rule [] ts).1 ++ cellsOf rule tss := by
      simp [cellsOf]
    rw [cells] at known
    obtain ⟨inside,outside⟩ := settle_segment careful first (more := b)
      (by simpa [Nat.add_assoc] using len) front fun i x cell =>
        known i x (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp cell).1])
    rw [listsOf,settle_append,size,← List.length_append,ih rest]
    · rw [List.append_assoc]
    · rw [settle_length,len]
      simp only [List.length_append]
      omega
    · intro i lt
      exact inside i (by simpa using lt)
    · intro i x cell
      rw [List.length_append,outside _ (by omega),Nat.add_assoc]
      refine known (a.length+i) x ?_
      rw [List.getElem?_append_right (by omega),size,Nat.add_sub_cancel_left]
      exact cell

/-! ## How many bytes wait -/

/-- The waiting copies write exactly the unknown bytes, each of them once. Their number is
    the share of the output that a second pass has to replay. -/
theorem waits_total (careful : Careful rule) (cells : List Cell) (ts : List Token) :
    cells.countP Option.isNone + ((draft rule cells ts).2.map Patch.length).sum =
      (draft rule cells ts).1.countP Option.isNone := by
  induction ts generalizing cells with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | lit x =>
      have := ih (cells++[some x])
      simpa [draft] using this
    | copy d n =>
      unfold draft
      cases wait : rule cells d n with
      | true =>
        have := ih (cells++List.replicate n none)
        simp only [List.countP_append,List.countP_replicate,Option.isNone_none,↓reduceIte]
          at this
        simp only [↓reduceIte,List.map_cons,List.sum_cons]
        omega
      | false =>
        have clear : (pull cells d n).any Option.isNone = false := by
          cases eq : (pull cells d n).any Option.isNone with
          | false => rfl
          | true =>
            rw [careful cells d n (by rw [touches,eq,Bool.or_true])] at wait
            contradiction
        have none_ : (pull cells d n).countP Option.isNone = 0 := by
          rw [List.countP_eq_zero]
          intro x mem yes
          rw [List.any_eq_false] at clear
          exact clear x mem yes
        have := ih (cells++pull cells d n)
        rw [List.countP_append,none_] at this
        simpa using this

end RCompress.LZ.Deferred
