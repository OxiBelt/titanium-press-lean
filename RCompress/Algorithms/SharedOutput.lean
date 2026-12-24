import RCompress.Algorithms.Provenance
import RCompress.Core.PlaceBytes

/-!
Copies whose sources lie in one shared output.

A worker produces a group of its own. A source in front of the group may not exist
yet. The worker then keeps the absolute position of the byte. `solo` runs over any
alphabet, and what stands for a position in front of the group may depend on the
moment at which the worker asks. A frontier between finished and unfinished output
can therefore move while the worker runs. There is no window of fixed size.

Mapping the alphabet maps the output. This one fact covers the bytes, the positions
and the planes in which they are stored. When everything in front of a group is
finished, every position is replaced by its byte, each one on its own.

Distances are checked before any byte moves, so nothing fails here. The statements
are about lists. They make no claim about speed.
-/
namespace RCompress.LZ.Shared

variable {α β δ ε : Type}

/-- A run of literals, or a copy whose distance is written in the alphabet δ. -/
inductive Item (δ : Type) where
  | lits (data : Bytes)
  | copy (distance : δ) (length : Nat)
  deriving Repr, DecidableEq

namespace Item

def size : Item δ → Nat
  | lits xs => xs.length
  | copy _ n => n

def map (f : δ → ε) : Item δ → Item ε
  | lits xs => lits xs
  | copy d n => copy (f d) n

@[simp] theorem size_map (f : δ → ε) (i : Item δ) : (i.map f).size = i.size := by cases i <;> rfl

end Item

/-- The number of bytes that a list of items produces. The distances play no part. -/
def span (is : List (Item δ)) : Nat := (is.map Item.size).sum

@[simp] theorem span_nil : span ([] : List (Item δ)) = 0 := rfl

@[simp] theorem span_cons (i : Item δ) (is : List (Item δ)) : span (i::is) = i.size+span is := by
  simp [span]

@[simp] theorem span_append (is js : List (Item δ)) : span (is++js) = span is+span js := by
  simp [span]

@[simp] theorem span_map (f : δ → ε) (is : List (Item δ)) :
    span (is.map (Item.map f)) = span is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.map_cons,span_cons,span_cons,ih,Item.size_map]

/-! ## Execution by one worker -/

/-- The symbol d places in front of the next one. `own` is the output of the worker so
    far. `see i q` stands for position q in front of the group when the worker asks for
    it on behalf of its own symbol i. -/
def source (see : Nat → Nat → α) (start : Nat) (own : List α) (d : Nat) : Option α :=
  if d ≤ own.length then own[own.length-d]?
  else if d ≤ start+own.length then some (see own.length (start+own.length-d)) else none

/-- Copy n symbols, one at a time. -/
def draw (see : Nat → Nat → α) (start : Nat) (own : List α) (d : Nat) : Nat → List α
  | 0 => []
  | n+1 => match source see start own d with
    | none => []
    | some x => x :: draw see start (own++[x]) d n

/-- The output of a worker for a list of items. -/
def solo (lit : UInt8 → α) (see : Nat → Nat → α) (start : Nat) (own : List α) :
    List (Item Nat) → List α
  | [] => []
  | .lits xs::is => xs.map lit ++ solo lit see start (own++xs.map lit) is
  | .copy d n::is => draw see start own d n ++ solo lit see start (own++draw see start own d n) is

variable {lit : UInt8 → α} {see : Nat → Nat → α} {start d n : Nat} {own : List α}
  {is js : List (Item Nat)}

/-! ## Naturality -/

theorem source_map (φ : α → β) (own : List α) :
    source (fun i q => φ (see i q)) start (own.map φ) d = (source see start own d).map φ := by
  unfold source
  rw [List.length_map]
  split
  · rw [List.getElem?_map]
  · split <;> rfl

theorem draw_map (φ : α → β) (own : List α) (n : Nat) :
    draw (fun i q => φ (see i q)) start (own.map φ) d n = (draw see start own d n).map φ := by
  induction n generalizing own with
  | zero => rfl
  | succ n ih =>
    rw [draw,draw,source_map]
    cases source see start own d with
    | none => rfl
    | some x =>
      simp only [Option.map_some,List.map_cons]
      rw [← ih,List.map_append,List.map_singleton]

/-- **Naturality.** Mapping the alphabet maps the output of the worker. -/
theorem solo_map (φ : α → β) (own : List α) (is : List (Item Nat)) :
    solo (φ ∘ lit) (fun i q => φ (see i q)) start (own.map φ) is =
      (solo lit see start own is).map φ := by
  induction is generalizing own with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | lits xs =>
      have same : xs.map (φ ∘ lit) = (xs.map lit).map φ := by rw [List.map_map]
      rw [solo,solo,same,← List.map_append,ih,List.map_append]
    | copy d n => rw [solo,solo,draw_map,← List.map_append,ih,List.map_append]

theorem solo_append (own : List α) (is js : List (Item Nat)) :
    solo lit see start own (is++js) = solo lit see start own is ++
      solo lit see start (own++solo lit see start own is) js := by
  induction is generalizing own with
  | nil => simp [solo]
  | cons i is ih =>
    cases i <;> simp only [List.cons_append,solo,ih,List.append_assoc]

/-! ## Lengths -/

/-- Every distance stays inside the output in front of its copy. `pos` counts the bytes
    in front of the first item. -/
def Within : Nat → List (Item Nat) → Prop
  | _, [] => True
  | pos, .lits xs::is => Within (pos+xs.length) is
  | pos, .copy d n::is => (0 < d ∧ d ≤ pos) ∧ Within (pos+n) is

instance decideWithin : (pos : Nat) → (is : List (Item Nat)) → Decidable (Within pos is)
  | _, [] => .isTrue trivial
  | pos, .lits xs::is => decideWithin (pos+xs.length) is
  | pos, .copy d n::is => by
    have := decideWithin (pos+n) is
    unfold Within
    infer_instance

theorem within_append (pos : Nat) (is js : List (Item Nat)) :
    Within pos (is++js) ↔ Within pos is ∧ Within (pos+span is) js := by
  induction is generalizing pos with
  | nil => simp [Within]
  | cons i is ih =>
    cases i <;> simp only [List.cons_append,Within,ih,span_cons,Item.size,Nat.add_assoc,and_assoc]

theorem draw_length (own : List α) (n : Nat) (pos : 0 < d) (le : d ≤ start+own.length) :
    (draw see start own d n).length = n := by
  induction n generalizing own with
  | zero => rfl
  | succ n ih =>
    have some_ : ∃ x, source see start own d = some x := by
      unfold source
      split
      · exact ⟨_,List.getElem?_eq_getElem (by omega)⟩
      · exact ⟨_,rfl⟩
    obtain ⟨x,eq⟩ := some_
    rw [draw,eq]
    dsimp only
    rw [List.length_cons,ih _ (by simp;omega)]

/-- The length of the output is known before any symbol is. -/
theorem solo_length (ok : Within (start+own.length) is) :
    (solo lit see start own is).length = span is := by
  induction is generalizing own with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | lits xs =>
      have later : Within (start+(own++xs.map lit).length) is := by
        rw [List.length_append,List.length_map,← Nat.add_assoc]
        exact ok
      rw [solo,List.length_append,ih later,List.length_map,span_cons,Item.size]
    | copy d n =>
      have len := draw_length (see := see) own n ok.1.1 ok.1.2
      have later : Within (start+(own++draw see start own d n).length) is := by
        rw [List.length_append,len,← Nat.add_assoc]
        exact ok.2
      rw [solo,List.length_append,ih later,len,span_cons,Item.size]

/-! ## Serial execution -/

/-- Read one byte of finished output. -/
def byteAt (h : Bytes) (q : Nat) : UInt8 := h[q]?.getD 0

theorem byteAt_front {h : Bytes} {q : Nat} (a : Bytes) (lt : q < h.length) :
    byteAt (h++a) q = byteAt h q := by rw [byteAt,byteAt,List.getElem?_append_left lt]

/-- Execution behind the finished bytes h, all of which can be read. -/
def serial (h : Bytes) (is : List (Item Nat)) : Bytes := solo id (fun _ => byteAt h) h.length [] is

theorem source_shift (h a b : Bytes) (d : Nat) :
    source (fun _ => byteAt h) h.length (a++b) d =
      source (fun _ => byteAt (h++a)) (h++a).length b d := by
  unfold source
  simp only [List.length_append]
  by_cases one : d ≤ b.length
  · rw [ite_eq_left (show d ≤ a.length+b.length by omega),ite_eq_left one,
      List.getElem?_append_right (by omega)]
    congr 1
    omega
  · rw [ite_eq_right one]
    by_cases two : d ≤ a.length+b.length
    · rw [ite_eq_left two,ite_eq_left (show d ≤ h.length+a.length+b.length by omega),byteAt,
        List.getElem?_append_right (show h.length ≤ h.length+a.length+b.length-d by omega),
        List.getElem?_append_left (show a.length+b.length-d < a.length by omega),
        show h.length+a.length+b.length-d-h.length = a.length+b.length-d by omega,
        List.getElem?_eq_getElem (show a.length+b.length-d < a.length by omega)]
      rfl
    · rw [ite_eq_right two]
      by_cases three : d ≤ h.length+(a.length+b.length)
      · rw [ite_eq_left three,ite_eq_left (show d ≤ h.length+a.length+b.length by omega),
          byteAt_front a (by omega),Nat.add_assoc]
      · rw [ite_eq_right three,ite_eq_right (by omega)]

theorem draw_shift (h a b : Bytes) (d n : Nat) :
    draw (fun _ => byteAt h) h.length (a++b) d n =
      draw (fun _ => byteAt (h++a)) (h++a).length b d n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [draw,draw,source_shift]
    cases source (fun _ => byteAt (h++a)) (h++a).length b d with
    | none => rfl
    | some x =>
      dsimp only
      rw [List.append_assoc,ih]

/-- The border between finished and own bytes has no influence. -/
theorem solo_shift (h a b : Bytes) (is : List (Item Nat)) :
    solo id (fun _ => byteAt h) h.length (a++b) is =
      solo id (fun _ => byteAt (h++a)) (h++a).length b is := by
  induction is generalizing b with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | lits xs => rw [solo,solo,List.append_assoc,ih]
    | copy d n => rw [solo,solo,draw_shift,List.append_assoc,ih]

/-- Serial execution can stop and go on at any item. -/
theorem serial_append (h : Bytes) (is js : List (Item Nat)) :
    serial h (is++js) = serial h is ++ serial (h++serial h is) js := by
  rw [serial,solo_append,List.nil_append]
  have shift := solo_shift h (serial h is) [] js
  rw [List.append_nil] at shift
  exact congrArg _ shift

@[simp] theorem serial_nil (h : Bytes) : serial h [] = [] := rfl

theorem serial_length {h : Bytes} (ok : Within h.length is) : (serial h is).length = span is :=
  solo_length (by simpa using ok)

/-- Output further back than every distance has no influence. A group whose distances stay
    within h needs h and no older byte. -/
theorem serial_front (g h : Bytes) (ok : Within h.length is) : serial (g++h) is = serial h is := by
  have one (own : Bytes) {d : Nat} (le : d ≤ h.length+own.length) :
      source (fun _ => byteAt (g++h)) (g++h).length own d =
        source (fun _ => byteAt h) h.length own d := by
    unfold source
    simp only [List.length_append]
    split
    · rfl
    · rw [ite_eq_left (show d ≤ g.length+h.length+own.length by omega),byteAt,byteAt,
        List.getElem?_append_right (by omega)]
      congr 3
      omega
  have many (own : Bytes) {d : Nat} (le : d ≤ h.length+own.length) (n : Nat) :
      draw (fun _ => byteAt (g++h)) (g++h).length own d n =
        draw (fun _ => byteAt h) h.length own d n := by
    induction n generalizing own with
    | zero => rfl
    | succ n ih =>
      rw [draw,draw,one own le]
      cases source (fun _ => byteAt h) h.length own d with
      | none => rfl
      | some x =>
        dsimp only
        rw [ih (own++[x]) (by simp;omega)]
  have all (js : List (Item Nat)) (own : Bytes) (ok : Within (h.length+own.length) js) :
      solo id (fun _ => byteAt (g++h)) (g++h).length own js =
        solo id (fun _ => byteAt h) h.length own js := by
    induction js generalizing own with
    | nil => rfl
    | cons i js ih =>
      cases i with
      | lits xs =>
        rw [solo,solo,ih]
        rw [List.length_append,List.length_map,← Nat.add_assoc]
        exact ok
      | copy d n =>
        rw [solo,solo,many own ok.1.2 n,ih]
        rw [List.length_append,draw_length own n ok.1.1 ok.1.2,← Nat.add_assoc]
        exact ok.2
  exact all is [] (by simpa using ok)

/-! ## Agreement with the reference semantics -/

theorem draw_pull (h own : Bytes) (n : Nat) (le : d ≤ h.length+own.length) :
    draw (fun _ => byteAt h) h.length own d n = Provenance.pull (h++own) d n := by
  induction n generalizing own with
  | zero => rfl
  | succ n ih =>
    have same : source (fun _ => byteAt h) h.length own d = (h++own)[(h++own).length-d]? := by
      unfold source
      rw [List.length_append]
      split
      · rw [List.getElem?_append_right (by omega)]
        congr 1
        omega
      · rw [List.getElem?_append_left (by omega)]
        simp only [byteAt]
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
    rw [draw,Provenance.pull,same]
    cases (h++own)[(h++own).length-d]? with
    | none => rfl
    | some x =>
      dsimp only
      rw [ih _ (by simp;omega),List.append_assoc]

/-- The tokens of the reference semantics that an item stands for. -/
def tokens : List (Item Nat) → List Token
  | [] => []
  | .lits xs::is => xs.map .lit ++ tokens is
  | .copy d n::is => .copy d n::tokens is

/-- **An unbounded window.** Inside any limits that admit the copies, serial execution is
    the reference expansion. The window of the limits may exceed the whole output. -/
theorem serial_expands {p : Limits} {h : Bytes} (ok : Within h.length is)
    (admit : ∀ d n, Item.copy d n ∈ is → Range p d n) : Expands p h (tokens is) (serial h is) := by
  induction is generalizing h with
  | nil => exact .nil _
  | cons i is ih =>
    rw [show i::is = [i]++is from rfl,serial_append]
    have rest (d n : Nat) (mem : Item.copy d n ∈ is) : Range p d n :=
      admit d n (List.mem_cons_of_mem _ mem)
    cases i with
    | lits xs =>
      have one : serial h [.lits xs] = xs := by simp [serial,solo]
      rw [one]
      have later := ih (h := h++xs) (by rw [List.length_append];exact ok) rest
      have go (h ys zs : Bytes) (us : List Token) (run : Expands p (h++ys) us zs) :
          Expands p h (ys.map .lit ++ us) (ys++zs) := by
        induction ys generalizing h with
        | nil => simpa using run
        | cons y ys more =>
          exact .cons (first := [y]) (rest := ys++zs) rfl
            (more (h++[y]) (by simpa [List.append_assoc] using run))
      exact go h xs _ _ later
    | copy d n =>
      have pos := ok.1.1
      have le := ok.1.2
      have one : serial h [.copy d n] = scalar h d n := by
        simp only [serial,solo,List.append_nil]
        rw [draw_pull h [] n (by simpa using le),List.append_nil,
          Provenance.pull_scalar h n pos le]
      rw [one]
      have later := ih (h := h++scalar h d n)
        (by rw [List.length_append,scalar_length];exact ok.2) rest
      exact .cons ⟨admit d n List.mem_cons_self,scalar_length ..,scalar_spec pos le⟩ later

/-! ## Bytes and absolute positions -/

/-- A finished byte, or the position of a byte that was not finished when the worker asked.
    Positions count from the start of the output. A preset dictionary comes first. -/
inductive Mark where
  | byte (value : UInt8)
  | at (position : Nat)
  deriving Repr, DecidableEq

/-- The byte that a mark stands for when its position is finished. -/
def Mark.value (final : Nat → UInt8) : Mark → UInt8
  | .byte b => b
  | .at q => final q

/-- What the worker sees when it asks for position q on behalf of its symbol i. The
    frontier `f i` was sampled at that moment. Bytes below it are finished. -/
def glance (final : Nat → UInt8) (f : Nat → Nat) (i q : Nat) : Mark :=
  if q < f i then .byte (final q) else .at q

theorem glance_value (final : Nat → UInt8) (f : Nat → Nat) (i q : Nat) :
    (glance final f i q).value final = final q := by
  unfold glance
  split <;> rfl

/-- The private output of a worker. -/
def drafted (final : Nat → UInt8) (f : Nat → Nat) (start : Nat) (is : List (Item Nat)) :
    List Mark := solo .byte (glance final f) start [] is

/-- Replace every position by its byte. -/
def fill (final : Nat → UInt8) (s : List Mark) : Bytes := s.map (Mark.value final)

/-- **Private execution and the fill equal serial execution,** whatever the frontiers
    were. Every symbol may have its own frontier. -/
theorem fill_serial (h : Bytes) (f : Nat → Nat) (is : List (Item Nat)) :
    fill (byteAt h) (drafted (byteAt h) f h.length is) = serial h is := by
  have map := solo_map (lit := Mark.byte) (see := glance (byteAt h) f) (start := h.length)
    (Mark.value (byteAt h)) [] is
  simp only [glance_value] at map
  exact map.symm

/-- **Numbers for marks.** A worker may write numbers of any kind instead of marks. A table
    has to give every literal back, and for a number that stands for a position the byte
    there. Then it gives the serial output. The table may be filled after the worker has
    ended, and several workers may share this. -/
theorem numbers_serial {ν : Type} (h : Bytes) (table : ν → UInt8) (plain : UInt8 → ν)
    (see : Nat → Nat → ν) (literals : ∀ b, table (plain b) = b)
    (found : ∀ i q, table (see i q) = byteAt h q) (is : List (Item Nat)) :
    (solo plain see h.length [] is).map table = serial h is := by
  have map := solo_map (lit := plain) (see := see) (start := h.length) table [] is
  have same : table ∘ plain = id := funext literals
  simp only [found,same,List.map_nil] at map
  exact map.symm

/-- The private execution reads no byte at or behind its frontiers. It can run while the
    rest of the output does not exist. -/
theorem draft_early {early final : Nat → UInt8} {f : Nat → Nat}
    (agree : ∀ i, ∀ q < f i, early q = final q) :
    drafted early f start is = drafted final f start is := by
  have same : glance early f = glance final f := by
    funext i q
    unfold glance
    split
    next lt => rw [agree i q lt]
    next => rfl
  rw [drafted,same,drafted]

/-! ## Which positions a group refers to -/

theorem draw_all {P : α → Prop} (sees : ∀ i q, q < start → start ≤ q+d → P (see i q))
    (own : List α) (old : ∀ x ∈ own, P x) (n : Nat) : ∀ x ∈ draw see start own d n, P x := by
  induction n generalizing own with
  | zero => simp [draw]
  | succ n ih =>
    rw [draw]
    cases eq : source see start own d with
    | none => simp
    | some x =>
      have now : P x := by
        unfold source at eq
        split at eq
        · exact old x (List.mem_of_getElem? eq)
        · split at eq
          · cases eq
            exact sees _ _ (by omega) (by omega)
          · contradiction
      intro y mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact now
      · exact ih (own++[x]) (fun z inside => by
          rcases List.mem_append.mp inside with a | b
          · exact old z a
          · rwa [List.mem_singleton.mp b]) y later

/-- A property of the literals and of all positions within distance w holds for the whole
    private output. -/
theorem solo_all {P : α → Prop} {w : Nat} (plain : ∀ b, P (lit b))
    (sees : ∀ i q, q < start → start ≤ q+w → P (see i q))
    (near : ∀ d n, Item.copy d n ∈ is → d ≤ w) (own : List α) (old : ∀ x ∈ own, P x) :
    ∀ x ∈ solo lit see start own is, P x := by
  induction is generalizing own with
  | nil => simp [solo]
  | cons i is ih =>
    have rest (d n : Nat) (mem : Item.copy d n ∈ is) : d ≤ w :=
      near d n (List.mem_cons_of_mem _ mem)
    have both {a : List α} (new : ∀ x ∈ a, P x) :
        ∀ x ∈ a ++ solo lit see start (own++a) is, P x :=
      List.forall_mem_append.mpr
        ⟨new,ih rest (own++a) (List.forall_mem_append.mpr ⟨old,new⟩)⟩
    cases i with
    | lits xs =>
      refine both fun x mem => ?_
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
      exact plain b
    | copy d n =>
      have le := near d n List.mem_cons_self
      exact both (draw_all (fun i q lt reach => sees i q lt (by omega)) own old n)

/-- **A group refers to positions in front of it only,** at most w bytes back when no
    distance exceeds w, and to none that was below the frontier. -/
theorem draft_marks {final : Nat → UInt8} {f : Nat → Nat} {w q : Nat}
    (near : ∀ d n, Item.copy d n ∈ is → d ≤ w) (mem : Mark.at q ∈ drafted final f start is) :
    q < start ∧ start ≤ q+w ∧ ∃ i, f i ≤ q := by
  have all := solo_all (P := fun x => ∀ q, x = Mark.at q → q < start ∧ start ≤ q+w ∧ ∃ i, f i ≤ q)
    (lit := Mark.byte) (see := glance final f) (start := start) (is := is) (w := w)
    (fun b q eq => by contradiction) (fun i p lt reach q eq => by
      unfold glance at eq
      split at eq
      next => contradiction
      next high => cases eq;exact ⟨lt,reach,i,by omega⟩) near [] (by simp)
  exact all _ mem q rfl

/-- Some number bounds all distances of a list. -/
theorem copies_near (is : List (Item Nat)) : ∃ w, ∀ d n, Item.copy d n ∈ is → d ≤ w := by
  induction is with
  | nil => exact ⟨0,by simp⟩
  | cons i is ih =>
    obtain ⟨w,ok⟩ := ih
    cases i with
    | lits xs => exact ⟨w,fun d n mem => ok d n (by simpa using mem)⟩
    | copy e m =>
      refine ⟨max e w,fun d n mem => ?_⟩
      rcases List.mem_cons.mp mem with eq | later
      · cases eq
        exact Nat.le_max_left ..
      · exact Nat.le_trans (ok d n later) (Nat.le_max_right ..)

/-- Without a bound on the distances the first part remains. -/
theorem draft_front {final : Nat → UInt8} {f : Nat → Nat} {q : Nat}
    (mem : Mark.at q ∈ drafted final f start is) : q < start := by
  obtain ⟨w,near⟩ := copies_near is
  exact (draft_marks near mem).1

/-! ## Filling -/

/-- The fill needs the finished output in front of the group and nothing else. -/
theorem fill_front {final other : Nat → UInt8} {f : Nat → Nat} {view : Nat → UInt8}
    (agree : ∀ q < start, final q = other q) :
    fill final (drafted view f start is) = fill other (drafted view f start is) := by
  refine List.map_congr_left fun x mem => ?_
  cases x with
  | byte b => rfl
  | «at» q => exact agree q (draft_front mem)

/-- **Nothing to fill.** If the frontiers had reached the group, its symbols are the serial
    bytes. -/
theorem drafted_final (h : Bytes) (f : Nat → Nat) (is : List (Item Nat))
    (done : ∀ i, h.length ≤ f i) :
    drafted (byteAt h) f h.length is = (serial h is).map .byte := by
  rw [← fill_serial h f is,fill,List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun x mem => ?_)
  cases x with
  | byte b => rfl
  | «at» q =>
    obtain ⟨w,near⟩ := copies_near is
    obtain ⟨lt,_,i,le⟩ := draft_marks near mem
    have := done i
    omega

/-- **Many workers can fill one group.** Cut the private output into pieces of any size.
    Fill and write them in any order. The buffer ends as the filled group. -/
theorem fill_pieces {final : Nat → UInt8} {parts : List (List Mark)} {buf : Bytes}
    {jobs : List (Nat × Bytes)} (perm : jobs.Perm (Wire.starts 0 (parts.map (fill final))))
    (room : buf.length = parts.flatten.length) :
    Wire.placeAll buf jobs = fill final parts.flatten := by
  have whole : (parts.map (fill final)).flatten = fill final parts.flatten := by
    rw [fill,List.map_flatten]
    rfl
  rw [← whole]
  exact Wire.place_exact perm (by rw [whole,fill,List.length_map,room])

/-- Replace the positions of a chosen set of places. Known bytes stay. -/
def patch (final : Nat → UInt8) (chosen : Nat → Bool) (s : List Mark) : List Mark :=
  s.mapIdx fun i x => if chosen i then .byte (x.value final) else x

theorem patch_patch (final : Nat → UInt8) (a b : Nat → Bool) (s : List Mark) :
    patch final b (patch final a s) = patch final (fun i => a i || b i) s := by
  apply List.ext_getElem?
  intro i
  simp only [patch,List.getElem?_mapIdx,Option.map_map]
  cases s[i]? with
  | none => rfl
  | some x => by_cases ha : a i <;> by_cases hb : b i <;> simp [Function.comp,ha,hb,Mark.value]

/-- **Any sets of places in any order.** Rounds may overlap. When every place was chosen
    at least once, the symbols are the bytes of the filled group. -/
theorem patch_all (final : Nat → UInt8) (rounds : List (Nat → Bool)) (s : List Mark)
    (cover : ∀ i < s.length, ∃ a ∈ rounds, a i = true) :
    rounds.foldl (fun s a => patch final a s) s = (fill final s).map .byte := by
  have join (rounds : List (Nat → Bool)) (s : List Mark) :
      rounds.foldl (fun s a => patch final a s) s = patch final (fun i => rounds.any (· i)) s := by
    induction rounds generalizing s with
    | nil =>
      apply List.ext_getElem?
      intro i
      simp [patch]
    | cons a rounds ih => simp only [List.foldl_cons,ih,patch_patch,List.any_cons]
  rw [join]
  apply List.ext_getElem?
  intro i
  simp only [patch,List.getElem?_mapIdx,fill,List.getElem?_map]
  by_cases lt : i < s.length
  · obtain ⟨a,mem,on⟩ := cover i lt
    rw [List.getElem?_eq_getElem lt]
    have hit : rounds.any (· i) = true := List.any_eq_true.mpr ⟨a,mem,on⟩
    simp [hit]
  · rw [List.getElem?_eq_none (by omega)]
    rfl

/-! ## All groups -/

/-- The groups in order, each with the frontiers that its worker saw. A group is filled
    when the output in front of it is finished. -/
def commit (h : Bytes) : List ((Nat → Nat) × List (Item Nat)) → Bytes
  | [] => []
  | g::gs =>
    let a := fill (byteAt h) (drafted (byteAt h) g.1 h.length g.2)
    a ++ commit (h++a) gs

/-- **Execution in groups is serial execution.** The division into groups and all
    frontiers are arbitrary. -/
theorem commit_serial (h : Bytes) (gs : List ((Nat → Nat) × List (Item Nat))) :
    commit h gs = serial h (gs.flatMap (·.2)) := by
  induction gs generalizing h with
  | nil => rfl
  | cons g gs ih => rw [commit,fill_serial,ih,List.flatMap_cons,serial_append]

end RCompress.LZ.Shared
