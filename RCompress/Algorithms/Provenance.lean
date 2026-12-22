import RCompress.Reference.Stream

/-!
Expansion of a token list whose history is not known yet.

Copies move symbols and never look at them. `replay` therefore runs over any
alphabet, and mapping the history and the literals through a function maps the
output through the same function. The alphabet `Sym n` has the 256 bytes and one
reference for every position of an unknown window of n bytes. A worker that
starts in the middle of a stream replays its tokens over this alphabet. Its
result determines the output for every history: the bytes, and whether some
distance reaches before the history.

A symbol fits in two bytes. Both halves are ordinary byte expansions of the same
copies, so a byte decoder can run them side by side. The statements are about
lists. They make no claim about speed.
-/
namespace RCompress.LZ.Provenance

variable {α β : Type} {p : Limits} {n d l k : Nat} {t : Token} {ts us : List Token}

/-- Copy `l` symbols from distance `d`, one at a time. It stops early only if
    the distance reaches before the history. -/
def pull (h : List α) (d : Nat) : Nat → List α
  | 0 => []
  | l+1 => match h[h.length-d]? with
    | none => []
    | some x => x :: pull (h++[x]) d l

/-- One token over an arbitrary alphabet. `lit` says how a literal appears in it. -/
def emit (p : Limits) (lit : UInt8 → α) (h : List α) : Token → Option (List α)
  | .lit b => some [lit b]
  | .copy d l => if Range p d l ∧ 0 < d ∧ d ≤ h.length then some (pull h d l) else none

/-- Token replay over an arbitrary alphabet. -/
def replay (p : Limits) (lit : UInt8 → α) (h : List α) : List Token → Option (List α)
  | [] => some []
  | t::ts => do
    let a ← emit p lit h t
    let b ← replay p lit (h++a) ts
    return a++b

variable {lit : UInt8 → α} {g h a b s : List α}

theorem replay_cons : replay p lit h (t::ts) = some s ↔
    ∃ a b, emit p lit h t = some a ∧ replay p lit (h++a) ts = some b ∧ s = a++b := by
  simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,b,ha,hb,rfl⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩

theorem replay_append : replay p lit h (ts++us) = some s ↔
    ∃ a b, replay p lit h ts = some a ∧ replay p lit (h++a) us = some b ∧ s = a++b := by
  induction ts generalizing h s with
  | nil => simp [replay]
  | cons t ts ih =>
    rw [List.cons_append,replay_cons]
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨a,b,ha,hb,rfl⟩ := ih.mp hy
      exact ⟨x++a,b,replay_cons.mpr ⟨_,_,hx,ha,rfl⟩,by rwa [← List.append_assoc],
        (List.append_assoc ..).symm⟩
    · rintro ⟨_,b,ha,hb,rfl⟩
      obtain ⟨x,y,hx,hy,rfl⟩ := replay_cons.mp ha
      exact ⟨x,y++b,hx,ih.mpr ⟨_,_,hy,by rwa [List.append_assoc],rfl⟩,List.append_assoc ..⟩

/-! ## Agreement with the byte semantics -/

theorem pull_scalar (h : Bytes) (l : Nat) (pos : 0 < d) (le : d ≤ h.length) :
    pull h d l = scalar h d l := by
  induction l generalizing h with
  | zero => rfl
  | succ l ih =>
    have lt : h.length-d < h.length := by omega
    simp only [pull,scalar,List.getElem?_eq_getElem lt,Option.getD_some]
    rw [ih _ (by simp;omega)]

theorem emit_step (h : Bytes) : emit p id h t = step? p h t := by
  cases t with
  | lit => rfl
  | copy d l =>
    simp only [emit,step?]
    split
    next ok => rw [pull_scalar h l ok.2.1 ok.2.2]
    next => rfl

theorem replay_decode (h : Bytes) : replay p id h ts = decode p h ts := by
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih => simp only [replay,decode,emit_step,ih]

/-- Over the bytes, replay is the reference semantics. -/
theorem replay_iff {h a : Bytes} : replay p id h ts = some a ↔ Expands p h ts a := by
  rw [replay_decode,decode_iff]

/-! ## Naturality -/

theorem pull_map (f : α → β) (h : List α) (d l : Nat) :
    pull (h.map f) d l = (pull h d l).map f := by
  induction l generalizing h with
  | zero => rfl
  | succ l ih =>
    simp only [pull,List.length_map,List.getElem?_map]
    cases h[h.length-d]? with
    | none => rfl
    | some x =>
      simp only [Option.map_some,List.map_cons]
      rw [← ih,List.map_append,List.map_singleton]

theorem emit_map (f : α → β) (h : List α) :
    emit p (f ∘ lit) (h.map f) t = (emit p lit h t).map (List.map f) := by
  cases t with
  | lit => rfl
  | copy d l =>
    simp only [emit,List.length_map]
    split
    · rw [pull_map];rfl
    · rfl

/-- Mapping the history and the literals through any function maps the output.
    A replay fails on both sides or on neither. -/
theorem replay_map (f : α → β) (h : List α) :
    replay p (f ∘ lit) (h.map f) ts = (replay p lit h ts).map (List.map f) := by
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih =>
    simp only [replay,Option.bind_eq_bind,Option.pure_def,emit_map]
    cases emit p lit h t with
    | none => rfl
    | some a =>
      simp only [Option.map_some,Option.bind_some]
      rw [← List.map_append,ih]
      cases replay p lit (h++a) ts with
      | none => rfl
      | some b => simp

/-! ## What a replay can see of its history -/

theorem pull_mem {x : α} (mem : x ∈ pull h d l) : x ∈ h := by
  induction l generalizing h with
  | zero => simp [pull] at mem
  | succ l ih =>
    rw [pull] at mem
    split at mem
    next => simp at mem
    next y at_ =>
      have old : y ∈ h := List.mem_of_getElem? at_
      rcases List.mem_cons.mp mem with rfl | later
      · exact old
      · rcases List.mem_append.mp (ih later) with inside | new
        · exact inside
        · rwa [List.mem_singleton.mp new]

theorem pull_length (h : List α) (l : Nat) (pos : 0 < d) (le : d ≤ h.length) :
    (pull h d l).length = l := by
  induction l generalizing h with
  | zero => rfl
  | succ l ih =>
    have lt : h.length-d < h.length := by omega
    simp only [pull,List.getElem?_eq_getElem lt,List.length_cons]
    rw [ih _ (by simp;omega)]

theorem pull_front (g h : List α) (l : Nat) (le : d ≤ h.length) :
    pull (g++h) d l = pull h d l := by
  induction l generalizing h with
  | zero => rfl
  | succ l ih =>
    have at_ : (g++h)[(g++h).length-d]? = h[h.length-d]? := by
      rw [List.length_append,List.getElem?_append_right (by omega)]
      congr 1
      omega
    rw [pull,pull,at_]
    cases h[h.length-d]? with
    | none => rfl
    | some x =>
      dsimp only
      rw [List.append_assoc,ih _ (by simp;omega)]

theorem emit_length (ok : emit p lit h t = some a) : a.length = t.size := by
  cases t with
  | lit => cases ok;rfl
  | copy d l =>
    simp only [emit] at ok
    split at ok
    next good => cases ok;exact pull_length h l good.2.1 good.2.2
    next => contradiction

/-- The output length is known before any symbol is. -/
theorem replay_length (ok : replay p lit h ts = some s) :
    s.length = (ts.map Token.size).sum := by
  induction ts generalizing h s with
  | nil => cases ok;rfl
  | cons t ts ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := replay_cons.mp ok
    rw [List.length_append,emit_length ha,ih hb,List.map_cons,List.sum_cons]

/-- Symbols older than the window have no influence. -/
theorem replay_front (g h : List α) (le : p.window ≤ h.length) :
    replay p lit (g++h) ts = replay p lit h ts := by
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih =>
    have one : emit p lit (g++h) t = emit p lit h t := by
      cases t with
      | lit => rfl
      | copy d l =>
        simp only [emit]
        by_cases ok : Range p d l ∧ 0 < d
        · have near : d ≤ h.length := Nat.le_trans ok.1.1 le
          have far : d ≤ (g++h).length := by rw [List.length_append];omega
          rw [ite_eq_left ⟨ok.1,ok.2,far⟩,ite_eq_left ⟨ok.1,ok.2,near⟩,pull_front g h l near]
        · rw [ite_eq_right fun x => ok ⟨x.1,x.2.1⟩,ite_eq_right fun x => ok ⟨x.1,x.2.1⟩]
    simp only [replay,one]
    cases emit p lit h t with
    | none => rfl
    | some a =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [List.append_assoc,ih _ (by rw [List.length_append];omega)]

/-- The tokens that can be replayed when every distance of the window is available. -/
def Legal (p : Limits) : Token → Prop
  | .lit _ => True
  | .copy d l => Range p d l ∧ 0 < d

instance (p : Limits) (t : Token) : Decidable (Legal p t) := by
  cases t <;> unfold Legal <;> infer_instance

/-- With a complete window in front, success depends on the tokens alone. -/
theorem replay_total (h : List α) (le : p.window ≤ h.length) :
    (replay p lit h ts).isSome ↔ ∀ t ∈ ts, Legal p t := by
  induction ts generalizing h with
  | nil => simp [replay]
  | cons t ts ih =>
    have one : (emit p lit h t).isSome ↔ Legal p t := by
      cases t with
      | lit => simp [emit,Legal]
      | copy d l =>
        have near (ok : Range p d l) : d ≤ h.length := Nat.le_trans ok.1 le
        by_cases ok : Range p d l ∧ 0 < d
        · simp [emit,Legal,ok,near ok.1]
        · have no : ¬(Range p d l ∧ 0 < d ∧ d ≤ h.length) := fun x => ok ⟨x.1,x.2.1⟩
          simp only [emit,Legal,ite_eq_right no,ok]
          simp
    rw [List.forall_mem_cons,← one]
    cases e : emit p lit h t with
    | none => simp [replay,e]
    | some a =>
      have later := ih (h++a) (by rw [List.length_append];omega)
      rw [← later]
      simp only [replay,e,Option.bind_eq_bind,Option.bind_some,Option.isSome_some,true_and]
      cases replay p lit (h++a) ts <;> simp

/-- Put marked symbols in front of a history. A replay from the longer history
    has no mark in its output exactly when the replay from the history itself
    succeeds, and then both agree. A distance that reaches too far leaves a mark. -/
theorem replay_marked {bad : α → Prop} (old : ∀ x ∈ g, bad x) (new : ∀ x ∈ h, ¬bad x)
    (plain : ∀ b, ¬bad (lit b)) :
    (replay p lit (g++h) ts = some s ∧ ∀ x ∈ s, ¬bad x) ↔ replay p lit h ts = some s := by
  have one (h : List α) (new : ∀ x ∈ h, ¬bad x) (t : Token) (a : List α) :
      (emit p lit (g++h) t = some a ∧ ∀ x ∈ a, ¬bad x) ↔ emit p lit h t = some a := by
    cases t with
    | lit b =>
      simp only [emit,Option.some.injEq,and_iff_left_iff_imp]
      rintro rfl x mem
      rw [List.mem_singleton.mp mem]
      exact plain b
    | copy d l =>
      simp only [emit]
      by_cases near : d ≤ h.length
      · have far : d ≤ (g++h).length := by rw [List.length_append];omega
        simp only [near,far,and_true,pull_front g h l near]
        split
        next =>
          simp only [Option.some.injEq,and_iff_left_iff_imp]
          rintro rfl x mem
          exact new x (pull_mem mem)
        next => simp
      · have no : ¬(Range p d l ∧ 0 < d ∧ d ≤ h.length) := fun x => near x.2.2
        rw [ite_eq_right no]
        constructor
        · rintro ⟨found,clean⟩
          split at found
          next ok =>
            cases found
            have len := ok.2.2
            rw [List.length_append] at len
            obtain ⟨m,rfl⟩ : ∃ m, l = m+1 := ⟨l-1,by have := ok.1.2.1;omega⟩
            have inside : g.length+h.length-d < g.length := by omega
            have at_ : (g++h)[(g++h).length-d]? = some g[g.length+h.length-d] := by
              rw [List.length_append,List.getElem?_append_left inside,
                List.getElem?_eq_getElem inside]
            refine absurd (old _ (List.getElem_mem inside)) (clean _ ?_)
            rw [pull,at_]
            exact List.mem_cons_self
          next => contradiction
        · intro found
          contradiction
  induction ts generalizing h s with
  | nil =>
    simp only [replay,Option.some.injEq,and_iff_left_iff_imp]
    rintro rfl
    simp
  | cons t ts ih =>
    rw [replay_cons,replay_cons]
    constructor
    · rintro ⟨⟨a,b,ha,hb,rfl⟩,clean⟩
      rw [List.forall_mem_append] at clean
      have first := (one h new t a).mp ⟨ha,clean.1⟩
      have more : ∀ x ∈ h++a, ¬bad x := List.forall_mem_append.mpr ⟨new,clean.1⟩
      rw [List.append_assoc] at hb
      exact ⟨a,b,first,(ih more).mp ⟨hb,clean.2⟩,rfl⟩
    · rintro ⟨a,b,ha,hb,rfl⟩
      obtain ⟨first,clean⟩ := (one h new t a).mpr ha
      have more : ∀ x ∈ h++a, ¬bad x := List.forall_mem_append.mpr ⟨new,clean⟩
      obtain ⟨rest,tidy⟩ := (ih more).mpr hb
      rw [← List.append_assoc] at rest
      exact ⟨⟨a,b,first,rest,rfl⟩,List.forall_mem_append.mpr ⟨clean,tidy⟩⟩

/-! ## Windows -/

/-- The last n symbols after `s` was appended to a window. -/
def slide (w : Vector α n) (s : List α) : Vector α n :=
  ⟨((w.toList++s).drop s.length).toArray,by simp⟩

@[simp] theorem slide_toList (w : Vector α n) (s : List α) :
    (slide w s).toList = (w.toList++s).drop s.length := rfl

@[simp] theorem slide_nil (w : Vector α n) : slide w [] = w := by
  rw [← Vector.toList_inj];simp

theorem slide_append (w : Vector α n) (s t : List α) :
    slide w (s++t) = slide (slide w s) t := by
  rw [← Vector.toList_inj]
  simp only [slide_toList]
  rw [← List.drop_append_of_le_length (by simp),List.drop_drop,List.append_assoc,
    List.length_append]

theorem slide_map (f : α → β) (w : Vector α n) (s : List α) :
    slide (w.map f) (s.map f) = (slide w s).map f := by
  rw [← Vector.toList_inj]
  simp only [slide_toList,Vector.toList_map,List.length_map,List.map_drop,List.map_append]

/-- A window with its output splits into forgotten symbols and the next window. -/
theorem slide_split (w : Vector α n) (s : List α) :
    w.toList++s = (w.toList++s).take s.length ++ (slide w s).toList :=
  (List.take_append_drop ..).symm

/-- The n bytes in front of the next output byte. Positions before the start of
    the history hold zero. -/
def frame (n : Nat) (h : Bytes) : Vector UInt8 n := slide (Vector.replicate n 0) h

/-- The window after more output follows from the window before it. -/
theorem frame_append (n : Nat) (h a : Bytes) : frame n (h++a) = slide (frame n h) a :=
  slide_append ..

theorem frame_long {h : Bytes} (le : n ≤ h.length) : (frame n h).toList = retain n h := by
  rw [frame,slide_toList,Vector.toList_replicate,List.drop_append,
    List.drop_eq_nil_of_le (by simpa using le),List.length_replicate]
  rfl

theorem frame_short {h : Bytes} (le : h.length ≤ n) :
    (frame n h).toList = List.replicate (n-h.length) 0 ++ h := by
  rw [frame,slide_toList,Vector.toList_replicate,List.drop_append_of_le_length (by simpa using le),
    List.drop_replicate]

/-! ## Symbols -/

/-- A symbol of a chunk that was decoded without its history. It is a byte or a
    reference to a position of the unknown window. Position 0 is the oldest. -/
inductive Sym (n : Nat) where
  | byte (value : UInt8)
  | ref (index : Fin n)
  deriving Repr, DecidableEq

/-- The window of which nothing is known. -/
def unknown (n : Nat) : Vector (Sym n) n := Vector.ofFn .ref

/-- Symbolic replay. It uses no history. -/
def trace (p : Limits) (n : Nat) (ts : List Token) : Option (List (Sym n)) :=
  replay p .byte (unknown n).toList ts

/-- The value of a symbol once the window is known. -/
def resolve (w : Vector UInt8 n) : Sym n → UInt8
  | .byte b => b
  | .ref i => w[i]

theorem resolve_unknown (w : Vector UInt8 n) : (unknown n).map (resolve w) = w := by
  ext i hi
  simp [unknown,resolve]

/-- No reference below position k. With k missing history bytes these are the
    distances that reach before the start of the stream. -/
def Known (k : Nat) (s : List (Sym n)) : Prop := ∀ i : Fin n, Sym.ref i ∈ s → k ≤ i

instance (k : Nat) (s : List (Sym n)) : Decidable (Known k s) := by
  unfold Known
  infer_instance

@[simp] theorem known_zero (s : List (Sym n)) : Known 0 s := fun _ _ => Nat.zero_le _

theorem trace_total (le : p.window ≤ n) : (trace p n ts).isSome ↔ ∀ t ∈ ts, Legal p t :=
  replay_total _ (by simpa using le)

theorem trace_length {s : List (Sym n)} (ok : trace p n ts = some s) :
    s.length = (ts.map Token.size).sum := replay_length ok

/-- With n bytes of history the chunk is the resolved symbolic chunk, or both fail. -/
theorem decode_frame {h : Bytes} (le : p.window ≤ n) (long : n ≤ h.length) (ts : List Token) :
    decode p h ts = (trace p n ts).map (List.map (resolve (frame n h))) := by
  have same : (Vector.map (resolve (frame n h)) (unknown n)).toList = (frame n h).toList := by
    rw [resolve_unknown]
  rw [Vector.toList_map] at same
  have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) (resolve (frame n h))
    (unknown n).toList
  rw [trace,← run,same,frame_long long,← replay_decode]
  conv => lhs;rw [← List.take_append_drop (h.length-n) h]
  exact replay_front (lit := id) _ _ (by rw [List.length_drop];omega)

/-- **Symbolic decoding is exact.** For a history h of any length, a token list
    expands to a exactly when its symbolic replay refers to no position before the
    start of the history and resolves to a in the window of h. -/
theorem expands_trace {h a : Bytes} (le : p.window ≤ n) :
    Expands p h ts a ↔
      ∃ s, trace p n ts = some s ∧ Known (n-h.length) s ∧ a = s.map (resolve (frame n h)) := by
  by_cases long : n ≤ h.length
  · rw [← decode_iff,decode_frame le long,Option.map_eq_some_iff,Nat.sub_eq_zero_of_le long]
    simp only [known_zero,true_and,eq_comm]
  · have short : h.length ≤ n := by omega
    let bad : Sym n → Prop := fun x => ∃ i, x = .ref i ∧ i < n-h.length
    let pad := (unknown n).toList.take (n-h.length)
    let own := (unknown n).toList.drop (n-h.length)
    have size : (unknown n).toList.length = n := Vector.length_toList
    have old : ∀ x ∈ pad, bad x := by
      intro x mem
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [List.length_take,size] at lt
      refine ⟨⟨i,by omega⟩,?_,by simp;omega⟩
      simp [pad,unknown]
    have new : ∀ x ∈ own, ¬bad x := by
      intro x mem
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      rintro ⟨j,eq,low⟩
      simp only [own,unknown,List.getElem_drop,Vector.getElem_toList,Vector.getElem_ofFn,
        Sym.ref.injEq] at eq
      subst eq
      dsimp only at low
      omega
    have marks (s : List (Sym n)) := replay_marked (p := p) (ts := ts) (s := s) old new
      (lit := Sym.byte) (by rintro b ⟨_,eq,_⟩;contradiction)
    have clean (s : List (Sym n)) : (∀ x ∈ s, ¬bad x) ↔ Known (n-h.length) s := by
      constructor
      · intro ok i mem
        exact Nat.le_of_not_lt fun low => ok _ mem ⟨i,rfl,low⟩
      · rintro ok x mem ⟨i,rfl,low⟩
        have := ok i mem
        omega
    have real : own.map (resolve (frame n h)) = h := by
      have all := congrArg (fun v => v.toList.drop (n-h.length)) (resolve_unknown (frame n h))
      simp only [Vector.toList_map,frame_short short,← List.map_drop] at all
      rw [List.drop_append_of_le_length (by simp),List.drop_replicate,Nat.sub_self,
        List.replicate_zero,List.nil_append] at all
      exact all
    have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) (resolve (frame n h)) own
    rw [real] at run
    have whole : replay p .byte (pad++own) ts = trace p n ts := by
      rw [List.take_append_drop,trace]
    rw [← replay_iff,show (id : UInt8 → UInt8) = resolve (frame n h) ∘ .byte from rfl,run,
      Option.map_eq_some_iff]
    simp only [← marks,whole,clean,and_assoc,eq_comm (a := a)]

end RCompress.LZ.Provenance
