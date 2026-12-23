import RCompress.Algorithms.Provenance

/-!
Parts whose copies do not use the whole window of the format.

A worker that decodes a part without its history needs a name for every byte in
front of the part that a copy can reach. A copy that starts q bytes behind the
start of the part reaches q bytes less far in front of it. So n names are enough
when no copy has a distance above n + q, even if the format allows more. Only
the first bytes of a part can break that rule. The symbolic replay is exact for
all such parts, for every history, and it may know some bytes of the part before
it begins.

When a copy breaks the rule, the worker can start again behind it. One pass over
the tokens finds the earliest start that works. A stream can break the rule at
every start.
-/
namespace RCompress.LZ.Provenance

variable {α : Type} {p : Limits} {n m q : Nat} {t : Token} {ts us : List Token} {h x a : Bytes}

/-- How far a token looks back. -/
def reach : Token → Nat
  | .lit _ => 0
  | .copy d _ => d

/-- The output length of a token list. -/
def span (ts : List Token) : Nat := (ts.map Token.size).sum

@[simp] theorem span_nil : span [] = 0 := rfl

@[simp] theorem span_cons (t : Token) (ts : List Token) : span (t::ts) = t.size+span ts := rfl

@[simp] theorem span_append (ts us : List Token) : span (ts++us) = span ts+span us := by
  simp [span]

/-- No copy reaches more than n bytes in front of the start of the part. The list begins
    q bytes behind that start. -/
def Near (n : Nat) : Nat → List Token → Prop
  | _, [] => True
  | q, t::ts => reach t ≤ n+q ∧ Near n (q+t.size) ts

instance decideNear (n : Nat) : (q : Nat) → (ts : List Token) → Decidable (Near n q ts)
  | _, [] => .isTrue trivial
  | q, t::ts => by
    have := decideNear n (q+t.size) ts
    unfold Near
    infer_instance

theorem near_append : Near n q (ts++us) ↔ Near n q ts ∧ Near n (q+span ts) us := by
  induction ts generalizing q with
  | nil => simp [Near]
  | cons t ts ih => simp [Near,ih,and_assoc,Nat.add_assoc]

/-- The rule gets weaker with every byte behind the start. -/
theorem Near.later (near : Near n q ts) (le : q ≤ m) : Near n m ts := by
  induction ts generalizing q m with
  | nil => trivial
  | cons t ts ih => exact ⟨by have := near.1;omega,ih near.2 (by omega)⟩

/-- Distances up to n are never too far. An encoder that keeps this limit makes every
    position a good start. -/
theorem near_short (short : ∀ t ∈ ts, reach t ≤ n) (q : Nat) : Near n q ts := by
  induction ts generalizing q with
  | nil => trivial
  | cons t ts ih =>
    have one := short t List.mem_cons_self
    exact ⟨by omega,ih (fun u mem => short u (List.mem_cons_of_mem _ mem)) _⟩

/-- **Only the first bytes count.** Behind `window - n` bytes no legal copy is too far. -/
theorem near_behind (enough : p.window ≤ n+q) (legal : ∀ t ∈ ts, Legal p t) : Near n q ts := by
  have all : ∀ t ∈ ts, reach t ≤ n+q := by
    intro t mem
    have ok := legal t mem
    cases t with
    | lit => exact Nat.zero_le _
    | copy d l =>
      have := ok.1.1
      simp only [reach]
      omega
  have more := near_short all 0
  have move (k : Nat) (ts : List Token) : Near (n+q) k ts ↔ Near n (q+k) ts := by
    induction ts generalizing k with
    | nil => exact Iff.rfl
    | cons t ts ih =>
      simp only [Near,ih,Nat.add_assoc]
  simpa using (move 0 ts).mp more

/-- A part obeys the rule exactly when its first tokens do, once these produce
    `window - n` bytes. -/
theorem near_first (enough : p.window ≤ n+span ts) (legal : ∀ t ∈ us, Legal p t) :
    Near n 0 (ts++us) ↔ Near n 0 ts := by
  rw [near_append,Nat.zero_add]
  exact and_iff_left (near_behind enough legal)

/-! ## Exact replay -/

variable {lit : UInt8 → α}

/-- Symbols that no copy reaches have no influence. -/
theorem replay_near (g h : List α) (near : Near n q ts) (le : n+q ≤ h.length) :
    replay p lit (g++h) ts = replay p lit h ts := by
  induction ts generalizing h q with
  | nil => rfl
  | cons t ts ih =>
    have one : emit p lit (g++h) t = emit p lit h t := by
      cases t with
      | lit => rfl
      | copy d l =>
        have close : d ≤ h.length := Nat.le_trans near.1 le
        have far : d ≤ (g++h).length := by rw [List.length_append];omega
        simp only [emit,close,far,and_true,pull_front g h l close]
    simp only [replay,one]
    cases e : emit p lit h t with
    | none => rfl
    | some b =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [List.append_assoc,ih _ near.2 (by rw [List.length_append,emit_length e];omega)]

/-- Legal tokens whose copies stay near have a symbolic replay. -/
theorem near_replay {lit : UInt8 → α} {u : List α} (near : Near n q ts)
    (legal : ∀ t ∈ ts, Legal p t) (le : n+q ≤ u.length) : (replay p lit u ts).isSome := by
  induction ts generalizing u q with
  | nil => rfl
  | cons t ts ih =>
    have some_ : (emit p lit u t).isSome := by
      cases t with
      | lit => rfl
      | copy d l =>
        have ok := legal _ List.mem_cons_self
        have reach_ : d ≤ n+q := near.1
        simp [emit,ok.1,ok.2,show d ≤ u.length by omega]
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp some_
    have rest := ih near.2 (fun x mem => legal x (List.mem_cons_of_mem _ mem)) (u := u++a) (by
      rw [List.length_append,emit_length ha]
      omega)
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp rest
    exact Option.isSome_iff_exists.mpr ⟨a++b,replay_cons.mpr ⟨a,b,ha,hb,rfl⟩⟩

/-- Symbolic replay of the tokens behind the bytes `x` of a part. Nothing in front of the
    part is known. -/
def follow (p : Limits) (n : Nat) (x : Bytes) (ts : List Token) : Option (List (Sym n)) :=
  replay p .byte ((unknown n).toList++x.map .byte) ts

@[simp] theorem follow_nil : follow p n [] ts = trace p n ts := by simp [follow,trace]

/-- **Symbolic replay with n names is exact** for every part that obeys the rule. The
    window of the format may be larger than n, and the history h may have any length. The
    tokens expand exactly when the replay names none of the missing positions. -/
theorem expands_follow (near : Near n x.length ts) :
    Expands p (h++x) ts a ↔ ∃ s, follow p n x ts = some s ∧ Known (n-h.length) s ∧
      a = s.map (resolve (frame n h)) := by
  have bytes (x : Bytes) : (x.map Sym.byte).map (resolve (frame n h)) = x := by
    rw [List.map_map]
    exact List.map_id x
  by_cases long : n ≤ h.length
  · have window : (unknown n).toList.map (resolve (frame n h)) = retain n h := by
      rw [← Vector.toList_map,resolve_unknown,frame_long long]
    have size : n+x.length ≤ (retain n h++x).length := by
      rw [List.length_append,retain_length]
      omega
    have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) (resolve (frame n h))
      ((unknown n).toList++x.map .byte)
    rw [List.map_append,window,bytes] at run
    have whole : h++x = h.take (h.length-n)++(retain n h++x) := by
      rw [← List.append_assoc,retain,List.take_append_drop]
    rw [← replay_iff,whole,replay_near _ _ near size,
      show (id : UInt8 → UInt8) = resolve (frame n h) ∘ .byte from rfl,run,
      Option.map_eq_some_iff,Nat.sub_eq_zero_of_le long]
    simp only [follow,known_zero,true_and,eq_comm]
  · have short : h.length ≤ n := by omega
    let bad : Sym n → Prop := fun y => ∃ i, y = .ref i ∧ i < n-h.length
    let pad := (unknown n).toList.take (n-h.length)
    let own := (unknown n).toList.drop (n-h.length)
    have size : (unknown n).toList.length = n := Vector.length_toList
    have old : ∀ y ∈ pad, bad y := by
      intro y mem
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [List.length_take,size] at lt
      refine ⟨⟨i,by omega⟩,?_,by simp;omega⟩
      simp [pad,unknown]
    have new : ∀ y ∈ own++x.map .byte, ¬bad y := by
      intro y mem
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
        rintro ⟨j,eq,low⟩
        simp only [own,unknown,List.getElem_drop,Vector.getElem_toList,Vector.getElem_ofFn,
          Sym.ref.injEq] at eq
        subst eq
        dsimp only at low
        omega
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
        rintro ⟨_,eq,_⟩
        contradiction
    have marks (s : List (Sym n)) := replay_marked (p := p) (ts := ts) (s := s) old new
      (lit := Sym.byte) (by rintro b ⟨_,eq,_⟩;contradiction)
    have clean (s : List (Sym n)) : (∀ y ∈ s, ¬bad y) ↔ Known (n-h.length) s := by
      constructor
      · intro ok i mem
        exact Nat.le_of_not_lt fun low => ok _ mem ⟨i,rfl,low⟩
      · rintro ok y mem ⟨i,rfl,low⟩
        have := ok i mem
        omega
    have real : own.map (resolve (frame n h)) = h := by
      have all := congrArg (fun v => v.toList.drop (n-h.length)) (resolve_unknown (frame n h))
      simp only [Vector.toList_map,frame_short short,← List.map_drop] at all
      rw [List.drop_append_of_le_length (by simp),List.drop_replicate,Nat.sub_self,
        List.replicate_zero,List.nil_append] at all
      exact all
    have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) (resolve (frame n h))
      (own++x.map .byte)
    rw [List.map_append,real,bytes] at run
    have whole : replay p .byte (pad++(own++x.map .byte)) ts = follow p n x ts := by
      rw [← List.append_assoc,List.take_append_drop,follow]
    rw [← replay_iff,show (id : UInt8 → UInt8) = resolve (frame n h) ∘ .byte from rfl,run,
      Option.map_eq_some_iff]
    simp only [← marks,whole,clean,and_assoc,eq_comm (a := a)]

/-- The same for a worker that knows no byte of the part. -/
theorem expands_near (near : Near n 0 ts) :
    Expands p h ts a ↔ ∃ s, trace p n ts = some s ∧ Known (n-h.length) s ∧
      a = s.map (resolve (frame n h)) := by
  have all := expands_follow (p := p) (h := h) (x := []) (a := a) near
  rwa [List.append_nil,follow_nil] at all

/-! ## A later start -/

/-- One pass over a part. `head` lies in front of the last start, `body` behind it with q
    bytes of output. A copy that is too far starts again behind itself. -/
def restartFrom (n : Nat) (head body : List Token) (q : Nat) :
    List Token → List Token × List Token
  | [] => (head,body)
  | t::ts => if reach t ≤ n+q then restartFrom n head (body++[t]) (q+t.size) ts
    else restartFrom n (head++body++[t]) [] 0 ts

def restart (n : Nat) (ts : List Token) : List Token × List Token := restartFrom n [] [] 0 ts

theorem restart_from {head body : List Token} (near : Near n 0 body)
    (least : ∀ a b, a++b = head++body++ts → Near n 0 b → head.length ≤ a.length) :
    let r := restartFrom n head body (span body) ts
    r.1++r.2 = head++body++ts ∧ Near n 0 r.2 ∧
      ∀ a b, a++b = head++body++ts → Near n 0 b → r.1.length ≤ a.length := by
  induction ts generalizing head body with
  | nil => exact ⟨by simp [restartFrom],near,least⟩
  | cons t ts ih =>
    rw [restartFrom]
    split
    next fine =>
      have one : span (body++[t]) = span body+t.size := by simp
      have next := ih (head := head) (body := body++[t])
        (near_append.mpr ⟨near,by simpa [Near] using fine⟩)
        (by simpa [List.append_assoc] using least)
      rw [one] at next
      simpa [List.append_assoc] using next
    next far =>
      have next := ih (head := head++body++[t]) (body := []) trivial (fun a b eq ok => ?_)
      · simpa [List.append_assoc] using next
      · refine Nat.le_of_not_lt fun early => ?_
        have eq' : a++b = head++(body++t::ts) := by simpa [List.append_assoc] using eq
        have start := least a b (by simpa [List.append_assoc] using eq) ok
        -- The part that begins at a contains the token t with at most `span body` bytes
        -- in front of it.
        obtain ⟨c,rfl⟩ : ∃ c, a = head++c := by
          have pre : head <+: a := List.prefix_of_prefix_length_le
            ⟨body++t::ts,rfl⟩ ⟨b,eq'⟩ start
          obtain ⟨c,eq⟩ := pre
          exact ⟨c,eq.symm⟩
        rw [List.append_assoc] at eq'
        have rest := List.append_cancel_left eq'
        have small : c.length ≤ body.length := by
          simp only [List.length_append,List.length_singleton] at early
          omega
        obtain ⟨e,rfl⟩ : ∃ e, body = c++e := by
          have pre : c <+: body := List.prefix_of_prefix_length_le ⟨b,rest⟩ ⟨t::ts,rfl⟩ small
          obtain ⟨e,eq⟩ := pre
          exact ⟨e,eq.symm⟩
        rw [List.append_assoc] at rest
        rw [List.append_cancel_left rest] at ok
        have hit := (near_append.mp ok).2.1
        rw [span_append] at far
        omega

/-- **The earliest start that works.** One pass over the tokens divides a part. The second
    piece obeys the rule, and no longer piece at the end of the part does. -/
theorem restart_first (n : Nat) (ts : List Token) :
    (restart n ts).1++(restart n ts).2 = ts ∧ Near n 0 (restart n ts).2 ∧
      ∀ a b, a++b = ts → Near n 0 b → (restart n ts).1.length ≤ a.length := by
  have all := restart_from (n := n) (ts := ts) (head := []) (body := []) trivial
    fun _ _ _ _ => Nat.zero_le _
  simpa [restart] using all

/-- **Some parts have no good start.** When all copies have the same distance above n,
    every start in front of one of them is wrong. -/
theorem never_near {d l k : Nat} (far : n < d) {ts us : List Token}
    (eq : ts++us = List.replicate k (.copy d l)) (some : us ≠ []) : ¬Near n 0 us := by
  cases us with
  | nil => contradiction
  | cons t us =>
    have mem : t ∈ List.replicate k (Token.copy d l) := by
      rw [← eq]
      simp
    rw [(List.mem_replicate.mp mem).2]
    rintro ⟨near,_⟩
    simp only [reach] at near
    omega

/-- A copy that does not overlap itself reads its source as it is. -/
theorem pull_take (h : List α) {d l : Nat} (small : l ≤ d) (le : d ≤ h.length) :
    pull h d l = (h.drop (h.length-d)).take l := by
  induction l generalizing h with
  | zero => simp [pull]
  | succ l ih =>
    have lt : h.length-d < h.length := by omega
    rw [pull,List.getElem?_eq_getElem lt]
    dsimp only
    rw [ih _ (by omega) (by simp;omega),List.drop_eq_getElem_cons lt,List.take_succ_cons,
      List.length_append,List.length_singleton,show h.length+1-d = h.length-d+1 by omega,
      List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop];omega)]

/-- **All positions can occur.** One copy over the whole window gives every reference, so a
    code for the output of every part has to tell all of them apart. -/
theorem trace_window (live : 0 < p.window) (short : p.minLength ≤ p.window)
    (long : p.window ≤ p.maxLength) :
    trace p p.window [.copy p.window p.window] = some (unknown p.window).toList := by
  have size : (unknown p.window).toList.length = p.window := Vector.length_toList
  have ok : Range p p.window p.window ∧ 0 < p.window ∧
      p.window ≤ (unknown p.window).toList.length :=
    ⟨⟨Nat.le_refl _,live,short,long⟩,live,by omega⟩
  have all : pull (unknown p.window).toList p.window p.window = (unknown p.window).toList := by
    rw [pull_take _ (Nat.le_refl _) (by omega),size,Nat.sub_self,List.drop_zero,
      List.take_of_length_le (by omega)]
  simp only [trace,replay,emit,ite_eq_left ok,all,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,List.append_nil]

end RCompress.LZ.Provenance
