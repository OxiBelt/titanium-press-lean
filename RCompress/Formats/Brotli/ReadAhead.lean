import RCompress.Formats.Brotli.BlindInstruction
import RCompress.Formats.Brotli.Body
import RCompress.Algorithms.Provenance

/-!
The commands of a meta-block read without the earlier output.

`scan` reads a body and returns tokens: literals, copies, and the bytes of
dictionary words as literals. Its arguments are the codebooks, what is known of the
ring of distances, the number of bytes in front of the body, and the bits. The
earlier output is not among them.

The result is compared with `run`, the formal reader of a body. If the literal
context maps are flat, then `run` is `scan` followed by the expansion of the tokens.
A worker that knows nothing of the ring reads the same, unless a code refers to an
unknown entry. Then it is `blocked` and says so. If it finds the bits invalid, then
they are invalid behind every history.

The position counts only through min(window, position), the reach of a copy. It cannot
be left out: a longer distance names a dictionary word, and the length of the word
depends on the word. Behind at least one window of output every position has the same
reach, so a worker there does not need its position.

The statements cover the ordinary format without a shared dictionary. They are about
the reader of the library, not about a decoder in another language.
-/
namespace RCompress.Brotli
open Wire LZ

/-- The ordinary format: no shared history, no dictionary choice by context. -/
structure Environment.Plain (e : Environment) : Prop where
  shared : e.sources.lz = #[]
  contexts : e.sources.contexts = none

/-- The limits of a copy in a Brotli stream. -/
def Environment.limits (e : Environment) : Limits := ⟨e.window,2,16779333⟩

namespace ReadAhead

/-- What a worker without the earlier output can say about some bits. -/
inductive Ahead (α : Type) where
  /-- The bits are wrong behind every history. -/
  | invalid
  /-- The bits need something that the worker does not know. -/
  | blocked
  | done (value : α)
  deriving Repr, DecidableEq

def Ahead.map {α β : Type} (f : α → β) : Ahead α → Ahead β
  | invalid => .invalid
  | blocked => .blocked
  | done a => .done (f a)

/-- The number of bytes that tokens stand for. -/
def extent (ts : List Token) : Nat := (ts.map Token.size).sum

@[simp] theorem extent_append (ts us : List Token) : extent (ts++us) = extent ts + extent us := by
  simp [extent]

@[simp] theorem extent_literals (a : Bytes) : extent (a.map Token.lit) = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [extent,List.map_cons,List.map_cons,List.sum_cons]
    rw [extent] at ih
    rw [ih,List.length_cons,Token.size]
    omega

theorem expands_extent {p : Limits} {h out : Bytes} {ts : List Token} (ok : Expands p h ts out) :
    out.length = extent ts := Provenance.replay_length (Provenance.replay_iff.mpr ok)

theorem expands_join {p : Limits} {h a b : Bytes} {ts us : List Token} (one : Expands p h ts a)
    (two : Expands p (h++a) us b) : Expands p h (ts++us) (a++b) := by
  rw [← Provenance.replay_iff] at one two ⊢
  exact Provenance.replay_append.mpr ⟨a,b,one,two,rfl⟩

variable {e : Environment} {c : Coding} {s : Categories} {q q' : Partial}
  {h mid next : History} {v : Reference} {k m : Nat} {ts us : List Token}

/-- `next` is the history `h` with the output of the tokens, and its ring has the
    entries that are known. -/
structure Follows (e : Environment) (h : History) (ts : List Token) (q : Partial)
    (next : History) : Prop where
  ring : q.Agrees next.recent
  text : ∃ out, next.bytes.toList = h.bytes.toList ++ out ∧
    Expands e.limits h.bytes.toList ts out

theorem Follows.size (ok : Follows e h ts q next) :
    next.bytes.size = h.bytes.size + extent ts := by
  obtain ⟨out,eq,run⟩ := ok.text
  have := congrArg List.length eq
  rwa [List.length_append,Array.length_toList,Array.length_toList,expands_extent run] at this

theorem Follows.join (one : Follows e h ts q mid) (two : Follows e mid us q' next) :
    Follows e h (ts++us) q' next := by
  obtain ⟨a,eq,first⟩ := one.text
  obtain ⟨b,eq',second⟩ := two.text
  rw [eq] at eq' second
  exact ⟨two.ring,a++b,by rw [eq',List.append_assoc],expands_join first second⟩

theorem Follows.literals (agree : q.Agrees h.recent) (a : Bytes) :
    Follows e h (a.map .lit) q (h.put a) :=
  ⟨agree,a,History.put_list h a,LZ.literals ..⟩

/-! ## One reference -/

/-- The tokens of a reference at a place where a copy can reach m bytes back. A
    longer distance names a word of the static dictionary. -/
def effect (e : Environment) (m : Nat) (v : Reference) (k : Nat) : Option (List Token) :=
  if v.distance = 0 then none
  else if v.distance ≤ m then
    if v.length ≤ k then some [.copy v.distance v.length] else none
  else if 4 ≤ v.length ∧ v.length ≤ 31 then
    (lookup v.length e.sources.staticLists (v.distance-m-1)).bind fun word =>
      if word.length ≤ k then some (word.map .lit) else none
  else none

/-- What is known of the ring behind a reference. A dictionary word does not enter it. -/
def remember (q : Partial) (m : Nat) (v : Reference) : Partial :=
  if v.distance ≤ m then q.record v.tag v.distance else q

/-- The effect of a reference depends on the history only through the number of bytes
    that a copy can reach. -/
theorem copy_effect (plain : e.Plain) (agree : q.Agrees h.recent)
    (low : 2 ≤ v.length) (high : v.length ≤ 16779333) (k : Nat) :
    match effect e (h.available e.window) v k with
    | none => copy e h v k = none
    | some ts => ∃ next, copy e h v k = some next ∧
        Follows e h ts (remember q (h.available e.window) v) next := by
  unfold effect copy remember
  simp only [plain.shared,Sources.order,plain.contexts,List.size_toArray,List.length_nil,
    Nat.add_zero,Nat.sub_zero,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  by_cases zero : v.distance = 0
  · simp only [zero,↓reduceIte]
  simp only [zero,↓reduceIte]
  by_cases near : v.distance ≤ h.available e.window
  · simp only [near,↓reduceIte]
    by_cases room : v.length ≤ k
    · simp only [room,↓reduceIte]
      have avail : v.distance ≤ h.bytes.toList.length := by
        rw [Array.length_toList]
        exact Nat.le_trans near (Nat.min_le_right ..)
      refine ⟨_,rfl,Partial.record_agrees agree,scalar h.bytes.toList v.distance v.length,
        appendCopy_list ..,expands_cons.mpr ⟨_,[],⟨?_,?_,?_⟩,.nil _,(List.append_nil _).symm⟩⟩
      · exact ⟨Nat.le_trans near (Nat.min_le_left ..),by omega,low,high⟩
      · exact scalar_length ..
      · exact scalar_spec (Nat.pos_of_ne_zero zero) avail
    · simp only [room,↓reduceIte]
  · simp only [near,↓reduceIte]
    by_cases range : 4 ≤ v.length ∧ v.length ≤ 31
    · simp only [range,and_self,↓reduceIte]
      cases lookup v.length e.sources.staticLists (v.distance-h.available e.window-1) with
      | none => rfl
      | some word =>
        simp only [Option.bind_some]
        by_cases room : word.length ≤ k
        · simp only [room,↓reduceIte]
          exact ⟨_,rfl,.literals agree word⟩
        · simp only [room,↓reduceIte]
    · simp only [range,↓reduceIte]

/-- The reach cannot be left out. A distance between two reaches is a copy at one place
    and at the other place a dictionary word or an error. -/
theorem effect_reach {far : Nat} (beyond : m < v.distance) (inside : v.distance ≤ far)
    (room : v.length ≤ k) :
    effect e far v k = some [.copy v.distance v.length] ∧
      ∀ ts, effect e m v k = some ts → ∃ word : Bytes, ts = word.map .lit := by
  have some_ : v.distance ≠ 0 := by omega
  constructor
  · simp only [effect,some_,inside,room,↓reduceIte]
  · intro ts got
    simp only [effect,some_,Nat.not_le_of_gt beyond,↓reduceIte] at got
    split at got
    · obtain ⟨word,_,got⟩ := Option.bind_eq_some_iff.mp got
      split at got
      · cases got; exact ⟨word,rfl⟩
      · contradiction
    · contradiction

/-! ## One command -/

theorem copy_range {t : ContextTables} {r : Recent} {x y : UInt8} {bs rest : Bits}
    {op : Instruction} (got : (instruction t c s r x y k).run bs = some (op,rest))
    (ref : op.reference = some v) : 2 ≤ v.length ∧ v.length ≤ 16779333 := by
  rw [instruction,Grammar.run_bind] at got
  obtain ⟨⟨⟨m,i⟩,bs'⟩,first,more⟩ := Option.bind_eq_some_iff.mp got
  have fit : 2 ≤ m.copy ∧ m.copy < 16779334 := by
    simp only [command,Grammar.run_bind] at first
    obtain ⟨⟨_,_⟩,_,first⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨⟨_,_⟩,_,first⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨⟨_,_⟩,_,first⟩ := Option.bind_eq_some_iff.mp first
    dsimp only at first
    split at first
    · simp only [commandLengths,Grammar.run_bind,Grammar.run_pure] at first
      obtain ⟨⟨_,_⟩,lengths,done⟩ := Option.bind_eq_some_iff.mp first
      obtain ⟨⟨_,_⟩,_,lengths⟩ := Option.bind_eq_some_iff.mp lengths
      obtain ⟨⟨_,_⟩,copy,eq⟩ := Option.bind_eq_some_iff.mp lengths
      cases eq
      cases done
      have := (Band.parse_iff copies_ok).mp copy
      exact ⟨this.1,this.2.1⟩
    · contradiction
  dsimp only at more
  split at more
  · contradiction
  rw [Grammar.run_bind] at more
  obtain ⟨⟨ins,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp more
  dsimp only at more
  split at more
  · cases more; contradiction
  · rw [Grammar.run_bind,reference_run] at more
    obtain ⟨⟨⟨w,_⟩,_⟩,found,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    cases ref
    obtain ⟨⟨⟨_,_⟩,_⟩,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨_,_⟩,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact ⟨fit.1,Nat.le_of_lt_succ fit.2⟩

theorem always_sized {t : ContextTables} {r : Recent} {x y : UInt8} {bs rest : Bits}
    {op : Instruction} (got : (instruction t c s r x y k).run bs = some (op,rest)) : op.sized := by
  unfold Instruction.sized
  split
  · trivial
  next v ref => exact Nat.lt_of_lt_of_le (by decide) (copy_range got ref).1

/-- One command without the earlier output, with `pos` bytes in front of it: its tokens,
    what is known of the ring behind it, the block types and the rest. -/
def glance (e : Environment) (c : Coding) (s : Categories) (q : Partial) (pos k : Nat)
    (bs : Bits) : Ahead (List Token × Partial × Categories × Bits) :=
  match (instruction e.context c s (q.fill {}) 0 0 k).run bs with
  | none => .invalid
  | some (op,rest) =>
    match op.reference with
    | none => .done (op.literals.map .lit,q,op.categories,rest)
    | some v =>
      if q.sees v.tag then
        let m := min e.window (pos+op.literals.length)
        match effect e m v (k-op.literals.length) with
        | none => .invalid
        | some ts => .done (op.literals.map .lit ++ ts,remember q m v,op.categories,rest)
      else .blocked

theorem issue_plain (plain : e.Plain) (op : Instruction) :
    issue e h k op.plain = issue e h k op := by
  unfold issue Instruction.plain
  cases op.reference with
  | none => rfl
  | some v =>
    simp only [Option.map_some,copy,Reference.plain,Sources.order,plain.contexts]

/-- **One command.** What is read without the earlier output is what the formal reader
    reads and does behind every history that agrees with the ring and has the same
    reach. If the bits are found invalid, then the formal reader fails on them. -/
theorem glance_step (plain : e.Plain) (flat : c.Flat) (agree : q.Agrees h.recent) {pos : Nat}
    (reach : min e.window pos = min e.window h.bytes.size) (bs : Bits) :
    match glance e c s q pos k bs with
    | .invalid => ∀ op rest, (plan e c s h k).run bs = some (op,rest) → issue e h k op = none
    | .blocked => True
    | .done (ts,q',s',rest) => ∃ op next, (plan e c s h k).run bs = some (op,rest) ∧
        op.categories = s' ∧ issue e h k op = some next ∧ Follows e h ts q' next := by
  have blind := instruction_blind (t := e.context) (s := s) flat agree (h.prior 1) (h.prior 2) k bs
  change match (instruction e.context c s (q.fill {}) 0 0 k).run bs with
    | none => (plan e c s h k).run bs = none
    | some (op,rest) => (∀ v, op.reference = some v → q.sees v.tag) → ∃ op',
        (plan e c s h k).run bs = some (op',rest) ∧ op'.plain = op.plain at blind
  unfold glance
  cases got : (instruction e.context c s (q.fill {}) 0 0 k).run bs with
  | none =>
    rw [got] at blind
    intro op rest parsed
    rw [show (plan e c s h k).run bs = none from blind] at parsed
    contradiction
  | some a =>
    obtain ⟨op,rest⟩ := a
    rw [got] at blind
    dsimp only at blind ⊢
    cases ref : op.reference with
    | none =>
      obtain ⟨op',parsed,same⟩ := blind (by simp [ref])
      refine ⟨op',h.put op.literals,parsed,(congrArg Instruction.categories same :),?_,
        .literals agree _⟩
      rw [← issue_plain plain op',same,issue_plain plain op,issue,ref]
    | some v =>
      dsimp only
      cases sees : q.sees v.tag with
      | false => trivial
      | true =>
        obtain ⟨op',parsed,same⟩ := blind (by intro w eq; rw [ref] at eq; cases eq; exact sees)
        obtain ⟨low,high⟩ := copy_range got ref
        have behind : (h.put op.literals).available e.window =
            min e.window (pos+op.literals.length) := by
          simp only [History.available,History.put,Array.size_append,List.size_toArray]
          omega
        have act := copy_effect plain (h := h.put op.literals) (v := v) agree low high
          (k-op.literals.length)
        rw [behind] at act
        have issued : issue e h k op' = copy e (h.put op.literals) v (k-op.literals.length) := by
          rw [← issue_plain plain op',same,issue_plain plain op,issue,ref]
        simp only [↓reduceIte]
        cases eff : effect e (min e.window (pos+op.literals.length)) v (k-op.literals.length) with
        | none =>
          rw [eff] at act
          intro op'' rest' parsed'
          rw [parsed] at parsed'
          cases parsed'
          rw [issued]
          exact act
        | some ts =>
          rw [eff] at act
          obtain ⟨next,done,follow⟩ := act
          exact ⟨op',next,parsed,(congrArg Instruction.categories same :),by rw [issued,done],
            (Follows.literals agree _).join follow⟩

/-! ## The body of a meta-block -/

variable {bs rest : Bits} {pos : Nat} {s' : Categories}

theorem glance_consumed (got : glance e c s q pos k bs = .done (ts,q',s',rest)) :
    rest.length ≤ bs.length := by
  unfold glance at got
  split at got
  · contradiction
  next op r parsed =>
    have short := Grammar.consumed parsed
    split at got
    · cases got; exact short
    · split at got
      · dsimp only at got
        split at got
        · contradiction
        · cases got; exact short
      · contradiction

/-- A body without the earlier output, with `pos` bytes in front of it and k bytes to
    come. It returns the tokens, what is known of the ring behind the body, and the
    rest of the bits. The order of the tests is that of the formal reader. -/
def scan (e : Environment) (c : Coding) (s : Categories) (q : Partial) (pos k : Nat)
    (bs : Bits) : Ahead (List Token × Partial × Bits) :=
  if k = 0 then if s.covered then .done ([],q,bs) else .invalid
  else
    match _got : glance e c s q pos k bs with
    | .invalid => .invalid
    | .blocked => .blocked
    | .done (ts,q',s',rest) =>
      if progress pos (pos+extent ts) s s' bs rest then
        (scan e c s' q' (pos+extent ts) (k-extent ts) rest).map fun (us,x) => (ts++us,x)
      else .invalid
termination_by (k+bs.length,s.rank)
decreasing_by
  have short := glance_consumed _got
  have move := progress_iff.mp (by assumption :
    progress pos (pos+extent ts) s s' bs rest = true)
  by_cases less : k-extent ts+rest.length < k+bs.length
  · exact Prod.Lex.left _ _ less
  · have eq : k-extent ts+rest.length = k+bs.length := by omega
    rw [eq]
    exact Prod.Lex.right _ (by omega)

theorem progress_shift (a b n : Nat) :
    progress a (a+n) s s' bs rest = progress b (b+n) s s' bs rest := by
  unfold progress
  simp

/-- **A body without the earlier output.** Let the literal contexts be flat, let the
    history agree with what is known of the ring, and let `pos` give the same reach as
    the length of the history. If `scan` succeeds, then the formal reader succeeds
    behind this history: it leaves the same bits, and its output is the expansion of
    the tokens. If `scan` finds the bits invalid, then the formal reader fails. -/
theorem scan_run (plain : e.Plain) (flat : c.Flat) (agree : q.Agrees h.recent)
    (reach : min e.window pos = min e.window h.bytes.size) :
    match scan e c s q pos k bs with
    | .invalid => run e c s h k bs = none
    | .blocked => True
    | .done (ts,q',rest) =>
      ∃ next, run e c s h k bs = some (next,rest) ∧ Follows e h ts q' next := by
  fun_induction scan e c s q pos k bs generalizing h with
  | case1 s q pos bs covered =>
    exact ⟨h,by rw [run,runWith];simp [covered],agree,[],by simp,.nil _⟩
  | case2 s q pos bs open_ => rw [run,runWith];simp [open_]
  | case3 s q pos k bs positive got =>
    have step := glance_step (k := k) (s := s) plain flat agree reach bs
    rw [got] at step
    rw [run,runWith]
    simp only [positive,↓reduceIte]
    split
    next => rfl
    next op rest parsed =>
      simp only [always_sized parsed,↓reduceIte,handoff,step op rest parsed]
  | case4 => trivial
  | case5 s q pos k bs positive ts q' s' rest got moves ih =>
    have step := glance_step (k := k) (s := s) plain flat agree reach bs
    rw [got] at step
    obtain ⟨op,mid,parsed,rfl,issued,first⟩ := step
    have grown := first.size
    have unfolded : run e c s h k bs = run e c op.categories mid (k-extent ts) rest := by
      conv => lhs;rw [run,runWith]
      simp only [positive,↓reduceIte]
      split
      next none => rw [parsed] at none; contradiction
      next op' rest' again =>
        rw [parsed] at again
        cases again
        rw [progress_shift pos h.bytes.size] at moves
        simp only [always_sized parsed,↓reduceIte,handoff,issued,grown,moves,
          Nat.add_sub_cancel_left]
        rfl
    rw [unfolded]
    have later := ih first.ring (by omega)
    cases more : scan e c op.categories q' (pos+extent ts) (k-extent ts) rest with
    | invalid => rw [more] at later; exact later
    | blocked => trivial
    | done x =>
      obtain ⟨us,q'',bs'⟩ := x
      rw [more] at later
      obtain ⟨next,done,second⟩ := later
      exact ⟨next,done,first.join second⟩
  | case6 s q pos k bs positive ts q' s' rest got stuck =>
    have step := glance_step (k := k) (s := s) plain flat agree reach bs
    rw [got] at step
    obtain ⟨op,mid,parsed,rfl,issued,first⟩ := step
    have grown := first.size
    rw [run,runWith]
    simp only [positive,↓reduceIte]
    split
    next => rfl
    next op' rest' again =>
      rw [parsed] at again
      cases again
      rw [progress_shift pos h.bytes.size] at stuck
      simp only [always_sized parsed,↓reduceIte,handoff,issued,grown,stuck,Bool.false_eq_true]

theorem effect_extent (got : effect e m v k = some ts) : extent ts ≤ k := by
  unfold effect at got
  split at got
  · contradiction
  split at got
  · split at got
    next room => cases got; simpa [extent,Token.size] using room
    next => contradiction
  split at got
  · obtain ⟨word,_,got⟩ := Option.bind_eq_some_iff.mp got
    split at got
    next room => cases got; simpa using room
    next => contradiction
  · contradiction

theorem glance_extent (got : glance e c s q pos k bs = .done (ts,q',s',rest)) :
    extent ts ≤ k := by
  unfold glance at got
  split at got
  · contradiction
  next op r parsed =>
    have room := (insertion_gate (e := e) (h := ⟨#[],q.fill {}⟩) parsed).1
    split at got
    · cases got; simpa using room
    · split at got
      · dsimp only at got
        split at got
        · contradiction
        next us fit =>
          have := effect_extent fit
          cases got
          simp only [extent_append,extent_literals]
          omega
      · contradiction

/-- The tokens of a body stand for exactly its k bytes, so the place of every byte is
    known before the bytes in front are. -/
theorem scan_extent (got : scan e c s q pos k bs = .done (ts,q',rest)) : extent ts = k := by
  fun_induction scan e c s q pos k bs generalizing ts q' rest with
  | case1 => cases got; rfl
  | case2 => contradiction
  | case3 => contradiction
  | case4 => contradiction
  | case5 s q pos k bs positive us q₁ s' r first moves ih =>
    have room := glance_extent first
    cases more : scan e c s' q₁ (pos+extent us) (k-extent us) r with
    | invalid => rw [more] at got; contradiction
    | blocked => rw [more] at got; contradiction
    | done x =>
      obtain ⟨vs,q'',bs'⟩ := x
      have := ih more
      rw [more] at got
      cases got
      rw [extent_append]
      omega
  | case6 => contradiction

/-! ## A known ring -/

/-- With a known ring and flat contexts nothing blocks the worker. -/
theorem glance_known {r : Recent} : match glance e c s (.known r) pos k bs with
    | .invalid => True
    | .blocked => False
    | .done (_,q',_,_) => ∃ r', q' = .known r' := by
  unfold glance
  cases (instruction e.context c s ((Partial.known r).fill {}) 0 0 k).run bs with
  | none => trivial
  | some a =>
    obtain ⟨op,rest⟩ := a
    dsimp only
    cases op.reference with
    | none => exact ⟨r,rfl⟩
    | some v =>
      simp only [Partial.sees_known,↓reduceIte]
      cases effect e (min e.window (pos+op.literals.length)) v (k-op.literals.length) with
      | none => trivial
      | some us =>
        dsimp only
        unfold remember
        split
        · exact ⟨_,Partial.record_known r⟩
        · exact ⟨r,rfl⟩

theorem scan_known {r : Recent} : scan e c s (.known r) pos k bs ≠ .blocked := by
  generalize eq : Partial.known r = q
  fun_induction scan e c s q pos k bs generalizing r with
  | case1 | case2 | case3 | case6 => simp
  | case4 s q pos k bs positive got =>
    subst eq
    have := glance_known (e := e) (c := c) (s := s) (pos := pos) (k := k) (bs := bs) (r := r)
    rw [got] at this
    exact this.elim
  | case5 s q pos k bs positive us q₁ s' rest got moves ih =>
    subst eq
    have := glance_known (e := e) (c := c) (s := s) (pos := pos) (k := k) (bs := bs) (r := r)
    rw [got] at this
    obtain ⟨r',rfl⟩ := this
    have := ih rfl
    cases more : scan e c s' (.known r') (pos+extent us) (k-extent us) rest with
    | blocked => exact absurd more this
    | invalid | done => simp [Ahead.map]

theorem known_ring {r : Recent} (got : scan e c s (.known r) pos k bs = .done (ts,q',rest)) :
    ∃ r', q' = .known r' := by
  generalize eq : Partial.known r = q at got
  fun_induction scan e c s q pos k bs generalizing r ts q' rest with
  | case1 => cases got; exact ⟨r,eq.symm⟩
  | case2 | case3 | case4 | case6 => contradiction
  | case5 s q pos k bs positive us q₁ s' r₁ first moves ih =>
    subst eq
    have := glance_known (e := e) (c := c) (s := s) (pos := pos) (k := k) (bs := bs) (r := r)
    rw [first] at this
    obtain ⟨r',rfl⟩ := this
    cases more : scan e c s' (.known r') (pos+extent us) (k-extent us) r₁ with
    | invalid | blocked => rw [more] at got; contradiction
    | done x =>
      obtain ⟨vs,q'',bs'⟩ := x
      obtain ⟨r'',eq⟩ := ih rfl more
      rw [more] at got
      cases got
      exact ⟨r'',eq⟩

/-- **The formal reader in two steps.** With flat contexts it is the scan with the ring
    in front, followed by the expansion of the tokens. Only the second step needs the
    earlier output. -/
theorem run_exact (plain : e.Plain) (flat : c.Flat) :
    run e c s h k bs = some (next,rest) ↔ ∃ ts q',
      scan e c s (.known h.recent) h.bytes.size k bs = .done (ts,q',rest) ∧
        Follows e h ts q' next := by
  have both := scan_run (s := s) (k := k) (bs := bs) plain flat (Partial.agrees_self h.recent)
    (rfl : min e.window h.bytes.size = _)
  constructor
  · intro got
    cases read : scan e c s (.known h.recent) h.bytes.size k bs with
    | invalid => rw [read,got] at both; contradiction
    | blocked => exact absurd read scan_known
    | done x =>
      obtain ⟨ts,q',bs'⟩ := x
      rw [read,got] at both
      obtain ⟨_,eq,follow⟩ := both
      cases eq
      exact ⟨ts,q',rfl,follow⟩
  · rintro ⟨ts,q',read,follow⟩
    rw [read] at both
    obtain ⟨next',got,follow'⟩ := both
    obtain ⟨r,rfl⟩ := known_ring read
    obtain ⟨out,eq,text⟩ := follow.text
    obtain ⟨out',eq',text'⟩ := follow'.text
    have same : next.bytes = next'.bytes := by
      rw [← Array.toList_inj,eq,eq',text.unique text']
    have ring : next.recent = next'.recent :=
      (Partial.agrees_known ..).mp follow.ring ▸ (Partial.agrees_known ..).mp follow'.ring
    rw [got,show next = next' by cases next; cases next'; cases same; cases ring; rfl]

/-- **The earlier output has no influence on what is read.** Behind two histories with
    the same ring and the same reach the formal reader fails on both sides or leaves the
    same bits on both sides, and then it has executed the same tokens. -/
theorem run_independent (plain : e.Plain) (flat : c.Flat) {g : History}
    (ring : g.recent = h.recent)
    (reach : min e.window g.bytes.size = min e.window h.bytes.size) :
    (run e c s g k bs).map Prod.snd = (run e c s h k bs).map Prod.snd ∧
    ∀ next next' rest, run e c s g k bs = some (next,rest) → run e c s h k bs = some (next',rest) →
      ∃ ts q, Follows e g ts q next ∧ Follows e h ts q next' := by
  have one := scan_run (h := g) (s := s) (k := k) (bs := bs) plain flat
    (Partial.agrees_self g.recent) (rfl : min e.window g.bytes.size = _)
  have two := scan_run (h := h) (s := s) (k := k) (bs := bs) plain flat
    ((Partial.agrees_known g.recent _).mpr ring) reach
  cases read : scan e c s (.known g.recent) g.bytes.size k bs with
  | invalid =>
    rw [read] at one two
    rw [show run e c s g k bs = none from one,show run e c s h k bs = none from two]
    exact ⟨rfl,by simp⟩
  | blocked => exact absurd read scan_known
  | done x =>
    obtain ⟨ts,q',bs'⟩ := x
    rw [read] at one two
    obtain ⟨n,got,follow⟩ := one
    obtain ⟨n',got',follow'⟩ := two
    rw [got,got']
    refine ⟨rfl,?_⟩
    intro a b rest eq eq'
    cases eq
    cases eq'
    exact ⟨ts,q',follow,follow'⟩

/-- A worker with at least one window of output in front of its body needs neither the
    ring nor its position. -/
theorem scan_deep (plain : e.Plain) (flat : c.Flat) (deep : e.window ≤ h.bytes.size)
    (got : scan e c s {} e.window k bs = .done (ts,q',rest)) :
    ∃ next, run e c s h k bs = some (next,rest) ∧ Follows e h ts q' next := by
  have both := scan_run (h := h) (s := s) (k := k) (bs := bs) plain flat
    (Partial.agrees_unknown h.recent) (pos := e.window) (by omega)
  rwa [got] at both

/-- The position counts only through the reach. -/
theorem glance_reach {pos' : Nat} (same : min e.window pos = min e.window pos') :
    glance e c s q pos k bs = glance e c s q pos' k bs := by
  have eq (n : Nat) : min e.window (pos+n) = min e.window (pos'+n) := by omega
  unfold glance
  simp only [eq]

/-- **The position counts only through the reach.** Behind at least one window of output a
    worker can use the size of the window as its position. -/
theorem scan_reach {pos' : Nat} (same : min e.window pos = min e.window pos') :
    scan e c s q pos k bs = scan e c s q pos' k bs := by
  fun_induction scan e c s q pos k bs generalizing pos' with
  | case1 s q pos bs covered => rw [scan]; simp [covered]
  | case2 s q pos bs open_ => rw [scan]; simp [open_]
  | case3 s q pos k bs positive got | case4 s q pos k bs positive got =>
    rw [glance_reach same] at got
    rw [scan,ite_eq_right positive]
    split <;> simp_all
  | case5 s q pos k bs positive us q₁ s' mid got moves ih =>
    rw [glance_reach same] at got
    rw [progress_shift pos pos'] at moves
    rw [ih (pos' := pos'+extent us) (by omega)]
    conv => rhs; rw [scan,ite_eq_right positive]
    split
    next g => rw [got] at g; contradiction
    next g => rw [got] at g; contradiction
    next g =>
      rw [got] at g
      cases g
      rw [ite_eq_left moves]
  | case6 s q pos k bs positive us q₁ s' mid got stuck =>
    rw [glance_reach same] at got
    rw [progress_shift pos pos'] at stuck
    rw [scan,ite_eq_right positive]
    split
    next => rfl
    next g => rw [got] at g; contradiction
    next g =>
      rw [got] at g
      cases g
      rw [ite_eq_right stuck]

/-! ## The ring behind a body -/

/-- One command and the scan of the rest. -/
theorem scan_cons {q'' : Partial} {more : Bits} {vs : List Token} (positive : 0 < k)
    (first : glance e c s q pos k bs = .done (us,q',s',more))
    (moves : progress pos (pos+extent us) s s' bs more = true)
    (later : scan e c s' q' (pos+extent us) (k-extent us) more = .done (vs,q'',rest)) :
    scan e c s q pos k bs = .done (us++vs,q'',rest) := by
  rw [scan,ite_eq_right (by omega)]
  split
  next got => rw [first] at got; contradiction
  next got => rw [first] at got; contradiction
  next got =>
    rw [first] at got
    cases got
    rw [ite_eq_left moves,later]
    rfl

theorem remember_over (front : q.Front) (r : Recent) (m : Nat) (v : Reference) :
    remember (.known (q.over r)) m v = .known ((remember q m v).over r) ∧
      (remember q m v).Front := by
  unfold remember
  split
  · exact ⟨by rw [Partial.record_known,Partial.record_over front],Partial.record_front front ..⟩
  · exact ⟨rfl,front⟩

/-- A worker reads the same command when it gets the ring in front of its segment. -/
theorem glance_over (flat : c.Flat) (front : q.Front)
    (got : glance e c s q pos k bs = .done (ts,q',s',rest)) (r : Recent) :
    glance e c s (.known (q.over r)) pos k bs = .done (ts,.known (q'.over r),s',rest) ∧
      q'.Front := by
  have blind := instruction_blind (t := e.context) (s := s) flat (Partial.over_agrees front r)
    0 0 k bs
  unfold glance at got ⊢
  cases read : (instruction e.context c s (q.fill {}) 0 0 k).run bs with
  | none => rw [read] at got; contradiction
  | some a =>
    obtain ⟨op,rest'⟩ := a
    rw [read] at got blind
    dsimp only at got blind
    cases ref : op.reference with
    | none =>
      rw [ref] at got
      cases got
      obtain ⟨op',parsed,same⟩ := blind (by simp [ref])
      have only : op'.reference = none := by
        have := congrArg Instruction.reference same
        simpa [Instruction.plain,ref] using this
      have lits : op'.literals = op.literals := (congrArg Instruction.literals same :)
      have cats : op'.categories = op.categories := (congrArg Instruction.categories same :)
      rw [show (instruction e.context c s ((Partial.known (q.over r)).fill {}) 0 0 k).run bs =
        some (op',_) from parsed]
      dsimp only
      rw [only,lits,cats]
      exact ⟨rfl,front⟩
    | some v =>
      rw [ref] at got
      dsimp only at got
      split at got
      next sees =>
        obtain ⟨op',parsed,same⟩ := blind (by intro w eq; rw [ref] at eq; cases eq; exact sees)
        obtain ⟨v',ref',equal⟩ : ∃ v', op'.reference = some v' ∧ v'.plain = v.plain := by
          have := congrArg Instruction.reference same
          simp only [Instruction.plain,ref,Option.map_some] at this
          exact Option.map_eq_some_iff.mp this
        have act (m n : Nat) : effect e m v' n = effect e m v n := by
          change effect e m v'.plain n = effect e m v.plain n
          rw [equal]
        have move (p : Partial) (m : Nat) : remember p m v' = remember p m v := by
          change remember p m v'.plain = remember p m v.plain
          rw [equal]
        have lits : op'.literals = op.literals := (congrArg Instruction.literals same :)
        have cats : op'.categories = op.categories := (congrArg Instruction.categories same :)
        rw [show (instruction e.context c s ((Partial.known (q.over r)).fill {}) 0 0 k).run bs =
          some (op',rest') from parsed]
        dsimp only
        rw [ref',lits,cats]
        dsimp only
        rw [Partial.sees_known,ite_eq_left rfl,act,move]
        split at got
        next => contradiction
        next fit =>
          cases got
          obtain ⟨known,front'⟩ := remember_over front r
            (min e.window (pos+op.literals.length)) v
          rw [known]
          exact ⟨rfl,front'⟩
      next => contradiction

/-- **The exact ring behind a body.** A worker with an unknown ring finds the ring behind its
    body as soon as the ring in front of it is there: the distances that the body has
    recorded and then the newest ones in front. -/
theorem scan_over (flat : c.Flat) (front : q.Front)
    (got : scan e c s q pos k bs = .done (ts,q',rest)) (r : Recent) :
    scan e c s (.known (q.over r)) pos k bs = .done (ts,.known (q'.over r),rest) ∧
      q'.Front := by
  fun_induction scan e c s q pos k bs generalizing ts q' rest with
  | case1 s q pos bs covered =>
    cases got
    exact ⟨by rw [scan];simp [covered],front⟩
  | case2 | case3 | case4 | case6 => contradiction
  | case5 s q pos k bs positive us q₁ s' mid first moves ih =>
    obtain ⟨first',front'⟩ := glance_over flat front first r
    cases more : scan e c s' q₁ (pos+extent us) (k-extent us) mid with
    | invalid | blocked => rw [more] at got; contradiction
    | done x =>
      obtain ⟨vs,q₂,bs'⟩ := x
      obtain ⟨later,last⟩ := ih front' more
      rw [more] at got
      cases got
      exact ⟨scan_cons (Nat.pos_of_ne_zero positive) first' moves later,last⟩

/-- The formal reader has this ring behind the body. -/
theorem run_ring (plain : e.Plain) (flat : c.Flat)
    (reach : min e.window pos = min e.window h.bytes.size)
    (got : scan e c s {} pos k bs = .done (ts,q',rest)) :
    ∃ next, run e c s h k bs = some (next,rest) ∧ Follows e h ts q' next ∧
      next.recent = q'.over h.recent := by
  obtain ⟨same,front⟩ := scan_over flat Partial.front_unknown got h.recent
  have both := scan_run (h := h) (s := s) (k := k) (bs := bs) plain flat
    (Partial.agrees_self h.recent) reach
  rw [show Partial.known h.recent = .known (({} : Partial).over h.recent) from rfl,same] at both
  obtain ⟨next,done,follow⟩ := both
  have ring := (Partial.agrees_known _ _).mp follow.ring
  exact ⟨next,done,⟨ring ▸ Partial.over_agrees front _,follow.text⟩,ring.symm⟩

/-! ## When the contexts are flat -/

theorem many_length {α : Type} {g : Grammar α} {n : Nat} {xs : List α} {bs rest : Bits}
    (got : (Grammar.many g n).run bs = some (xs,rest)) : xs.length = n := by
  induction n generalizing xs bs with
  | zero => cases got; rfl
  | succ n ih =>
    simp only [Grammar.many,Grammar.run_bind] at got
    obtain ⟨⟨x,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨ys,_⟩,more,done⟩ := Option.bind_eq_some_iff.mp got
    cases done
    rw [List.length_cons,ih more]

/-- A meta-block with one literal tree has flat contexts, whatever its number of block
    types is. -/
theorem coding_flat {large : Bool} (got : (coding large).run bs = some ((s,c),rest))
    (one : c.literals.size = 1) : c.Flat := by
  unfold coding at got
  simp only [Grammar.run_bind] at got
  obtain ⟨⟨l,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨trees,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨map,_⟩,contexts,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨books,_⟩,many,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  dsimp only at many contexts got
  split at got
  · cases got
    have single : trees = 1 := by
      rw [← many_length many]
      exact one
    subst single
    cases contexts
    intro kind ctx small
    dsimp only
    by_cases inside : 64*kind < 64*l.size
    · have fits : 64*kind+ctx < 64*l.size := by omega
      rw [Array.getElem?_replicate,Array.getElem?_replicate,ite_eq_left fits,ite_eq_left inside]
    · rw [Array.getElem?_eq_none (by rw [Array.size_replicate];omega),
        Array.getElem?_eq_none (by rw [Array.size_replicate];omega)]
  · contradiction

end ReadAhead
end RCompress.Brotli
