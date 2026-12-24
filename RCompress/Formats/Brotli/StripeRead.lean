import RCompress.Formats.Brotli.ParallelRead
import RCompress.Formats.Zstd.Group

/-!
A stripe read with literal contexts and without the output in front of it.

`ReadAhead` needs flat contexts. An encoder can keep its contexts if it marks where a
worker may start. It divides the input into stripes and keeps two rules. No copy reaches
in front of its stripe, and no distance code refers to an entry of the ring that the
stripe has not set. A marker in front of the stripe claims the number of output bytes
there and the last two of them.

The guarded reader starts with this claim and an unknown ring. It has the bytes that it
has written itself and nothing else of the output. It fails where a rule is broken. The
position decides whether a distance is a copy or names a dictionary word, as in the
serial reader.

`guarded_sound` proves that a stripe that is read in this way is read alike by the serial
reader behind every output for which the claim is true, with every ring. It says nothing
about a wrong claim. `guarded_complete` proves that the guarded reader succeeds if the
claim is true, the serial reader accepts the stripe and the stripe keeps the two rules.
-/
namespace RCompress.Brotli
open Wire LZ

/-! ## An instruction behind the right two bytes -/

variable {t : ContextTables} {c : Coding} {s d : Category} {q : Partial} {r : Recent}
  {bs rest : Bits}

/-- A code that refers to a known entry is read alike with every ring that agrees. -/
theorem distance_sees {p : Distances} {code : Nat} (agree : q.Agrees r)
    (sees : q.sees code) : p.distance (q.fill {}) code = p.distance r code := by
  unfold Distances.distance
  simp only [Partial.short_fill agree sees {}]

theorem reference_sees (agree : q.Agrees r) {m : Command} {ins : Inserted} {v : Reference}
    {next : Category} (sees : q.sees v.tag) :
    (reference t c d (q.fill {}) m ins).run bs = some ((v,next),rest) ↔
      (reference t c d r m ins).run bs = some ((v,next),rest) := by
  rw [reference_run,reference_run]
  cases (distanceCode c d m).run bs with
  | none => exact Iff.rfl
  | some a =>
    obtain ⟨⟨tag,kind⟩,bs⟩ := a
    simp only [Option.bind_some]
    by_cases same : tag = v.tag
    · rw [same,distance_sees agree sees]
    · constructor <;> intro got <;> exfalso
      all_goals
        obtain ⟨⟨n,bs'⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
        obtain ⟨⟨mode,bs''⟩,_,eq⟩ := Option.map_eq_some_iff.mp got
        cases eq
        exact same rfl

/-- **An instruction behind the right two bytes.** Its literals may have contexts. The ring
    has no influence on it if its distance code refers to a known entry. -/
theorem instruction_sees (agree : q.Agrees r) {s : Categories} {x y : UInt8} {k : Nat}
    {op : Instruction} (sees : ∀ v, op.reference = some v → q.sees v.tag) :
    (instruction t c s (q.fill {}) x y k).run bs = some (op,rest) ↔
      (instruction t c s r x y k).run bs = some (op,rest) := by
  unfold instruction
  simp only [Grammar.run_bind]
  cases (command c s.commands).run bs with
  | none => exact Iff.rfl
  | some a =>
    obtain ⟨⟨m,i⟩,bs⟩ := a
    simp only [Option.bind_some]
    by_cases many : m.insert > k
    · simp only [many,↓reduceIte]
    · simp only [many,↓reduceIte,Grammar.run_bind]
      cases (literals t c s.literals x y [] m.insert).run bs with
      | none => exact Iff.rfl
      | some a =>
        obtain ⟨ins,bs⟩ := a
        simp only [Option.bind_some]
        by_cases full : m.insert = k
        · simp only [full,↓reduceIte]
        · simp only [full,↓reduceIte,Grammar.run_bind,Option.bind_eq_some_iff]
          constructor
          all_goals
            rintro ⟨⟨⟨v,next⟩,bs'⟩,got,done⟩
            have known : q.sees v.tag := by
              cases done
              exact sees v rfl
            refine ⟨⟨⟨v,next⟩,bs'⟩,?_,done⟩
          · exact (reference_sees agree known).mp got
          · exact (reference_sees agree known).mpr got

namespace Stripe
open ReadAhead

/-! ## What a worker knows -/

/-- What is said about the output in front of a place: the number of its bytes, the last
    one and the one in front of that. Where there is none, it counts as 0. -/
structure Claim where
  pos : Nat := 0
  newest : UInt8 := 0
  older : UInt8 := 0
  deriving DecidableEq, Repr

/-- The claim behind some more bytes. -/
def Claim.after (m : Claim) (a : Bytes) : Claim :=
  a.foldl (fun m x => ⟨m.pos+1,x,m.newest⟩) m

/-- What is true for the output `h`. -/
def Claim.of (h : Bytes) : Claim := ({} : Claim).after h

theorem Claim.of_append (h a : Bytes) : Claim.of (h++a) = (Claim.of h).after a :=
  List.foldl_append ..

theorem Claim.of_concat (h : Bytes) (x : UInt8) :
    Claim.of (h++[x]) = ⟨(Claim.of h).pos+1,x,(Claim.of h).newest⟩ := Claim.of_append h [x]

theorem Claim.after_pos (m : Claim) (a : Bytes) : (m.after a).pos = m.pos+a.length := by
  induction a generalizing m with
  | nil => rfl
  | cons x a ih =>
    rw [Claim.after,List.foldl_cons,← Claim.after,ih,List.length_cons]
    simp only
    omega

theorem Claim.of_pos (h : Bytes) : (Claim.of h).pos = h.length := by
  rw [Claim.of,Claim.after_pos,Nat.zero_add]

/-- The claim says what the serial reader takes from its history for the contexts. -/
theorem Claim.of_history (h : History) :
    Claim.of h.bytes.toList = ⟨h.bytes.size,h.prior 1,h.prior 2⟩ := by
  obtain ⟨⟨l⟩,r⟩ := h
  have pos := Claim.of_pos l
  rcases List.eq_nil_or_concat l with rfl | ⟨l,x,rfl⟩
  · rfl
  rw [List.concat_eq_append,Claim.of_concat] at pos ⊢
  rcases List.eq_nil_or_concat l with rfl | ⟨l,y,rfl⟩
  · simp [Claim.of,Claim.after,History.prior]
  · rw [List.concat_eq_append,Claim.of_concat] at pos ⊢
    simp only [List.length_append,List.length_cons,List.length_nil] at pos
    simp [History.prior,pos]

/-- What a worker has: the bytes that it has written, and what it knows of the ring. -/
structure Own where
  bytes : Bytes := []
  ring : Partial := {}
  deriving DecidableEq, Repr

/-! ## One command -/

/-- The bytes that a reference stands for, with `pos` bytes in front of the stripe and the
    bytes `a` of the stripe itself. The position decides whether the distance is a copy. A
    copy reads the bytes `a` and no others, so it fails if it reaches in front of them. -/
def fetch (e : Environment) (pos : Nat) (a : Bytes) (v : Reference) (k : Nat) : Option Bytes :=
  (effect e (min e.window (pos+a.length)) v k).bind (LZ.decode e.limits a)

/-- One command of the guarded reader. `m` is the claim, `w` is what the worker has, and k
    bytes of the meta-block are to come. The last two bytes are own ones or claimed. -/
def step (e : Environment) (c : Coding) (m : Claim) (s : Categories) (w : Own) (k : Nat)
    (bs : Bits) : Option (Own × Categories × Bits) :=
  let here := m.after w.bytes
  match (instruction e.context c s (w.ring.fill {}) here.newest here.older k).run bs with
  | none => none
  | some (op,rest) =>
    let text := w.bytes ++ op.literals
    match op.reference with
    | none => some (⟨text,w.ring⟩,op.categories,rest)
    | some v =>
      if w.ring.sees v.tag then
        (fetch e m.pos text v (k-op.literals.length)).map fun out =>
          (⟨text++out,remember w.ring (min e.window (m.pos+text.length)) v⟩,op.categories,rest)
      else none

/-- The serial reader behind the output `front` has written what the worker has written,
    and its ring has the entries that the worker knows. -/
structure Behind (front : Bytes) (w : Own) (h : History) : Prop where
  text : h.bytes.toList = front ++ w.bytes
  ring : w.ring.Agrees h.recent

/-- The two rules of a stripe for one command of the serial reader behind the history `h`.
    The stripe starts behind `start` bytes and has set the known entries of `q`. A distance
    code refers to one of these. A copy does not reach in front of the stripe. -/
def Obeys (e : Environment) (start : Nat) (q : Partial) (h : History) (op : Instruction) : Prop :=
  ∀ v, op.reference = some v → q.sees v.tag ∧
    (v.distance ≤ min e.window (h.bytes.size+op.literals.length) →
      start+v.distance ≤ h.bytes.size+op.literals.length)

/-- The entries of the ring that the stripe has set behind the command. -/
def learned (e : Environment) (q : Partial) (h : History) (op : Instruction) : Partial :=
  match op.reference with
  | none => q
  | some v => remember q (min e.window (h.bytes.size+op.literals.length)) v

variable {e : Environment} {c : Coding} {s s' : Categories} {w w' : Own} {front : Bytes}
  {h next : History} {k : Nat} {bs rest : Bits} {op : Instruction} {m : Claim}

theorem Behind.size (same : Behind front w h) :
    h.bytes.size = front.length+w.bytes.length := by
  have := congrArg List.length same.text
  rwa [Array.length_toList,List.length_append] at this

theorem Behind.claim (same : Behind front w h) :
    (Claim.of front).after w.bytes = ⟨h.bytes.size,h.prior 1,h.prior 2⟩ := by
  rw [← Claim.of_append,← same.text,Claim.of_history]

/-- A copy that does not reach in front of the bytes `h` needs no others. -/
theorem copy_inside {g h out : Bytes} {d : Nat} (near : d ≤ h.length) (ok : Copy (g++h) d out) :
    Copy h d out := by
  refine ⟨ok.1,near,fun i live => ?_⟩
  rw [ok.2.2 i live,List.append_assoc,List.length_append,List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem effect_cases {m : Nat} {v : Reference} {ts : List Token}
    (got : effect e m v k = some ts) :
    (v.distance ≤ m ∧ ts = [.copy v.distance v.length]) ∨
      (m < v.distance ∧ ∃ word : Bytes, ts = word.map .lit) := by
  unfold effect at got
  split at got
  · contradiction
  split at got
  next near =>
    split at got
    · cases got; exact .inl ⟨near,rfl⟩
    · contradiction
  next far =>
    split at got
    · obtain ⟨word,_,got⟩ := Option.bind_eq_some_iff.mp got
      split at got
      · cases got; exact .inr ⟨Nat.lt_of_not_ge far,word,rfl⟩
      · contradiction
    · contradiction

variable {v : Reference} {a out : Bytes}

/-- A copy that reaches in front of the stripe fails. -/
theorem fetch_front {pos : Nat} (near : v.distance ≤ min e.window (pos+a.length))
    (front : a.length < v.distance) : fetch e pos a v k = none := by
  cases got : fetch e pos a v k with
  | none => rfl
  | some out =>
    obtain ⟨ts,effects,run⟩ := Option.bind_eq_some_iff.mp got
    rcases effect_cases effects with ⟨_,rfl⟩ | ⟨beyond,_⟩
    · obtain ⟨_,_,first,_⟩ := expands_cons.mp (LZ.decode_iff.mp run)
      have := first.2.2.2.1
      omega
    · omega

/-- What a worker fetches is what the serial reader copies, and the copy does not reach in
    front of the stripe. -/
theorem fetch_sound (plain : e.Plain) (text : h.bytes.toList = front ++ a)
    {q : Partial} (agree : q.Agrees h.recent) (low : 2 ≤ v.length) (high : v.length ≤ 16779333)
    (got : fetch e front.length a v k = some out) :
    ∃ next, copy e h v k = some next ∧ next.bytes.toList = h.bytes.toList ++ out ∧
      (remember q (h.available e.window) v).Agrees next.recent ∧
      (v.distance ≤ h.available e.window → v.distance ≤ a.length) := by
  have reach : h.available e.window = min e.window (front.length+a.length) := by
    rw [History.available,← Array.length_toList,text,List.length_append]
  obtain ⟨ts,effects,run⟩ := Option.bind_eq_some_iff.mp got
  have both := copy_effect plain agree low high k
  rw [reach,effects] at both
  obtain ⟨next,done,follow⟩ := both
  obtain ⟨out',eq,serial⟩ := follow.text
  have own := LZ.decode_iff.mp run
  have older := own.older front
  rw [← text] at older
  cases serial.unique older
  rw [reach]
  refine ⟨next,done,eq,follow.ring,fun near => ?_⟩
  rcases effect_cases effects with ⟨_,rfl⟩ | ⟨beyond,_⟩
  · obtain ⟨_,_,first,_⟩ := expands_cons.mp own
    exact first.2.2.2.1
  · omega

/-- The other direction. -/
theorem fetch_complete (plain : e.Plain) (text : h.bytes.toList = front ++ a)
    {q : Partial} (agree : q.Agrees h.recent) (low : 2 ≤ v.length) (high : v.length ≤ 16779333)
    (inside : v.distance ≤ h.available e.window → v.distance ≤ a.length)
    (done : copy e h v k = some next) :
    ∃ out, fetch e front.length a v k = some out ∧ next.bytes.toList = h.bytes.toList ++ out ∧
      (remember q (h.available e.window) v).Agrees next.recent := by
  have reach : h.available e.window = min e.window (front.length+a.length) := by
    rw [History.available,← Array.length_toList,text,List.length_append]
  have both := copy_effect plain agree low high k
  rw [reach] at both inside ⊢
  cases effects : effect e (min e.window (front.length+a.length)) v k with
  | none => rw [effects,done] at both; contradiction
  | some ts =>
    rw [effects] at both
    obtain ⟨_,same,follow⟩ := both
    rw [done] at same
    cases same
    obtain ⟨out,eq,serial⟩ := follow.text
    refine ⟨out,?_,eq,follow.ring⟩
    rw [fetch,effects,Option.bind_some,LZ.decode_iff]
    rw [text] at serial
    rcases effect_cases effects with ⟨near,rfl⟩ | ⟨_,word,rfl⟩
    · obtain ⟨_,_,first,last,rfl⟩ := expands_cons.mp serial
      cases last
      exact .cons ⟨first.1,first.2.1,copy_inside (inside near) first.2.2⟩ (.nil _)
    · cases serial.unique (LZ.literals ..)
      exact LZ.literals ..

/-- **One command that the worker reads.** The serial reader reads the same command and does
    the same. The command keeps both rules. -/
theorem step_sound (plain : e.Plain) (same : Behind front w h)
    (got : step e c (.of front) s w k bs = some (w',s',rest)) :
    ∃ op next, (plan e c s h k).run bs = some (op,rest) ∧ op.categories = s' ∧
      issue e h k op = some next ∧ Obeys e front.length w.ring h op ∧
      w'.ring = learned e w.ring h op ∧ Behind front w' next := by
  unfold step at got
  rw [same.claim] at got
  dsimp only at got
  split at got
  · contradiction
  next op tail read =>
    have size := same.size
    split at got
    next ref =>
      cases got
      refine ⟨op,h.put op.literals,(instruction_sees same.ring (by simp [ref])).mp read,rfl,
        by rw [issue,ref],by simp [Obeys,ref],by rw [learned,ref],?_,same.ring⟩
      rw [History.put_list,same.text,List.append_assoc]
    next v ref =>
      split at got
      next sees =>
        have real := (instruction_sees same.ring
          (by intro u eq; rw [ref] at eq; cases eq; exact sees)).mp read
        obtain ⟨low,high⟩ := copy_range read ref
        obtain ⟨out,bytes,eq⟩ := Option.map_eq_some_iff.mp got
        cases eq
        rw [Claim.of_pos] at bytes
        obtain ⟨next,done,text,ring,near⟩ := fetch_sound (h := h.put op.literals) plain
          (by rw [History.put_list,same.text,List.append_assoc]) same.ring low high bytes
        have reach : (h.put op.literals).available e.window =
            min e.window (h.bytes.size+op.literals.length) := by
          simp [History.available,History.put]
        have place : (Claim.of front).pos+(w.bytes++op.literals).length =
            h.bytes.size+op.literals.length := by
          rw [Claim.of_pos,List.length_append,size,Nat.add_assoc]
        rw [reach] at ring near
        rw [place]
        refine ⟨op,next,real,rfl,by rw [issue,ref]; exact done,?_,by rw [learned,ref],?_,ring⟩
        · intro u eq
          rw [ref] at eq
          cases eq
          refine ⟨sees,fun le => ?_⟩
          have := near le
          rw [List.length_append] at this
          omega
        · rw [text,History.put_list,same.text]
          simp only [List.append_assoc]
      next => contradiction

/-- **One command that keeps both rules.** The worker reads it if the serial reader does. -/
theorem step_complete (plain : e.Plain) (same : Behind front w h)
    (parsed : (plan e c s h k).run bs = some (op,rest)) (issued : issue e h k op = some next)
    (obeys : Obeys e front.length w.ring h op) :
    ∃ w', step e c (.of front) s w k bs = some (w',op.categories,rest) ∧
      w'.ring = learned e w.ring h op ∧ Behind front w' next := by
  have size := same.size
  have read := (instruction_sees same.ring fun v ref => (obeys v ref).1).mpr parsed
  unfold step
  rw [same.claim]
  dsimp only
  rw [read]
  dsimp only
  unfold learned issue at *
  cases ref : op.reference with
  | none =>
    rw [ref] at issued
    cases issued
    refine ⟨_,rfl,rfl,?_,same.ring⟩
    rw [History.put_list,same.text,List.append_assoc]
  | some v =>
    rw [ref] at issued
    dsimp only at issued ⊢
    obtain ⟨sees,near⟩ := obeys v ref
    obtain ⟨low,high⟩ := copy_range read ref
    have reach : (h.put op.literals).available e.window =
        min e.window (h.bytes.size+op.literals.length) := by
      simp [History.available,History.put]
    obtain ⟨out,bytes,text,ring⟩ := fetch_complete (h := h.put op.literals) (front := front)
      (a := w.bytes++op.literals) plain
      (by rw [History.put_list,same.text,List.append_assoc]) same.ring low high
      (by
        intro le
        have := near (reach ▸ le)
        rw [List.length_append]
        omega) issued
    have place : (Claim.of front).pos+(w.bytes++op.literals).length =
        h.bytes.size+op.literals.length := by
      rw [Claim.of_pos,List.length_append,size,Nat.add_assoc]
    rw [reach] at ring
    rw [ite_eq_left sees,place,Claim.of_pos,bytes]
    refine ⟨_,rfl,rfl,?_,ring⟩
    rw [text,History.put_list,same.text]
    simp only [List.append_assoc]

theorem step_consumed (got : step e c m s w k bs = some (w',s',rest)) :
    rest.length ≤ bs.length := by
  unfold step at got
  dsimp only at got
  split at got
  · contradiction
  next op tail read =>
    have short := Grammar.consumed read
    split at got
    · cases got; exact short
    · split at got
      · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp got
        cases eq
        exact short
      · contradiction

/-- A command that writes nothing leaves the worker as it is. -/
theorem step_silent (got : step e c m s w k bs = some (w',s',rest))
    (silent : w'.bytes.length = w.bytes.length) : w' = w := by
  unfold step at got
  dsimp only at got
  split at got
  · contradiction
  next op tail read =>
    split at got
    · cases got
      have none_ : op.literals = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_append] at silent; omega)
      rw [none_,List.append_nil]
    next v ref =>
      split at got
      · obtain ⟨out,bytes,eq⟩ := Option.map_eq_some_iff.mp got
        cases eq
        simp only [List.length_append] at silent
        have none_ : op.literals = [] := List.length_eq_zero_iff.mp (by omega)
        have empty : out = [] := List.length_eq_zero_iff.mp (by omega)
        obtain ⟨ts,effects,run⟩ := Option.bind_eq_some_iff.mp bytes
        have far : ¬v.distance ≤ min e.window (m.pos+(w.bytes++op.literals).length) := by
          intro near
          rcases effect_cases effects with ⟨_,rfl⟩ | ⟨beyond,_⟩
          · have size := expands_extent (LZ.decode_iff.mp run)
            have := (copy_range read ref).1
            simp [empty,extent,Token.size] at size
            omega
          · omega
        rw [remember,ite_eq_right far,none_,empty,List.append_nil,List.append_nil]
      · contradiction

/-! ## The body of a meta-block -/

/-- The body of a meta-block with k bytes to come. -/
def body (e : Environment) (c : Coding) (m : Claim) (s : Categories) (w : Own) (k : Nat)
    (bs : Bits) : Option (Own × Bits) :=
  if k = 0 then if s.covered then some (w,bs) else none
  else
    match _got : step e c m s w k bs with
    | none => none
    | some (w',s',rest) =>
      if progress w.bytes.length w'.bytes.length s s' bs rest then
        body e c m s' w' (k-(w'.bytes.length-w.bytes.length)) rest
      else none
termination_by (k+bs.length,s.rank)
decreasing_by
  have short := step_consumed _got
  have move := progress_iff.mp (by assumption :
    progress w.bytes.length w'.bytes.length s s' bs rest = true)
  by_cases less : k-(w'.bytes.length-w.bytes.length)+rest.length < k+bs.length
  · exact Prod.Lex.left _ _ less
  · have eq : k-(w'.bytes.length-w.bytes.length)+rest.length = k+bs.length := by omega
    rw [eq]
    exact Prod.Lex.right _ (by omega)

/-- The body of a meta-block in the serial reader, as in `Brotli.Body`, where every command
    keeps both rules. The stripe starts behind `start` bytes and has set the entries `q` in
    front of the body and `q'` behind it. -/
inductive KeptBody (e : Environment) (c : Coding) (start : Nat) :
    Categories → Partial → History → Nat → Partial → History → Bits → Prop where
  | endBlock {s : Categories} {q : Partial} {h : History} :
    s.covered = true → KeptBody e c start s q h 0 q h []
  | command {s : Categories} {q q' : Partial} {h mid next : History} {k : Nat} {op : Instruction}
    {a b : Bits} :
    0 < k → (plan e c s h k).accepts op a → op.sized →
    Applies e h op mid → mid.bytes.size ≤ h.bytes.size+k → Obeys e start q h op →
    KeptBody e c start op.categories (learned e q h op) mid
      (k-(mid.bytes.size-h.bytes.size)) q' next b →
    KeptBody e c start s q h k q' next (a++b)

/-- It is a body of the format. -/
theorem KeptBody.serial {start : Nat} {q q' : Partial}
    (ok : KeptBody e c start s q h k q' next bs) : Body e c s h k next bs := by
  induction ok with
  | endBlock covered => exact .endBlock covered
  | command positive cmd sized action limit _ _ ih =>
    exact .command positive cmd sized action limit ih

theorem body_sound (plain : e.Plain) (same : Behind front w h)
    (got : body e c (.of front) s w k bs = some (w',rest)) :
    ∃ next bits, KeptBody e c front.length s w.ring h k w'.ring next bits ∧ bs = bits++rest ∧
      Behind front w' next := by
  generalize claim : Claim.of front = m at got
  fun_induction body e c m s w k bs generalizing h w' rest with
  | case1 s w bs covered => cases got; exact ⟨h,[],.endBlock covered,rfl,same⟩
  | case2 | case3 | case5 => contradiction
  | case4 s w k bs positive w₁ s₁ mid first moves ih =>
    subst claim
    obtain ⟨op,next₁,parsed,rfl,issued,obeys,ring,same₁⟩ := step_sound plain same first
    obtain ⟨a,cmd,rfl⟩ := (Grammar.run_iff ..).mp parsed
    obtain ⟨action,limit⟩ := (issue_iff (insertion_gate parsed).1).mp issued
    obtain ⟨next,b,later,rfl,last⟩ := ih same₁ got
    have one := same.size
    have two := same₁.size
    rw [ring,show k-(w₁.bytes.length-w.bytes.length) = k-(next₁.bytes.size-h.bytes.size) by
      omega] at later
    exact ⟨next,a++b,.command (Nat.pos_of_ne_zero positive) cmd (always_sized parsed) action
      limit obeys later,(List.append_assoc ..).symm,last⟩

/-- The program of the serial reader returns the same. -/
theorem body_run (plain : e.Plain) (same : Behind front w h)
    (got : body e c (.of front) s w k bs = some (w',rest)) :
    ∃ next, run e c s h k bs = some (next,rest) ∧ Behind front w' next := by
  obtain ⟨next,bits,kept,eq,same'⟩ := body_sound plain same got
  exact ⟨next,run_iff.mpr ⟨bits,kept.serial,eq⟩,same'⟩

/-- One command and the rest of the body. -/
theorem body_cons {m : Claim} {w'' : Own} {mid : Bits} (positive : 0 < k)
    (first : step e c m s w k bs = some (w',s',mid))
    (moves : progress w.bytes.length w'.bytes.length s s' bs mid = true)
    (later : body e c m s' w' (k-(w'.bytes.length-w.bytes.length)) mid = some (w'',rest)) :
    body e c m s w k bs = some (w'',rest) := by
  rw [body,ite_eq_right (by omega)]
  split
  next got => rw [first] at got; contradiction
  next got =>
    rw [first] at got
    cases got
    rw [ite_eq_left moves,later]

theorem body_complete (plain : e.Plain) {q q' : Partial} {bits : Bits}
    (spec : KeptBody e c front.length s q h k q' next bits) (same : Behind front w h)
    (ring : w.ring = q) (rest : Bits) :
    ∃ w', body e c (.of front) s w k (bits++rest) = some (w',rest) ∧ w'.ring = q' ∧
      Behind front w' next := by
  induction spec generalizing w with
  | endBlock covered => exact ⟨w,by rw [body]; simp [covered],ring,same⟩
  | @command s q q' h mid next k op a b positive cmd sized action limit obeys _ ih =>
    subst ring
    have parsed := Grammar.run_append _ cmd (b++rest)
    have issued := (issue_iff (insertion_gate parsed).1).mpr ⟨action,limit⟩
    obtain ⟨w₁,first,ring₁,same₁⟩ := step_complete plain same parsed issued obeys
    obtain ⟨w₂,later,ring₂,last⟩ := ih same₁ ring₁
    have one := same.size
    have two := same₁.size
    refine ⟨w₂,?_,ring₂,last⟩
    rw [List.append_assoc]
    rw [show k-(mid.bytes.size-h.bytes.size) = k-(w₁.bytes.length-w.bytes.length) by
      omega] at later
    by_cases moves : progress w.bytes.length w₁.bytes.length s op.categories
        (a++(b++rest)) (b++rest) = true
    · exact body_cons positive first moves later
    · have stuck := mt progress_iff.mpr moves
      have grown := action.grows
      simp only [List.length_append] at stuck
      have zero : a = [] := List.length_eq_zero_iff.mp (by omega)
      have still : w₁.bytes.length = w.bytes.length := by omega
      subst a
      obtain ⟨_,eq⟩ := unchanged cmd action (by omega) sized
      have cats : op.categories = s := eq.resolve_right (by omega)
      rw [step_silent first still,cats,Nat.sub_self,Nat.sub_zero] at later
      exact later

theorem body_consumed (got : body e c m s w k bs = some (w',rest)) :
    rest.length ≤ bs.length := by
  fun_induction body e c m s w k bs generalizing w' rest with
  | case1 => cases got; exact Nat.le_refl _
  | case2 | case3 | case5 => contradiction
  | case4 s w k bs _ w₁ s₁ mid first _ ih =>
    exact Nat.le_trans (ih got) (step_consumed first)

/-! ## A meta-block -/

/-- The payload of a meta-block. `bit` is the position of its first bit in the stream. -/
def payload (e : Environment) (m : Claim) (bit : Nat) (w : Own) (kind : Kind) (bs : Bits) :
    Option (Own × Bits) :=
  match kind with
  | .done => some (w,bs)
  | .metadata n => ((alignedLiteral bit n).run bs).map fun (_,rest) => (w,rest)
  | .raw n => ((alignedLiteral bit n).run bs).map fun (raw,rest) => (⟨w.bytes++raw,w.ring⟩,rest)
  | .coded n => ((coding e.large).run bs).bind fun ((s,c),rest) => body e c m s w n rest

/-- One meta-block: whether it is the last one of the stream, what the worker has behind it,
    and the rest of the bits. -/
def block (e : Environment) (m : Claim) (bit : Nat) (w : Own) (bs : Bits) :
    Option (Bool × Own × Bits) :=
  (header.run bs).bind fun (head,rest) =>
    (payload e m (bit+(bs.length-rest.length)) w head.kind rest).map fun x => (head.last,x)

/-- The payload of a meta-block in the serial reader. The commands keep both rules. Raw
    bytes and metadata have none. -/
inductive KeptPayload (e : Environment) (start bit : Nat) (q : Partial) (h : History) :
    Kind → Partial → History → Bits → Prop where
  | empty : KeptPayload e start bit q h .done q h []
  | skip {n : Nat} {raw : Bytes} {bits : Bits} : (alignedLiteral bit n).accepts raw bits →
      KeptPayload e start bit q h (.metadata n) q h bits
  | literals {n : Nat} {raw : Bytes} {bits : Bits} : (alignedLiteral bit n).accepts raw bits →
      KeptPayload e start bit q h (.raw n) q (h.put raw) bits
  | commands {n : Nat} {s : Categories} {c : Coding} {q' : Partial} {next : History}
      {a b : Bits} : (coding e.large).accepts (s,c) a → KeptBody e c start s q h n q' next b →
      KeptPayload e start bit q h (.coded n) q' next (a++b)

/-- A meta-block in the serial reader that keeps both rules. -/
inductive KeptBlock (e : Environment) (start bit : Nat) (q : Partial) (h : History) :
    Bool → Partial → History → Bits → Prop where
  | block {head : Header} {a b : Bits} {q' : Partial} {next : History} : header.accepts head a →
      KeptPayload e start (bit+a.length) q h head.kind q' next b →
      KeptBlock e start bit q h head.last q' next (a++b)

variable {bit start : Nat} {q q' : Partial} {kind : Kind} {last : Bool} {bits : Bits}

/-- It is a meta-block of the format. -/
theorem KeptBlock.serial (ok : KeptBlock e start bit q h last q' next bits) :
    MetaBlock e bit h last next bits := by
  obtain ⟨spec,load⟩ := ok
  rename_i head _ _
  obtain ⟨last,kind⟩ := head
  refine .block spec ?_
  cases load with
  | empty => exact .empty
  | skip raw => exact .skip raw
  | literals raw => exact .literals raw
  | commands books run => exact .commands ⟨_,_,_,_,books,run.serial,rfl⟩

theorem payload_sound (plain : e.Plain) (same : Behind front w h)
    (got : payload e (.of front) bit w kind bs = some (w',rest)) :
    ∃ next bits, KeptPayload e front.length bit w.ring h kind w'.ring next bits ∧
      bs = bits++rest ∧ Behind front w' next := by
  unfold payload at got
  cases kind with
  | done => cases got; exact ⟨h,[],.empty,rfl,same⟩
  | metadata n =>
    obtain ⟨⟨raw,_⟩,read,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    obtain ⟨a,spec,rfl⟩ := (Grammar.run_iff ..).mp read
    exact ⟨h,a,.skip spec,rfl,same⟩
  | raw n =>
    obtain ⟨⟨raw,_⟩,read,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    obtain ⟨a,spec,rfl⟩ := (Grammar.run_iff ..).mp read
    exact ⟨h.put raw,a,.literals spec,rfl,
      by rw [History.put_list,same.text,List.append_assoc],same.ring⟩
  | coded n =>
    obtain ⟨⟨⟨s,c⟩,tail⟩,read,run⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,books,rfl⟩ := (Grammar.run_iff ..).mp read
    obtain ⟨next,b,spec,rfl,same'⟩ := body_sound plain same run
    exact ⟨next,a++b,.commands books spec,(List.append_assoc ..).symm,same'⟩

theorem payload_complete (plain : e.Plain)
    (spec : KeptPayload e front.length bit q h kind q' next bits) (same : Behind front w h)
    (ring : w.ring = q) (rest : Bits) :
    ∃ w', payload e (.of front) bit w kind (bits++rest) = some (w',rest) ∧ w'.ring = q' ∧
      Behind front w' next := by
  unfold payload
  cases spec with
  | empty => exact ⟨w,rfl,ring,same⟩
  | skip raw =>
    dsimp only
    rw [Grammar.run_append _ raw]
    exact ⟨w,rfl,ring,same⟩
  | literals raw =>
    dsimp only
    rw [Grammar.run_append _ raw]
    exact ⟨_,rfl,ring,by rw [History.put_list,same.text,List.append_assoc],same.ring⟩
  | commands books run =>
    dsimp only
    rw [List.append_assoc,Grammar.run_append _ books]
    exact body_complete plain run same ring rest

theorem block_sound (plain : e.Plain) (same : Behind front w h)
    (got : block e (.of front) bit w bs = some (last,w',rest)) :
    ∃ next bits, KeptBlock e front.length bit w.ring h last w'.ring next bits ∧
      bs = bits++rest ∧ Behind front w' next := by
  obtain ⟨⟨head,tail⟩,read,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,load,eq⟩ := Option.map_eq_some_iff.mp more
  cases eq
  obtain ⟨a,spec,rfl⟩ := (Grammar.run_iff ..).mp read
  rw [List.length_append,Nat.add_sub_cancel] at load
  obtain ⟨next,b,kept,rfl,same'⟩ := payload_sound plain same load
  exact ⟨next,a++b,.block spec kept,(List.append_assoc ..).symm,same'⟩

theorem block_complete (plain : e.Plain)
    (spec : KeptBlock e front.length bit q h last q' next bits) (same : Behind front w h)
    (ring : w.ring = q) (rest : Bits) :
    ∃ w', block e (.of front) bit w (bits++rest) = some (last,w',rest) ∧ w'.ring = q' ∧
      Behind front w' next := by
  obtain ⟨head,load⟩ := spec
  obtain ⟨w',done,ring',same'⟩ := payload_complete plain load same ring rest
  refine ⟨w',?_,ring',same'⟩
  unfold block
  rw [List.append_assoc,Grammar.run_append _ head,Option.bind_some]
  dsimp only
  rw [List.length_append,Nat.add_sub_cancel,done]
  rfl

theorem block_consumed (got : block e m bit w bs = some (last,w',rest)) :
    rest.length < bs.length := by
  obtain ⟨⟨head,tail⟩,read,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,load,eq⟩ := Option.map_eq_some_iff.mp more
  cases eq
  obtain ⟨a,spec,rfl⟩ := (Grammar.run_iff ..).mp read
  have := header_progress spec
  suffices rest.length ≤ tail.length by rw [List.length_append]; omega
  unfold payload at load
  split at load
  · cases load; exact Nat.le_refl _
  · obtain ⟨⟨_,_⟩,read,eq⟩ := Option.map_eq_some_iff.mp load
    cases eq
    exact Grammar.consumed read
  · obtain ⟨⟨_,_⟩,read,eq⟩ := Option.map_eq_some_iff.mp load
    cases eq
    exact Grammar.consumed read
  · obtain ⟨⟨⟨_,_⟩,_⟩,read,run⟩ := Option.bind_eq_some_iff.mp load
    exact Nat.le_trans (body_consumed run) (Grammar.consumed read)

/-! ## A stripe -/

/-- The guarded reader. It reads the meta-blocks of its bits and stops behind the last one of
    the stream, or where its bits end. In the second case it has used all of them. -/
def read (e : Environment) (m : Claim) (bit : Nat) (w : Own) (bs : Bits) :
    Option (Bool × Own × Bits) :=
  if bs = [] then some (false,w,[])
  else
    match _got : block e m bit w bs with
    | none => none
    | some (true,w',rest) => some (true,w',rest)
    | some (false,w',rest) => read e m (bit+(bs.length-rest.length)) w' rest
termination_by bs.length
decreasing_by exact block_consumed _got

/-- The meta-blocks of a stripe in the serial reader. The first argument says whether the
    last meta-block of the stream is among them. -/
def Serial (e : Environment) : Bool → Nat → History → History → Bits → Prop
  | false => Lead e
  | true => Sequence e

/-- The meta-blocks of a stripe in the serial reader where every command keeps both rules.
    The stripe starts behind `start` bytes of the output. Behind the history `h` it has set
    the entries `q` of the ring, and `q'` at its end. -/
inductive Kept (e : Environment) (start : Nat) :
    Bool → Nat → Partial → History → Partial → History → Bits → Prop where
  | none {bit : Nat} {q : Partial} {h : History} : Kept e start false bit q h q h []
  | last {bit : Nat} {q q' : Partial} {h next : History} {a : Bits} :
      KeptBlock e start bit q h true q' next a → Kept e start true bit q h q' next a
  | more {last : Bool} {bit : Nat} {q q₁ q' : Partial} {h mid next : History} {a b : Bits} :
      KeptBlock e start bit q h false q₁ mid a →
      Kept e start last (bit+a.length) q₁ mid q' next b →
      Kept e start last bit q h q' next (a++b)

/-- They are meta-blocks of the format. -/
theorem Kept.serial (ok : Kept e start last bit q h q' next bits) :
    Serial e last bit h next bits := by
  induction ok with
  | none => exact Lead.none
  | last block => exact Sequence.last block.serial
  | @more last _ _ _ _ _ _ _ _ _ first _ ih =>
    cases last with
    | false => exact Lead.more first.serial ih
    | true => exact Sequence.more first.serial ih

theorem read_sound (plain : e.Plain) (same : Behind front w h)
    (got : read e (.of front) bit w bs = some (last,w',rest)) :
    ∃ next bits, Kept e front.length last bit w.ring h w'.ring next bits ∧
      bs = bits++rest ∧ (last = false → rest = []) ∧ Behind front w' next := by
  generalize claim : Claim.of front = m at got
  fun_induction read e m bit w bs generalizing h w' rest with
  | case1 => cases got; exact ⟨h,[],.none,rfl,fun _ => rfl,same⟩
  | case2 => contradiction
  | case3 bit w bs _ w₁ tail first =>
    subst claim
    cases got
    obtain ⟨next,a,spec,eq,same'⟩ := block_sound plain same first
    exact ⟨next,a,.last spec,eq,by simp,same'⟩
  | case4 bit w bs _ w₁ tail first ih =>
    subst claim
    obtain ⟨mid,a,spec,rfl,same₁⟩ := block_sound plain same first
    obtain ⟨next,b,later,rfl,ends,same'⟩ := ih same₁ got
    rw [List.length_append,Nat.add_sub_cancel] at later
    exact ⟨next,a++b,.more spec later,(List.append_assoc ..).symm,ends,same'⟩

theorem read_complete (plain : e.Plain)
    (spec : Kept e front.length last bit q h q' next bits) (same : Behind front w h)
    (ring : w.ring = q) (rest : Bits) (ends : last = false → rest = []) :
    ∃ w', read e (.of front) bit w (bits++rest) = some (last,w',rest) ∧ w'.ring = q' ∧
      Behind front w' next := by
  induction spec generalizing w with
  | none =>
    cases ends rfl
    exact ⟨w,by rw [read]; rfl,ring,same⟩
  | @last bit _ _ _ _ a block =>
    obtain ⟨w',done,ring',same'⟩ := block_complete plain block same ring rest
    refine ⟨w',?_,ring',same'⟩
    have some_ : a++rest ≠ [] := by
      have := block.serial.progress
      intro none_
      rw [(List.append_eq_nil_iff.mp none_).1] at this
      exact absurd this (Nat.lt_irrefl 0)
    rw [read,ite_eq_right some_]
    split
    next none_ => rw [done] at none_; contradiction
    next got => rw [done] at got; cases got; rfl
    next got => rw [done] at got; cases got
  | @more last bit _ _ _ _ _ _ a b block _ ih =>
    obtain ⟨w₁,first,ring₁,same₁⟩ := block_complete plain block same ring (b++rest)
    obtain ⟨w',later,ring',same'⟩ := ih same₁ ring₁ ends
    refine ⟨w',?_,ring',same'⟩
    have some_ : a++(b++rest) ≠ [] := by
      have := block.serial.progress
      intro none_
      rw [(List.append_eq_nil_iff.mp none_).1] at this
      exact absurd this (Nat.lt_irrefl 0)
    rw [List.append_assoc,read,ite_eq_right some_]
    split
    next none_ => rw [first] at none_; contradiction
    next got => rw [first] at got; cases got
    next got =>
      rw [first] at got
      cases got
      rw [List.length_append,Nat.add_sub_cancel]
      exact later

/-! ## Main statements -/

/-- **A stripe that the guarded reader reads.** Let the worker start with a claim and some
    known entries of the ring, and let it return its bytes and its ring. Take any output `h`
    for which the claim is true, and any ring that agrees with the known entries. The serial
    reader behind them reads the same bits as meta-blocks of the format and ends at the same
    bit. Its output is `h` and then the bytes of the worker, and its ring has the entries
    that the worker knows. Literal contexts are allowed. -/
theorem guarded_sound (plain : e.Plain) (claim : m = .of h.bytes.toList)
    (agree : q.Agrees h.recent) (got : read e m bit ⟨[],q⟩ bs = some (last,w,rest)) :
    ∃ next bits, Serial e last bit h next bits ∧ bs = bits++rest ∧
      next.bytes.toList = h.bytes.toList++w.bytes ∧ w.ring.Agrees next.recent := by
  subst claim
  obtain ⟨next,bits,kept,eq,_,same⟩ := read_sound plain
    (⟨(List.append_nil _).symm,agree⟩ : Behind h.bytes.toList ⟨[],q⟩ h) got
  exact ⟨next,bits,kept.serial,eq,same.text,same.ring⟩

/-- **When the guarded reader succeeds.** Let the claim be true, and let the serial reader
    accept the bits as a stripe that keeps both rules. Every copy stays behind the start of
    the stripe, and every distance code refers to an entry of the ring that the stripe has set
    or that the worker has known from the start. Then the guarded reader reads the stripe with
    the same result. -/
theorem guarded_complete (plain : e.Plain) (claim : m = .of h.bytes.toList)
    (agree : q.Agrees h.recent) (kept : Kept e h.bytes.size last bit q h q' next bits)
    (rest : Bits) (ends : last = false → rest = []) :
    ∃ out, read e m bit ⟨[],q⟩ (bits++rest) = some (last,⟨out,q'⟩,rest) ∧
      next.bytes.toList = h.bytes.toList++out ∧ q'.Agrees next.recent := by
  subst claim
  rw [← Array.length_toList] at kept
  obtain ⟨⟨out,ring⟩,done,rfl,same⟩ := read_complete plain kept
    (⟨(List.append_nil _).symm,agree⟩ : Behind h.bytes.toList ⟨[],q⟩ h) rfl rest ends
  exact ⟨out,done,same.text,same.ring⟩

/-- **The rules are exactly what the guarded reader needs.** With a true claim it accepts the
    stripes that keep both rules and no others. -/
theorem guarded_iff (plain : e.Plain) (claim : m = .of h.bytes.toList)
    (agree : q.Agrees h.recent) :
    (∃ out, read e m bit ⟨[],q⟩ bs = some (last,⟨out,q'⟩,rest)) ↔
      ∃ next bits, Kept e h.bytes.size last bit q h q' next bits ∧ bs = bits++rest ∧
        (last = false → rest = []) := by
  constructor
  · rintro ⟨out,got⟩
    subst claim
    obtain ⟨next,bits,kept,eq,ends,_⟩ := read_sound plain
      (⟨(List.append_nil _).symm,agree⟩ : Behind h.bytes.toList ⟨[],q⟩ h) got
    rw [Array.length_toList] at kept
    exact ⟨next,bits,kept,eq,ends⟩
  · rintro ⟨next,bits,kept,rfl,ends⟩
    obtain ⟨out,done,_⟩ := guarded_complete plain claim agree kept rest ends
    exact ⟨out,done⟩

end Stripe
end RCompress.Brotli
