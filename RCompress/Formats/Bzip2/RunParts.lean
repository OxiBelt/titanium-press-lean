import RCompress.Formats.Bzip2.RunTokens
import RCompress.Core.TreeScan

/-!
Workers of the first step.

The blocks of the encoder end at multiples of M in the encoded data, and a run may
cross from one part of the input into the next. A worker reports its part in five
numbers: the first run, the last run and the size of what is between them. These
reports combine associatively. The combined report of all parts in front of a
place is the state of the serial scan at that place. A worker that starts there
returns the serial block, and it may stop as soon as a token starts behind the
block.
-/
namespace RCompress.Bzip2

/-! ## The state of the scan -/

/-- The token in progress after one more byte. -/
def step (s : Option Token) (b : UInt8) : Option Token :=
  match s with
  | none => some ⟨0,b,1⟩
  | some s =>
    some (if b = s.byte ∧ s.count < 255 then {s with count := s.count+1} else ⟨s.stop,b,1⟩)

/-- The token in progress behind some input. -/
def state (xs : List UInt8) : Option Token := xs.foldl step none

/-- Encode the rest of the input from any state. -/
def resume : Option Token → List UInt8 → List Token
  | none, xs => tokens xs
  | some s, xs => scan s xs

/-- The token that ends in front of one more byte. -/
def ended (s : Option Token) (b : UInt8) : List Token :=
  match s with
  | none => []
  | some s => if b = s.byte ∧ s.count < 255 then [] else [s]

/-- The tokens that end inside some input. -/
def closed (s : Option Token) : List UInt8 → List Token
  | [] => []
  | b::rest => ended s b++closed (step s b) rest

/-- Where the token in progress starts in the encoded data. -/
def front : Option Token → Nat
  | none => 0
  | some s => s.offset

variable {s : Option Token} {xs ys zs : List UInt8} {ts us : List Token} {o lo hi : Nat}

theorem resume_append (s : Option Token) (xs ys : List UInt8) :
    resume s (xs++ys) = closed s xs++resume (xs.foldl step s) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons b rest ih =>
    rw [List.foldl_cons,closed,List.append_assoc,← ih]
    cases s with
    | none => rfl
    | some s =>
      simp only [resume,step,List.cons_append,scan,ended]
      split <;> rfl

/-- The token in progress is not empty. -/
def Live : Option Token → Prop
  | none => True
  | some s => 1 ≤ s.count

theorem live_step (s : Option Token) (b : UInt8) : Live (step s b) := by
  cases s with
  | none => exact Nat.le_refl 1
  | some s =>
    simp only [step,Live]
    split
    · exact Nat.le_add_left ..
    · exact Nat.le_refl 1

theorem width_pos {n : Nat} (pos : 1 ≤ n) : 1 ≤ width n := by
  unfold width
  split <;> omega

theorem front_step (live : Live s) (b : UInt8) : front s ≤ front (step s b) := by
  cases s with
  | none => exact Nat.zero_le _
  | some s =>
    simp only [step]
    split
    · exact Nat.le_refl _
    · exact Nat.le_add_right ..

theorem front_fold (live : Live s) (xs : List UInt8) : front s ≤ front (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons b rest ih => exact Nat.le_trans (front_step live b) (ih (live_step s b))

/-- The tokens that ended start in front of the one in progress. -/
theorem closed_front (live : Live s) (xs : List UInt8) :
    ∀ t ∈ closed s xs, t.offset < front (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => simp [closed]
  | cons b rest ih =>
    intro t mem
    rw [closed,List.mem_append] at mem
    rcases mem with now | later
    · cases s with
      | none => contradiction
      | some s =>
        rw [ended] at now
        split at now
        · contradiction
        next other =>
          rw [List.mem_singleton.mp now]
          refine Nat.lt_of_lt_of_le ?_ (front_fold (live_step (some s) b) rest)
          simp only [step,ite_eq_right other,front,Token.stop]
          have := width_pos live
          omega
    · exact ih (live_step s b) t later

/-! ## A block from the middle -/

theorem chained_ge (chain : Chained o ts) : ∀ t ∈ ts, o ≤ t.offset := by
  induction ts generalizing o with
  | nil => simp
  | cons t ts ih =>
    refine List.forall_mem_cons.mpr ⟨Nat.le_of_eq chain.1.symm,fun u mem => ?_⟩
    have := ih chain.2 u mem
    have at_ := chain.1
    unfold Token.stop at this
    omega

theorem resume_chained (s : Option Token) (xs : List UInt8) :
    Chained (front s) (resume s xs) := by
  cases s with
  | none => exact tokens_chained xs
  | some s => exact scan_chained s xs

/-- Tokens that start behind a block do not change it. -/
theorem block_append (le : lo ≤ hi) (ts : List Token) (behind : ∀ t ∈ us, hi ≤ t.offset) :
    block lo hi (ts++us) = block lo hi ts := by
  have take (ts : List Token) :
      (ts++us).takeWhile (fun t => decide (t.offset < hi)) =
        ts.takeWhile fun t => decide (t.offset < hi) := by
    induction ts with
    | nil =>
      cases us with
      | nil => rfl
      | cons u us =>
        have := behind u List.mem_cons_self
        exact List.takeWhile_cons_of_neg (by simpa using this)
    | cons t ts ih =>
      by_cases inside : t.offset < hi
      · rw [List.cons_append,List.takeWhile_cons_of_pos (by simpa using inside),ih,
          List.takeWhile_cons_of_pos (by simpa using inside)]
      · rw [List.cons_append,List.takeWhile_cons_of_neg (by simpa using inside),
          List.takeWhile_cons_of_neg (by simpa using inside)]
  induction ts with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      have := behind u List.mem_cons_self
      rw [List.nil_append,block,List.dropWhile_cons_of_neg (by simp;omega)]
      exact take []
  | cons t ts ih =>
    by_cases before : t.offset < lo
    · rw [block,List.cons_append,List.dropWhile_cons_of_pos (by simpa using before),block,
        List.dropWhile_cons_of_pos (by simpa using before)]
      exact ih
    · rw [block,List.cons_append,List.dropWhile_cons_of_neg (by simpa using before),block,
        List.dropWhile_cons_of_neg (by simpa using before)]
      exact take (t::ts)

/-- **A block starts from the state in front of it.** Any place will do where the token
    in progress does not start behind the start of the block. -/
theorem block_resume (le : front (state xs) ≤ lo) (ys : List UInt8) :
    block lo hi (tokens (xs++ys)) = block lo hi (resume (state xs) ys) := by
  have all := closed_front (s := none) trivial xs
  rw [show tokens (xs++ys) = resume none (xs++ys) from rfl,resume_append,block,
    List.dropWhile_append_of_pos (fun t mem => by
      have : t.offset < front (state xs) := all t mem
      simp;omega)]
  rfl

/-- **A worker stops behind its block.** It has read enough once a token starts at the
    end of the block or behind it. -/
theorem block_stop (le : lo ≤ hi) (enough : hi ≤ front (ys.foldl step s)) (zs : List UInt8) :
    block lo hi (resume s (ys++zs)) = block lo hi (resume s ys) := by
  have rest (zs : List UInt8) : ∀ t ∈ resume (ys.foldl step s) zs, hi ≤ t.offset :=
    fun t mem => Nat.le_trans enough (chained_ge (resume_chained _ zs) t mem)
  have whole := resume_append s ys []
  rw [List.append_nil] at whole
  rw [resume_append,whole,block_append le _ (rest zs),block_append le _ (rest [])]

/-! ## Reports -/

/-- Bytes that a run of any length takes. -/
def runWidth (n : Nat) : Nat := n/255*5+width (n%255)

theorem runWidth_split {n : Nat} (pos : 1 ≤ n) :
    runWidth n = (n-1)/255*5+width ((n-1)%255+1) := by
  unfold runWidth width
  repeat' split
  all_goals omega

/-- What a worker reports about its part of the input. -/
inductive Part where
  | empty
  /-- All bytes are equal. -/
  | one (byte : UInt8) (count : Nat)
  /-- The first run, the size of the tokens between, and the last run. -/
  | many (first : UInt8) (count : Nat) (middle : Nat) (last : UInt8) (tail : Nat)
  deriving Repr, DecidableEq

namespace Part

/-- Two neighbours as one part. A run that crosses the boundary becomes one run. -/
def join : Part → Part → Part
  | empty, q => q
  | p, empty => p
  | one a n, one b k => if a = b then one a (n+k) else many a n 0 b k
  | one a n, many b k m c l =>
    if a = b then many a (n+k) m c l else many a n (runWidth k+m) c l
  | many a n m b k, one c l =>
    if b = c then many a n m b (k+l) else many a n (m+runWidth k) c l
  | many a n m b k, many c l m' d j =>
    if b = c then many a n (m+runWidth (k+l)+m') d j
    else many a n (m+runWidth k+(runWidth l+m')) d j

/-- The token in progress behind a part that starts the input. -/
def enter : Part → Option Token
  | empty => none
  | one a n => some ⟨(n-1)/255*5,a,(n-1)%255+1⟩
  | many _ n m b k => some ⟨runWidth n+m+(k-1)/255*5,b,(k-1)%255+1⟩

/-- No run of the report is empty. -/
def Filled : Part → Prop
  | empty => True
  | one _ n => 1 ≤ n
  | many _ n _ _ k => 1 ≤ n ∧ 1 ≤ k

variable {p : Part}

@[simp] theorem empty_join (p : Part) : join empty p = p := by cases p <;> rfl

@[simp] theorem join_empty (p : Part) : join p empty = p := by cases p <;> rfl

/-- **Reports combine associatively.** -/
theorem join_assoc (p q r : Part) : (p.join q).join r = p.join (q.join r) := by
  cases p <;> cases q <;> cases r <;> simp only [join] <;> grind [join]

theorem enter_step (filled : p.Filled) (b : UInt8) :
    (p.join (one b 1)).enter = step p.enter b := by
  cases p with
  | empty => rfl
  | one a n =>
    have pos : 1 ≤ n := filled
    simp only [join,enter,step]
    by_cases same : a = b
    · subst same
      simp only [↓reduceIte,true_and,Option.some.injEq]
      split
      · simp only [Token.mk.injEq,true_and]
        omega
      · simp only [Token.stop,width,Token.mk.injEq,true_and]
        split <;> omega
    · rw [ite_eq_right same,ite_eq_right fun both => same both.1.symm]
      simp only [Token.stop,Option.some.injEq,Token.mk.injEq,and_true]
      have := runWidth_split pos
      omega
  | many c n m a k =>
    have pos : 1 ≤ k := filled.2
    simp only [join,enter,step]
    by_cases same : a = b
    · subst same
      simp only [↓reduceIte,true_and,Option.some.injEq]
      split
      · simp only [Token.mk.injEq,true_and]
        omega
      · simp only [Token.stop,width,Token.mk.injEq,true_and]
        split <;> omega
    · rw [ite_eq_right same,ite_eq_right fun both => same both.1.symm]
      simp only [Token.stop,Option.some.injEq,Token.mk.injEq,and_true]
      have := runWidth_split pos
      omega

theorem filled_step (filled : p.Filled) (b : UInt8) : (p.join (one b 1)).Filled := by
  cases p with
  | empty => exact Nat.le_refl 1
  | one a n =>
    simp only [join]
    split
    · exact Nat.le_add_left ..
    · exact ⟨filled,Nat.le_refl 1⟩
  | many a n m c k =>
    simp only [join]
    split
    · exact ⟨filled.1,Nat.le_add_left ..⟩
    · exact ⟨filled.1,Nat.le_refl 1⟩

end Part

/-- The report of a worker about its part. -/
def part (xs : List UInt8) : Part := xs.foldl (fun p b => p.join (.one b 1)) .empty

theorem part_append (xs ys : List UInt8) : part (xs++ys) = (part xs).join (part ys) := by
  have pull (ys : List UInt8) (p q : Part) :
      ys.foldl (fun p b => p.join (.one b 1)) (p.join q) =
        p.join (ys.foldl (fun p b => p.join (.one b 1)) q) := by
    induction ys generalizing q with
    | nil => rfl
    | cons b rest ih => rw [List.foldl_cons,List.foldl_cons,Part.join_assoc,ih]
  rw [part,List.foldl_append,← part]
  have := pull ys (part xs) .empty
  rwa [Part.join_empty] at this

/-- **The report of the input in front of a place is the state of the serial scan there.** -/
theorem part_state (xs : List UInt8) : (part xs).enter = state xs := by
  have go (xs : List UInt8) (p : Part) (filled : p.Filled) :
      (xs.foldl (fun p b => p.join (.one b 1)) p).enter = xs.foldl step p.enter := by
    induction xs generalizing p with
    | nil => rfl
    | cons b rest ih =>
      rw [List.foldl_cons,List.foldl_cons,ih _ (Part.filled_step filled b),
        Part.enter_step filled]
  exact go xs .empty trivial

theorem parts_fold (parts : List (List UInt8)) (p : Part) :
    (parts.map part).foldl Part.join p = p.join (part parts.flatten) := by
  induction parts generalizing p with
  | nil => exact (Part.join_empty p).symm
  | cons xs parts ih =>
    rw [List.map_cons,List.foldl_cons,ih,List.flatten_cons,part_append,Part.join_assoc]

/-- Any tree of reports gives the report of the whole. -/
theorem part_tree (t : TreeScan.Bracket Part) (parts : List (List UInt8))
    (leaves : t.leaves = parts.map part) : t.fold Part.join = part parts.flatten := by
  rw [TreeScan.fold_leaves Part.join_assoc Part.empty_join,leaves,parts_fold,Part.empty_join]

/-- **Workers compute the serial blocks.** The input in front of `rest` is divided in any
    way, and its reports are combined in any tree. -/
theorem worker_block (t : TreeScan.Bracket Part) (parts : List (List UInt8))
    (leaves : t.leaves = parts.map part) (rest : List UInt8)
    (le : front (t.fold Part.join).enter ≤ lo) :
    block lo hi (tokens (parts.flatten++rest)) =
      block lo hi (resume (t.fold Part.join).enter rest) := by
  rw [part_tree t parts leaves,part_state] at le ⊢
  exact block_resume le rest

/-- The report of the whole input tells how many blocks there are. -/
theorem blocks_enough {M : Nat} (pos : 0 < M) (xs : List UInt8) :
    ∀ t ∈ tokens xs, t.offset < (front (part xs).enter/M+1)*M := by
  have most : ∀ t ∈ tokens xs, t.offset ≤ front (state xs) := by
    intro t mem
    have split := resume_append none xs []
    rw [List.append_nil] at split
    rw [show tokens xs = resume none xs from rfl,split,List.mem_append] at mem
    rcases mem with before | last
    · exact Nat.le_of_lt (closed_front (s := none) trivial xs t before)
    · change t ∈ resume (state xs) [] at last
      cases eq : state xs with
      | none => rw [eq] at last;contradiction
      | some s =>
        rw [eq] at last
        rw [List.mem_singleton.mp last]
        exact Nat.le_refl _
  intro t mem
  rw [part_state]
  have := most t mem
  have := Nat.lt_mul_div_succ (front (state xs)) pos
  rw [Nat.mul_comm] at this
  omega

/-- **The workers' blocks are the tokens of the serial encoder.** Worker k starts at any
    place whose token in progress does not start behind k M. -/
theorem workers_tokens (M K : Nat) (xs : List UInt8) (all : ∀ t ∈ tokens xs, t.offset < K*M)
    (plan : Nat → List UInt8 × List UInt8) (split : ∀ k < K, (plan k).1++(plan k).2 = xs)
    (le : ∀ k < K, front (part (plan k).1).enter ≤ k*M) :
    ((List.range K).map fun k =>
      block (k*M) ((k+1)*M) (resume (part (plan k).1).enter (plan k).2)).flatten = tokens xs := by
  refine Eq.trans (congrArg List.flatten (List.map_congr_left fun k mem => ?_))
    (blocks_join M K (tokens xs) all)
  have lt := List.mem_range.mp mem
  have start := le k lt
  rw [part_state] at start ⊢
  rw [← block_resume start,split k lt]

end RCompress.Bzip2
