import Init

/-!
Reading one chain of blocks from several places.

A block reader gets a position and returns the block there with the position
behind it. The serial reader goes from block to block up to the last one.
Workers start at other positions, which may be wrong. A worker reads blocks up
to a boundary where another worker started. The accepted runs are those on the
chain from the true start.

For every set of start positions the accepted runs are the serial blocks,
grouped at the positions in the set. A wrong position never enters the result,
a right one is never lost, and an input fails exactly when it fails serially.
Workers off the chain have no influence, and the chain can be read a few runs at
a time.
-/
namespace RCompress.BlockWalk

variable {T : Type} {size pos start : Nat}

/-- One block or a run of blocks: whether the stream ends there, what it holds
    and where the next one starts. -/
structure Extent (T : Type) where
  last : Bool
  data : List T
  next : Nat
  deriving Repr, DecidableEq

/-- What a reader finds at every position. -/
abbrev Source (T : Type) := Nat → Option (Extent T)

/-- Go from block to block up to the last one. A block that does not advance or
    that leaves the input is an error. -/
def walk (size : Nat) (src : Source T) (pos : Nat) : Option (List (Extent T)) :=
  match src pos with
  | none => none
  | some b =>
    if _ok : pos < b.next ∧ b.next ≤ size then
      if b.last then some [b] else (walk size src b.next).map (b::·)
    else none
termination_by size-pos

/-- Two neighbours as one run. -/
def glue (b c : Extent T) : Extent T := ⟨c.last,b.data++c.data,c.next⟩

/-- A worker reads blocks up to the last one or to a boundary in `cut`. -/
def work (size : Nat) (src : Source T) (cut : Nat → Bool) (pos : Nat) : Option (Extent T) :=
  match src pos with
  | none => none
  | some b =>
    if _ok : pos < b.next ∧ b.next ≤ size then
      if b.last || cut b.next then some b else (work size src cut b.next).map (glue b)
    else none
termination_by size-pos

/-- Workers start at the true start and at the positions in `cut`, nowhere else. -/
def jobs (size : Nat) (src : Source T) (cut : Nat → Bool) (start : Nat) : Source T :=
  fun pos => if pos = start || cut pos then work size src cut pos else none

/-- Put a block in front of the first run. -/
def attach (b : Extent T) : List (Extent T) → List (Extent T)
  | [] => [b]
  | c::cs => glue b c::cs

/-- The serial blocks as runs that stop at the boundaries in `cut`. -/
def group (cut : Nat → Bool) : List (Extent T) → List (Extent T)
  | [] => []
  | b::bs => if b.last || cut b.next then b::group cut bs else attach b (group cut bs)

/-- The contents of a chain. -/
def content (bs : List (Extent T)) : List T := (bs.map Extent.data).flatten

/-- The position behind a chain. -/
def behind (bs : List (Extent T)) : Nat := (bs.map Extent.next).getLastD 0

/-- The result of a chain: its contents and the position behind it. -/
def read (size : Nat) (src : Source T) (pos : Nat) : Option (List T × Nat) :=
  (walk size src pos).map fun bs => (content bs,behind bs)

variable {src seg : Source T} {cut : Nat → Bool} {b c : Extent T} {bs cs : List (Extent T)}

theorem walk_step (found : src pos = some b) (ok : pos < b.next ∧ b.next ≤ size) :
    walk size src pos = if b.last then some [b] else (walk size src b.next).map (b::·) := by
  rw [walk,found]
  simp only [ok,and_self,↓reduceDIte]

theorem work_step (found : src pos = some b) (ok : pos < b.next ∧ b.next ≤ size) :
    work size src cut pos = if b.last || cut b.next then some b
      else (work size src cut b.next).map (glue b) := by
  rw [work,found]
  simp only [ok,and_self,↓reduceDIte]

theorem work_next (run : work size src cut pos = some c) :
    pos < c.next ∧ c.next ≤ size ∧ (c.last = true ∨ cut c.next = true) := by
  induction pos using work.induct (size := size) (src := src) (cut := cut) generalizing c with
  | case1 pos none => rw [work,none] at run;contradiction
  | case2 pos b found ok closed =>
    rw [work_step found ok,ite_eq_left closed] at run
    cases run
    exact ⟨ok.1,ok.2,by simpa using closed⟩
  | case3 pos b found ok more ih =>
    rw [work_step found ok,ite_eq_right more] at run
    obtain ⟨d,later,rfl⟩ := Option.map_eq_some_iff.mp run
    have := ih later
    simp only [glue]
    exact ⟨by omega,this.2⟩
  | case4 pos b found bad =>
    rw [work,found] at run
    simp only [bad,↓reduceDIte] at run
    contradiction

theorem group_closed (closed : (b.last || cut b.next) = true) (bs : List (Extent T)) :
    group cut (b::bs) = b::group cut bs := by
  rw [group,closed]
  rfl

theorem group_open (more : ¬(b.last || cut b.next) = true) (bs : List (Extent T)) :
    group cut (b::bs) = attach b (group cut bs) := by
  rw [group]
  simp [more]

/-- **The workers' chain is the serial chain, grouped at the start positions.**
    The set `cut` is arbitrary. Both sides fail for the same inputs. -/
theorem walk_work (src : Source T) (cut : Nat → Bool) (pos : Nat) :
    walk size (work size src cut) pos = (walk size src pos).map (group cut) := by
  induction pos using walk.induct (size := size) (src := src) with
  | case1 pos none => rw [walk,work,none,walk,none];rfl
  | case4 pos b found bad =>
    rw [walk,work,found,walk,found]
    simp [bad]
  | case2 pos b found ok final =>
    have worker : work size src cut pos = some b := by
      rw [work_step found ok,final]
      rfl
    rw [walk_step worker ok,walk_step found ok,final]
    simp [group,final]
  | case3 pos b found ok onward ih =>
    rw [walk_step found ok]
    simp only [onward,Bool.false_eq_true,↓reduceIte,Option.map_map]
    by_cases closed : (b.last || cut b.next) = true
    · have worker : work size src cut pos = some b := by
        rw [work_step found ok,ite_eq_left closed]
      rw [walk_step worker ok,ih]
      simp only [onward,Bool.false_eq_true,↓reduceIte,Option.map_map]
      congr 1
      funext bs
      exact (group_closed closed bs).symm
    · have worker : work size src cut pos = (work size src cut b.next).map (glue b) := by
        rw [work_step found ok,ite_eq_right closed]
      have joined : walk size (work size src cut) pos =
          (walk size (work size src cut) b.next).map (attach b) := by
        cases later : work size src cut b.next with
        | none =>
          rw [walk,worker,later,walk,later]
          rfl
        | some c =>
          have go := work_next later
          rw [walk_step (b := glue b c) (by rw [worker,later];rfl)
            ⟨by simp only [glue];omega,go.2.1⟩,walk_step later ⟨go.1,go.2.1⟩]
          obtain ⟨_ | _,data,next⟩ := c
          · simp only [glue,Bool.false_eq_true,↓reduceIte,Option.map_map]
            rfl
          · rfl
      rw [joined,ih,Option.map_map]
      congr 1
      funext bs
      exact (group_open closed bs).symm

/-- Workers at positions outside `cut` are never asked. -/
theorem walk_jobs (src : Source T) (cut : Nat → Bool) (start : Nat) :
    walk size (jobs size src cut start) start = (walk size src start).map (group cut) := by
  rw [← walk_work]
  have all (pos : Nat) (at_ : (pos = start || cut pos) = true) :
      walk size (jobs size src cut start) pos = walk size (work size src cut) pos := by
    induction pos using walk.induct (size := size) (src := work size src cut) with
    | case1 pos none => rw [walk,jobs,ite_eq_left at_,none,walk,none]
    | case2 pos b found ok final =>
      rw [walk_step (by rw [jobs,ite_eq_left at_];exact found) ok,walk_step found ok]
      simp [final]
    | case3 pos b found ok onward ih =>
      rw [walk_step (by rw [jobs,ite_eq_left at_];exact found) ok,walk_step found ok]
      have next := (work_next found).2.2.resolve_left onward
      rw [ih (by simp [next])]
    | case4 pos b found bad =>
      rw [walk,jobs,ite_eq_left at_,found,walk,found]
      simp [bad]
  exact all start (by simp)

/-! ## What grouping keeps -/

theorem attach_content (b : Extent T) (bs : List (Extent T)) :
    content (attach b bs) = b.data++content bs := by
  cases bs <;> simp [attach,content,glue]

/-- Grouping keeps the content. -/
theorem group_content (cut : Nat → Bool) (bs : List (Extent T)) :
    content (group cut bs) = content bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have split : content (b::bs) = b.data++content bs := rfl
    rw [split,← ih,group]
    split
    · rfl
    · exact attach_content ..

/-- A chain ends with the last block and has no other one. -/
def Ended (bs : List (Extent T)) : Prop :=
  ∃ front b, bs = front++[b] ∧ b.last = true ∧ ∀ c ∈ front, c.last = false

theorem walk_ended (run : walk size src pos = some bs) : Ended bs := by
  induction pos using walk.induct (size := size) (src := src) generalizing bs with
  | case1 pos none => rw [walk,none] at run;contradiction
  | case2 pos b found ok final =>
    rw [walk_step found ok,ite_eq_left final] at run
    cases run
    exact ⟨[],b,rfl,final,by simp⟩
  | case3 pos b found ok onward ih =>
    rw [walk_step found ok,ite_eq_right onward] at run
    obtain ⟨cs,later,rfl⟩ := Option.map_eq_some_iff.mp run
    obtain ⟨front,c,rfl,final,before⟩ := ih later
    refine ⟨b::front,c,rfl,final,?_⟩
    intro x mem
    cases List.mem_cons.mp mem with
    | inl eq => rw [eq];simpa using onward
    | inr mem => exact before x mem
  | case4 pos b found bad =>
    rw [walk,found] at run
    simp [bad] at run

/-- **The runs stop at the serial boundaries in `cut` and at the end, nowhere else.**
    Every start position that is a serial boundary is used, and no other one. -/
theorem group_stops (ended : Ended bs) (cut : Nat → Bool) :
    (group cut bs).map Extent.next =
      (bs.filter fun b => b.last || cut b.next).map Extent.next := by
  obtain ⟨front,z,rfl,final,before⟩ := ended
  induction front with
  | nil => simp [group,final]
  | cons b bs ih =>
    have rest := ih fun c mem => before c (List.mem_cons_of_mem _ mem)
    rw [List.cons_append]
    by_cases closed : (b.last || cut b.next) = true
    · rw [group_closed closed,List.map_cons,rest,List.filter_cons_of_pos (by exact closed)]
      rfl
    · rw [group_open closed,List.filter_cons_of_neg (by exact closed),← rest]
      cases eq : group cut (bs++[z]) with
      | nil =>
        rw [eq,List.filter_append] at rest
        simp [final] at rest
      | cons c cs => rfl

theorem group_nil (cut : Nat → Bool) (bs : List (Extent T)) : group cut bs = [] ↔ bs = [] := by
  cases bs with
  | nil => simp [group]
  | cons b bs =>
    rw [group]
    split
    · simp
    · cases group cut bs <;> simp [attach]

/-- Grouping keeps the end. -/
theorem group_behind (cut : Nat → Bool) (bs : List (Extent T)) :
    behind (group cut bs) = behind bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil =>
      rw [group]
      split <;> rfl
    | cons c cs =>
      have back : behind (b::c::cs) = behind (c::cs) := rfl
      rw [back,← ih,group]
      cases eq : group cut (c::cs) with
      | nil => exact absurd ((group_nil ..).mp eq) (by simp)
      | cons d ds =>
        split
        · rfl
        · cases ds <;> rfl

/-- **Any set of start positions gives the serial result**, and a failure exactly
    when the serial reader fails. -/
theorem read_jobs (src : Source T) (cut : Nat → Bool) (start : Nat) :
    read size (jobs size src cut start) start = read size src start := by
  rw [read,walk_jobs,Option.map_map,read]
  congr 1
  funext bs
  simp only [Function.comp,group_content,group_behind]

/-! ## Any other workers -/

/-- `b` is a run of blocks from a position, read one after the other. -/
inductive Run (size : Nat) (src : Source T) : Nat → Extent T → Prop
  | one {i : Nat} {b : Extent T} : src i = some b → i < b.next → b.next ≤ size →
      Run size src i b
  | more {i : Nat} {b c : Extent T} : src i = some b → i < b.next → b.next ≤ size →
      b.last = false → Run size src b.next c → Run size src i (glue b c)

theorem Run.next (run : Run size src pos b) : pos < b.next ∧ b.next ≤ size := by
  induction run with
  | one _ low high => exact ⟨low,high⟩
  | more _ low _ _ _ ih => exact ⟨Nat.lt_trans low ih.1,ih.2⟩

theorem work_run (run : work size src cut pos = some c) : Run size src pos c := by
  induction pos using work.induct (size := size) (src := src) (cut := cut) generalizing c with
  | case1 pos none => rw [work,none] at run;contradiction
  | case2 pos b found ok closed =>
    rw [work_step found ok,ite_eq_left closed] at run
    cases run
    exact .one found ok.1 ok.2
  | case3 pos b found ok more ih =>
    rw [work_step found ok,ite_eq_right more] at run
    obtain ⟨d,later,rfl⟩ := Option.map_eq_some_iff.mp run
    exact .more found ok.1 ok.2 (by cases eq : b.last <;> simp_all) (ih later)
  | case4 pos b found bad =>
    rw [work,found] at run
    simp [bad] at run

theorem read_step (found : src pos = some b) (ok : pos < b.next ∧ b.next ≤ size) :
    read size src pos = if b.last then some (b.data,b.next)
      else (read size src b.next).map fun r => (b.data++r.1,r.2) := by
  rw [read,walk_step found ok]
  split
  · simp [content,behind]
  · rw [read]
    cases run : walk size src b.next with
    | none => rfl
    | some bs =>
      obtain ⟨front,z,rfl,_⟩ := walk_ended run
      have back : behind (b::(front++[z])) = behind (front++[z]) := by
        cases front <;> rfl
      simp only [Option.map_some,back]
      rfl

/-- The serial reader goes through every run. -/
theorem Run.read (run : Run size src pos c) :
    BlockWalk.read size src pos = if c.last then some (c.data,c.next)
      else (BlockWalk.read size src c.next).map fun r => (c.data++r.1,r.2) := by
  induction run with
  | one found low high => exact read_step found ⟨low,high⟩
  | @more i b c found low high onward _ ih =>
    have same : (glue b c).last = c.last := rfl
    rw [read_step found ⟨low,high⟩,ite_eq_right (by simp [onward]),ih]
    by_cases final : c.last = true
    · rw [ite_eq_left final,ite_eq_left (same.trans final)]
      rfl
    · rw [ite_eq_right final,ite_eq_right (by rwa [same]),Option.map_map]
      congr 1
      funext r
      simp [glue]

/-- Reports that are not on the chain have no influence. -/
theorem walk_same {other : Source T} (run : walk size seg pos = some cs)
    (same : ∀ i, ∀ c ∈ cs, seg i = some c → other i = some c) :
    walk size other pos = some cs := by
  induction pos using walk.induct (size := size) (src := seg) generalizing cs with
  | case1 pos none => rw [walk,none] at run;contradiction
  | case2 pos b found ok final =>
    rw [walk_step found ok,ite_eq_left final] at run
    cases run
    rw [walk_step (same _ b (List.mem_singleton_self b) found) ok,ite_eq_left final]
  | case3 pos b found ok onward ih =>
    rw [walk_step found ok,ite_eq_right onward] at run
    obtain ⟨ds,later,rfl⟩ := Option.map_eq_some_iff.mp run
    rw [walk_step (same _ b List.mem_cons_self found) ok,ite_eq_right onward,
      ih later fun i c mem => same i c (List.mem_cons_of_mem _ mem)]
    rfl
  | case4 pos b found bad =>
    rw [walk,found] at run
    simp [bad] at run

/-- **Whatever the workers did, an accepted chain is the serial result.** A worker may
    stop at any boundary, give up or start at a wrong position. It only has to report
    a run that it read. -/
theorem read_honest (honest : ∀ i c, seg i = some c → Run size src i c)
    {r : List T × Nat} (got : read size seg pos = some r) : read size src pos = some r := by
  induction pos using walk.induct (size := size) (src := seg) generalizing r with
  | case1 pos none => rw [read,walk,none] at got;contradiction
  | case2 pos b found ok final =>
    rw [read_step found ok,ite_eq_left final] at got
    rw [(honest _ _ found).read,ite_eq_left final,got]
  | case3 pos b found ok onward ih =>
    rw [read_step found ok,ite_eq_right onward] at got
    obtain ⟨t,later,rfl⟩ := Option.map_eq_some_iff.mp got
    rw [(honest _ _ found).read,ite_eq_right onward,ih later]
    rfl
  | case4 pos b found bad =>
    rw [read,walk,found] at got
    simp [bad] at got

/-! ## A few runs at a time -/

/-- The next runs of a chain, at most m of them. -/
def few (size : Nat) (src : Source T) : Nat → Nat → Option (List (Extent T))
  | 0, _ => some []
  | m+1, pos => match src pos with
    | none => none
    | some b =>
      if pos < b.next ∧ b.next ≤ size then
        if b.last then some [b] else (few size src m b.next).map (b::·)
      else none

/-- The position behind some runs that start at `pos`. -/
def reach (pos : Nat) (bs : List (Extent T)) : Nat := (bs.map Extent.next).getLastD pos

/-- The runs contain the end of the chain. -/
def finished (bs : List (Extent T)) : Bool := bs.any (·.last)

theorem few_step {m : Nat} (found : src pos = some b) (ok : pos < b.next ∧ b.next ≤ size) :
    few size src (m+1) pos =
      if b.last then some [b] else (few size src m b.next).map (b::·) := by
  rw [few,found]
  simp only [ok,and_self,↓reduceIte]

theorem reach_cons (pos : Nat) (b : Extent T) (bs : List (Extent T)) :
    reach pos (b::bs) = reach b.next bs := by
  simp only [reach,List.map_cons,List.getLastD_cons]

/-- One run or more advance and stay in the input. -/
theorem few_reach {m : Nat} (got : few size src (m+1) pos = some bs) :
    pos < reach pos bs ∧ reach pos bs ≤ size := by
  have stay (m pos : Nat) (bs : List (Extent T)) (le : pos ≤ size)
      (got : few size src m pos = some bs) : pos ≤ reach pos bs ∧ reach pos bs ≤ size := by
    induction m generalizing pos bs with
    | zero => cases got;exact ⟨Nat.le_refl _,le⟩
    | succ m ih =>
      cases found : src pos with
      | none => rw [few,found] at got;contradiction
      | some b =>
        by_cases ok : pos < b.next ∧ b.next ≤ size
        · rw [few_step found ok] at got
          split at got
          · cases got
            exact ⟨Nat.le_of_lt ok.1,ok.2⟩
          · obtain ⟨cs,later,rfl⟩ := Option.map_eq_some_iff.mp got
            have := ih _ _ ok.2 later
            rw [reach_cons]
            omega
        · rw [few,found] at got
          simp only [ok,↓reduceIte] at got
          contradiction
  cases found : src pos with
  | none => rw [few,found] at got;contradiction
  | some b =>
    by_cases ok : pos < b.next ∧ b.next ≤ size
    · rw [few_step found ok] at got
      split at got
      · cases got
        exact ok
      · obtain ⟨cs,later,rfl⟩ := Option.map_eq_some_iff.mp got
        have := stay _ _ _ ok.2 later
        rw [reach_cons]
        omega
    · rw [few,found] at got
      simp only [ok,↓reduceIte] at got
      contradiction

/-- **A chain can be read a few runs at a time.** -/
theorem read_few (src : Source T) (m pos : Nat) :
    read size src pos = (few size src m pos).bind fun bs =>
      if finished bs then some (content bs,reach pos bs)
      else (read size src (reach pos bs)).map fun r => (content bs++r.1,r.2) := by
  induction m generalizing pos with
  | zero =>
    simp [few,finished,reach,content]
  | succ m ih =>
    cases found : src pos with
    | none =>
      rw [read,walk,found,few,found]
      rfl
    | some b =>
      by_cases ok : pos < b.next ∧ b.next ≤ size
      · rw [read_step found ok,few_step found ok]
        by_cases final : b.last = true
        · rw [ite_eq_left final,ite_eq_left final]
          simp [finished,final,content,reach]
        · rw [ite_eq_right final,ite_eq_right final,ih b.next]
          cases few size src m b.next with
          | none => rfl
          | some bs =>
            have same : finished (b::bs) = finished bs := by simp [finished,final]
            have split : content (b::bs) = b.data++content bs := rfl
            simp only [Option.bind_some,Option.map_some,same,reach_cons,split]
            split
            · rfl
            · rw [Option.map_map]
              congr 1
              funext r
              simp
      · rw [read,walk,found,few,found]
        simp [ok]

end RCompress.BlockWalk
