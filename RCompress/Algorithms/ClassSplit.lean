import Init

/-!
Items that fall into classes with one state per class.

A step reads and writes the state of its own class and nothing else. Steps of
different classes therefore commute. A schedule may take the items in any order that
keeps the order inside every class. It ends in the serial state and reports the same
result for every item. Any division of the classes among workers, and any
interleaving of the workers, is such a schedule. The module makes no claim about
speed.
-/
namespace RCompress.ClassSplit

/-- One state per class, a step for each item and a report that is made before the step. -/
structure Machine (P C S O : Type) where
  kind : P → C
  start : S
  step : S → P → S
  report : S → P → O

variable {P C S O G : Type} [DecidableEq C] [DecidableEq G] {M : Machine P C S O}
  {st : C → S} {c : C} {ps sched : List P}

/-- Replace the state of one class. -/
def update (st : C → S) (c : C) (s : S) : C → S := fun d => if d = c then s else st d

namespace Machine

/-- The items of one class. -/
def part (M : Machine P C S O) (c : C) (ps : List P) : List P :=
  ps.filter fun p => decide (M.kind p = c)

/-- The state of one class after its items. -/
def chain (M : Machine P C S O) (s : S) (ps : List P) : S := ps.foldl M.step s

/-- The reports of one class. -/
def alone (M : Machine P C S O) (s : S) : List P → List (P × O)
  | [] => []
  | p::ps => (p,M.report s p) :: M.alone (M.step s p) ps

/-- One step on the states of all classes. -/
def move (M : Machine P C S O) (st : C → S) (p : P) : C → S :=
  update st (M.kind p) (M.step (st (M.kind p)) p)

/-- The states after a list of items of all classes. -/
def run (M : Machine P C S O) (st : C → S) (ps : List P) : C → S := ps.foldl M.move st

/-- The reports of a list of items of all classes, in the order of the list. -/
def log (M : Machine P C S O) (st : C → S) : List P → List (P × O)
  | [] => []
  | p::ps => (p,M.report (st (M.kind p)) p) :: M.log (M.move st p) ps

end Machine

@[simp] theorem log_items : (M.log st ps).map Prod.fst = ps := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih => rw [Machine.log,List.map_cons,ih]

/-- **A class sees its own items only.** -/
theorem run_part : M.run st ps c = M.chain (st c) (M.part c ps) := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih =>
    rw [Machine.run,List.foldl_cons]
    refine Eq.trans ih ?_
    by_cases own : M.kind p = c
    · subst own
      rw [Machine.part,Machine.part,List.filter_cons_of_pos (by simp),Machine.chain,Machine.chain,
        List.foldl_cons,Machine.move,update,ite_eq_left rfl]
    · rw [Machine.part,Machine.part,List.filter_cons_of_neg (by simpa using own),Machine.move,
        update,ite_eq_right fun eq => own eq.symm]

/-- The reports of a class are those of a run over its own items. -/
theorem log_part : (M.log st ps).filter (fun x => decide (M.kind x.1 = c)) =
    M.alone (st c) (M.part c ps) := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih =>
    rw [Machine.log]
    by_cases own : M.kind p = c
    · subst own
      rw [List.filter_cons_of_pos (by simp),ih,Machine.part,Machine.part,
        List.filter_cons_of_pos (by simp),Machine.alone,Machine.move,update,ite_eq_left rfl]
    · rw [List.filter_cons_of_neg (by simpa using own),ih,Machine.part,Machine.part,
        List.filter_cons_of_neg (by simpa using own),Machine.move,update,
        ite_eq_right fun eq => own eq.symm]

/-! ## Evaluation

States are functions here, and compiled code would compute a state again for every read.
The two versions below keep the states that are done. They are equal to the definitions
above, and the compiler uses them. -/

/-- The states of all classes as data. -/
structure Slots (C S : Type) where
  get : C → S

namespace Machine

/-- The state of a class from its own items. -/
def runFast (M : Machine P C S O) (st : C → S) (ps : List P) (c : C) : S :=
  M.chain (st c) (M.part c ps)

/-- The reports with states that are computed once. -/
def logSlots (M : Machine P C S O) (st : Slots C S) : List P → List (P × O)
  | [] => []
  | p::ps =>
    let k := M.kind p
    let s := st.get k
    let next := M.step s p
    (p,M.report s p) :: M.logSlots ⟨fun d => if d = k then next else st.get d⟩ ps

def logFast (M : Machine P C S O) (st : C → S) (ps : List P) : List (P × O) :=
  M.logSlots ⟨st⟩ ps

@[csimp] theorem run_fast : @Machine.run = @Machine.runFast := by
  funext P C S O _ M st ps c
  exact run_part

@[csimp] theorem log_fast : @Machine.log = @Machine.logFast := by
  funext P C S O _ M st ps
  rw [logFast]
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih =>
    rw [log,logSlots,ih]
    rfl

end Machine

/-- Lists that agree on every class are permutations of each other. -/
theorem perm_parts {A : Type} (key : A → C) {xs ys : List A}
    (same : ∀ c, xs.filter (fun x => decide (key x = c)) =
      ys.filter fun x => decide (key x = c)) : xs.Perm ys := by
  haveI : DecidableEq A := fun a b => Classical.propDecidable (a = b)
  rw [List.perm_iff_count]
  intro a
  have one (zs : List A) : (zs.filter fun x => decide (key x = key a)).count a = zs.count a :=
    List.count_filter (by simp)
  rw [← one xs,same,one]

/-- **The order between classes is free.** A schedule that keeps the order inside every
    class ends in the serial states and makes the serial reports. -/
theorem order_free (same : ∀ c, M.part c sched = M.part c ps) :
    M.run st sched = M.run st ps ∧ (M.log st sched).Perm (M.log st ps) := by
  constructor
  · funext c
    rw [run_part,run_part,same]
  · refine perm_parts (fun x => M.kind x.1) fun c => ?_
    rw [log_part,log_part,same]

/-- **The number of workers is free.** Divide the classes among workers in any way and let
    every worker take its items in their order. All interleavings of the workers give the
    serial states and reports. -/
theorem workers_free (worker : C → G)
    (same : ∀ g, sched.filter (fun p => decide (worker (M.kind p) = g)) =
      ps.filter fun p => decide (worker (M.kind p) = g)) :
    M.run st sched = M.run st ps ∧ (M.log st sched).Perm (M.log st ps) := by
  refine order_free fun c => ?_
  have inner (qs : List P) : M.part c qs =
      M.part c (qs.filter fun p => decide (worker (M.kind p) = worker c)) := by
    rw [Machine.part,Machine.part,List.filter_filter]
    refine List.filter_congr fun p _ => ?_
    by_cases own : M.kind p = c
    · simp [own]
    · simp [own]
  rw [inner sched,same,← inner ps]

omit [DecidableEq C] in
/-- What the serial run reports for an item: the state of its class after the earlier
    items of that class. -/
theorem alone_split {s : S} {x : P × O} (mem : x ∈ M.alone s ps) :
    ∃ front rest, ps = front++x.1::rest ∧ x.2 = M.report (M.chain s front) x.1 := by
  induction ps generalizing s with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨[],ps,rfl,rfl⟩
    · obtain ⟨front,rest,eq,out⟩ := ih later
      exact ⟨p::front,rest,by rw [eq];rfl,by rw [out,Machine.chain,Machine.chain,List.foldl_cons]⟩

/-- The report of an item in any schedule that keeps the order inside every class. -/
theorem log_split (same : ∀ c, M.part c sched = M.part c ps) {x : P × O}
    (mem : x ∈ M.log st sched) : ∃ front rest, M.part (M.kind x.1) ps = front++x.1::rest ∧
      x.2 = M.report (M.chain (st (M.kind x.1)) front) x.1 := by
  have own : x ∈ (M.log st sched).filter fun y => decide (M.kind y.1 = M.kind x.1) :=
    List.mem_filter.mpr ⟨mem,by simp⟩
  rw [log_part,same] at own
  exact alone_split own

end RCompress.ClassSplit
