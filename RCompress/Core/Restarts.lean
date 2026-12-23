import RCompress.Reference.Stream

/-!
Encoders that start over at fixed places.

A machine eats bytes and emits symbols. Suppose that at some places its state depends on
the last L bytes only. Jobs that begin at such places need these bytes and nothing else.
Their outputs in order are the output of the serial machine, for every number of jobs.

`startOver` turns any encoder for one segment into such a machine: it forgets everything
but the last L bytes at every multiple of the segment length. The statements are about
outputs. They make no claim about speed.
-/
namespace RCompress.Restart
open LZ

variable {S O : Type}

/-- A state that moves with every byte and emits symbols. -/
structure Machine (S O : Type) where
  step : S → UInt8 → S × List O

namespace Machine

variable (m : Machine S O)

def after (s : S) (xs : Bytes) : S := xs.foldl (fun s x => (m.step s x).1) s

def output (s : S) : Bytes → List O
  | [] => []
  | x::xs => (m.step s x).2 ++ output (m.step s x).1 xs

theorem after_append (s : S) (xs ys : Bytes) :
    m.after s (xs++ys) = m.after (m.after s xs) ys := List.foldl_append ..

theorem output_append (s : S) (xs ys : Bytes) :
    m.output s (xs++ys) = m.output s xs ++ m.output (m.after s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,output,output,ih,List.append_assoc]
    rfl

/-- At the places `cut` the state is a function of the last L bytes. -/
def Local (s : S) (L : Nat) (cut : Nat → Prop) (fresh : Bytes → S) : Prop :=
  ∀ xs, cut xs.length → m.after s xs = fresh (retain L xs)

/-- Every job starts from the last L bytes in front of it. `finish` ends the last job. -/
def jobs (finish : S → List O) (L : Nat) (fresh : Bytes → S) (front : Bytes) :
    Bytes → List Bytes → List O
  | x, [] => m.output (fresh (retain L front)) x ++
      finish (m.after (fresh (retain L front)) x)
  | x, y::ys => m.output (fresh (retain L front)) x ++ jobs finish L fresh (front++x) y ys

/-- All jobs begin at places of `cut`. -/
def Placed (cut : Nat → Prop) : Nat → Bytes → List Bytes → Prop
  | pos, _, [] => cut pos
  | pos, x, y::ys => cut pos ∧ Placed cut (pos+x.length) y ys

/-- **Jobs reproduce the serial output.** The number of jobs and their lengths are free as
    long as every job begins at a place of `cut`. -/
theorem jobs_serial {s : S} {L : Nat} {cut : Nat → Prop} {fresh : Bytes → S}
    (known : m.Local s L cut fresh) (finish : S → List O) (front x : Bytes) (rest : List Bytes)
    (at_ : Placed cut front.length x rest) :
    m.jobs finish L fresh front x rest = m.output (m.after s front) (x++rest.flatten) ++
      finish (m.after s (front++(x++rest.flatten))) := by
  induction rest generalizing front x with
  | nil =>
    rw [jobs,List.flatten_nil,List.append_nil,after_append,known front at_]
  | cons y ys ih =>
    rw [jobs,ih (front++x) y (by rw [List.length_append];exact at_.2),List.flatten_cons,
      m.output_append (m.after s front) x,← known front at_.1,← after_append]
    simp only [List.append_assoc]

/-- The whole input. The first job starts with the serial machine. -/
theorem jobs_whole {s : S} {L : Nat} {cut : Nat → Prop} {fresh : Bytes → S}
    (known : m.Local s L cut fresh) (finish : S → List O) (x : Bytes) (rest : List Bytes)
    (at_ : Placed cut 0 x rest) :
    m.jobs finish L fresh [] x rest =
      m.output s (x++rest.flatten) ++ finish (m.after s (x++rest.flatten)) :=
  m.jobs_serial known finish [] x rest at_

end Machine

/-! ## An encoder that starts over -/

/-- An encoder of one segment: a state from the history, a step and an end. -/
structure Encoder (S O : Type) where
  start : Bytes → S
  step : S → UInt8 → S × List O
  flush : S → List O

/-- Bytes of the running segment, the last L bytes and the state of the encoder. -/
structure Running (S : Type) where
  count : Nat
  history : Bytes
  state : S

namespace Encoder

variable (e : Encoder S O)

/-- The state at the start of a segment. Nothing but the history survives. -/
def fresh (h : Bytes) : Running S := ⟨0,h,e.start h⟩

/-- **The encoder that starts over** at every multiple of N bytes. -/
def startOver (L N : Nat) : Machine (Running S) O where
  step r x :=
    let y := e.step r.state x
    let h := retain L (r.history++[x])
    if r.count+1 = N then (e.fresh h,y.2++e.flush y.1) else (⟨r.count+1,h,y.1⟩,y.2)

/-- The state behind the bytes xs. -/
def Behind (L N : Nat) (xs : Bytes) (r : Running S) : Prop :=
  r.count = xs.length%N ∧ r.history = retain L xs ∧
    (xs.length%N = 0 → r = e.fresh (retain L xs))

theorem startOver_step {L N : Nat} {xs : Bytes} {r : Running S} (pos : 0 < N)
    (at_ : e.Behind L N xs r) (x : UInt8) :
    e.Behind L N (xs++[x]) ((e.startOver L N).step r x).1 := by
  obtain ⟨count,history,_⟩ := at_
  have low := Nat.mod_lt xs.length pos
  have next : (xs++[x]).length%N = if xs.length%N+1 = N then 0 else xs.length%N+1 := by
    rw [List.length_append,List.length_singleton,Nat.add_mod]
    split
    next eq =>
      by_cases one : N = 1
      · subst one;omega
      · rw [Nat.mod_eq_of_lt (show 1 < N by omega),eq,Nat.mod_self]
    next ne =>
      rw [Nat.mod_eq_of_lt (show 1 < N by omega),Nat.mod_eq_of_lt (by omega)]
  unfold Behind
  rw [next]
  simp only [startOver,count,history,retain_append]
  split <;> simp [fresh]

theorem startOver_after (L : Nat) {N : Nat} (pos : 0 < N) (xs : Bytes) :
    e.Behind L N xs ((e.startOver L N).after (e.fresh []) xs) := by
  have go (xs ys : Bytes) (r : Running S) (at_ : e.Behind L N ys r) :
      e.Behind L N (ys++xs) ((e.startOver L N).after r xs) := by
    induction xs generalizing ys r with
    | nil => simpa [Machine.after] using at_
    | cons x xs ih =>
      have := ih (ys++[x]) _ (e.startOver_step pos at_ x)
      rwa [List.append_assoc] at this
  exact go xs [] _ (by simp [Behind,fresh,retain])

/-- Such a machine satisfies the condition of the jobs at every multiple of N. -/
theorem startOver_local (L : Nat) {N : Nat} (pos : 0 < N) :
    (e.startOver L N).Local (e.fresh []) L (fun k => k%N = 0) e.fresh :=
  fun xs here => (e.startOver_after L pos xs).2.2 here

/-- **Every number of jobs gives the output of the encoder that starts over.** Job
    boundaries lie at multiples of the segment length. A job may cover several segments. -/
theorem startOver_jobs (L : Nat) {N : Nat} (pos : 0 < N) (finish : Running S → List O)
    (x : Bytes) (rest : List Bytes)
    (whole : Machine.Placed (fun k => k%N = 0) 0 x rest) :
    (e.startOver L N).jobs finish L e.fresh [] x rest =
      (e.startOver L N).output (e.fresh []) (x++rest.flatten) ++
        finish ((e.startOver L N).after (e.fresh []) (x++rest.flatten)) :=
  (e.startOver L N).jobs_whole (e.startOver_local L pos) finish x rest whole

end Encoder

/-! ## Segments as units -/

/-- The output for a list of segments. Every segment is encoded against the last L bytes in
    front of it. -/
def segments (enc : Bytes → Bytes → List O) (L : Nat) (h : Bytes) : List Bytes → List O
  | [] => []
  | x::xs => enc (retain L h) x ++ segments enc L (h++x) xs

/-- A job that covers a list of segments knows the last L bytes in front of them. -/
theorem segments_retain (enc : Bytes → Bytes → List O) (L : Nat) (h : Bytes)
    (xs : List Bytes) : segments enc L (retain L h) xs = segments enc L h xs := by
  have same (a b : Bytes) (eq : retain L a = retain L b) (xs : List Bytes) :
      segments enc L a xs = segments enc L b xs := by
    induction xs generalizing a b with
    | nil => rfl
    | cons x xs ih =>
      rw [segments,segments,eq,ih (a++x) (b++x)]
      rw [← retain_append L a,eq,retain_append]
  refine same _ _ ?_ xs
  have := retain_append L h []
  rwa [List.append_nil,List.append_nil] at this

theorem segments_append (enc : Bytes → Bytes → List O) (L : Nat) (h : Bytes)
    (xs ys : List Bytes) : segments enc L h (xs++ys) =
      segments enc L h xs ++ segments enc L (h++xs.flatten) ys := by
  induction xs generalizing h with
  | nil => simp [segments]
  | cons x xs ih => simp only [List.cons_append,segments,ih,List.append_assoc,List.flatten_cons]

/-- Jobs of any numbers of segments. -/
def segmentJobs (enc : Bytes → Bytes → List O) (L : Nat) (h : Bytes) :
    List (List Bytes) → List O
  | [] => []
  | j::js => segments enc L (retain L h) j ++ segmentJobs enc L (h++j.flatten) js

/-- **Any division of the segments among jobs gives the serial output.** -/
theorem segmentJobs_serial (enc : Bytes → Bytes → List O) (L : Nat) (h : Bytes)
    (jobs : List (List Bytes)) : segmentJobs enc L h jobs = segments enc L h jobs.flatten := by
  induction jobs generalizing h with
  | nil => rfl
  | cons j js ih => rw [segmentJobs,ih,segments_retain,List.flatten_cons,segments_append]

end RCompress.Restart
