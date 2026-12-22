import RCompress.Algorithms.Rebase
import RCompress.Algorithms.ParseMerge

/-!
Window locality of the reference hash-chain greedy strategy.

The index of `Graph.indexed` lists every earlier position with the same
key, nearest first. A search inspects at most `depth` of them and no
candidate beyond the window can change its result. A job that holds
only the window before its start and the input after it therefore picks
the same token as the serial strategy at every later position, with
the same collisions and the same depth limit.

Together with `ParseMerge` this gives the serial token list of
`Graph.encode` from jobs that never see the earlier input. A job
still holds the whole remaining input. A lookahead shorter than the
longest match, lazy evaluation and match finders in which an expired
entry can be visited before a live one are outside these statements.
-/
namespace RCompress.LZ

theorem shift_read (old xs : Bytes) (j : Nat) :
    (old++xs).toArray[old.length+j]? = xs.toArray[j]? := by
  rw [List.getElem?_toArray,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_toArray]

theorem shift_lcp (old xs : Bytes) (i j n : Nat) :
    lcp (old++xs).toArray (old.length+i) (old.length+j) n = lcp xs.toArray i j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [lcp,shift_read]
    rw [Nat.add_assoc,Nat.add_assoc,ih]

theorem shift_cap (p : Limits) (old xs : Bytes) (i : Nat) :
    cap p (old++xs).toArray (old.length+i) = cap p xs.toArray i := by
  simp only [cap,List.size_toArray,List.length_append,Nat.add_sub_add_left]

namespace Graph
open HashIndex

variable {p : Limits} {old xs : Bytes} {i : Nat}

theorem shift_test (p : Limits) (old xs : Bytes) (slots depth i j : Nat) :
    (indexed p (old++xs).toArray slots depth).test (old.length+i) (old.length+j) =
      (indexed p xs.toArray slots depth).test i j := by
  have sub : old.length+i-(old.length+j) = i-j := Nat.add_sub_add_left ..
  simp only [test,indexed,matchLength,compare_eq,sub]
  by_cases near : j < i ∧ i-j ≤ p.window
  · have here : old.length+j < old.length+i ∧ i-j ≤ p.window := by omega
    rw [ite_eq_left here,ite_eq_left near,show old.length+i-(i-j) = old.length+j by omega,
      show i-(i-j) = j by omega,shift_lcp,shift_cap]
  · have away : ¬(old.length+j < old.length+i ∧ i-j ≤ p.window) := by omega
    rw [ite_eq_right away,ite_eq_right near]

theorem shift_improve (p : Limits) (old xs : Bytes) (slots depth i j : Nat) (w : Token) :
    (indexed p (old++xs).toArray slots depth).improve (old.length+i) (old.length+j) w =
      (indexed p xs.toArray slots depth).improve i j w := by
  rw [improve_eq,improve_eq,bestOf,bestOf,shift_test]

theorem shift_run (p : Limits) (old xs : Bytes) (slots depth i : Nat) (w : Token)
    (budget : Nat) (js : List Nat) :
    (indexed p (old++xs).toArray slots depth).run (old.length+i) w budget
        (js.map (old.length+·)) =
      (indexed p xs.toArray slots depth).run i w budget js := by
  induction budget generalizing w js with
  | zero => rfl
  | succ k ih =>
    cases js with
    | nil => rfl
    | cons j js =>
      have room : cap (indexed p (old++xs).toArray slots depth).limits
          (indexed p (old++xs).toArray slots depth).input (old.length+i) =
          cap (indexed p xs.toArray slots depth).limits
            (indexed p xs.toArray slots depth).input i := shift_cap p old xs i
      simp only [List.map_cons,run,room,shift_improve,ih]

/-- Only the first `budget` candidates are read. -/
theorem run_take (g : Graph) (i : Nat) (w : Token) (budget : Nat) (js : List Nat) :
    g.run i w budget (js.take budget) = g.run i w budget js := by
  induction budget generalizing w js with
  | zero => rfl
  | succ k ih =>
    cases js with
    | nil => rfl
    | cons j js => simp only [List.take_succ_cons,run,ih]

/-- Candidates outside the window after the live ones change nothing. -/
theorem run_dead (g : Graph) (i : Nat) (w : Token) (budget : Nat) (js tail : List Nat)
    (out : ∀ j ∈ tail, g.limits.window < i-j) :
    g.run i w budget (js++tail) = g.run i w budget js := by
  induction budget generalizing w js with
  | zero => rfl
  | succ k ih =>
    cases js with
    | nil =>
      rw [List.nil_append,expired g i w _ _ out]
      rfl
    | cons j js => simp only [List.cons_append,run,ih]

/-- The search result at a position that keeps its whole window does
    not depend on the bytes dropped before it. -/
theorem pick_trim (safe : old = [] ∨ p.window ≤ i) (live : i < xs.length)
    (slots depth : Nat) :
    (indexed p (old++xs).toArray slots depth).pick (old.length+i) =
      (indexed p xs.toArray slots depth).pick i := by
  obtain ⟨tail,split,below⟩ := split_row slots depth old xs live
  have out : ∀ j ∈ tail,
      (indexed p (old++xs).toArray slots depth).limits.window < old.length+i-j := by
    intro j mem
    have lt := below j mem
    change p.window < old.length+i-j
    rcases safe with rfl | win
    · simp at lt
    · omega
  have seed : (indexed p (old++xs).toArray slots depth).seed (old.length+i) =
      (indexed p xs.toArray slots depth).seed i := by
    simp only [Graph.seed,indexed,shift_read]
  change (indexed p (old++xs).toArray slots depth).run (old.length+i)
      ((indexed p (old++xs).toArray slots depth).seed (old.length+i)) depth
      (row (build slots (old++xs).toArray) (old.length+i)) =
    (indexed p xs.toArray slots depth).run i ((indexed p xs.toArray slots depth).seed i) depth
      (row (build slots xs.toArray) i)
  rw [← run_take,split,run_dead _ _ _ _ _ _ out,seed,shift_run,run_take]

theorem next_trim (safe : old = [] ∨ p.window ≤ i) (live : i < xs.length)
    (slots depth : Nat) :
    (greedy _ (order p (old++xs).toArray slots depth)).next (old.length+i) =
      (greedy _ (order p xs.toArray slots depth)).next i := by
  change (indexed p (old++xs).toArray slots depth).longestAt (old.length+i) =
    (indexed p xs.toArray slots depth).longestAt i
  rw [longestAt_eq (order _ _ _ _),longestAt_eq (order _ _ _ _)]
  exact pick_trim safe live slots depth

/-- From a position that keeps its whole window, the strategy of the
    job is the serial strategy moved by the dropped length. -/
theorem trimmed (safe : old = [] ∨ p.window ≤ i) (slots depth : Nat) :
    Shifted (greedy _ (order p (old++xs).toArray slots depth))
      (greedy _ (order p xs.toArray slots depth)) old.length i where
  size := by simp [indexed]
  same j le live :=
    next_trim (safe.imp_right (fun win => Nat.le_trans win le))
      (by simpa [indexed] using live) slots depth

theorem parse_trim (safe : old = [] ∨ p.window ≤ i) (slots depth : Nat) :
    parse (greedy _ (order p (old++xs).toArray slots depth)) (old.length+i) =
      parse (greedy _ (order p xs.toArray slots depth)) i :=
  (trimmed safe slots depth).parse (Nat.le_refl _)

theorem front_trim (safe : old = [] ∨ p.window ≤ i) (slots depth stop : Nat) :
    front (greedy _ (order p (old++xs).toArray slots depth)) (old.length+stop)
        (old.length+i) =
      front (greedy _ (order p xs.toArray slots depth)) stop i :=
  (trimmed safe slots depth).front (Nat.le_refl _) stop

theorem land_trim (safe : old = [] ∨ p.window ≤ i) (slots depth stop : Nat) :
    land (greedy _ (order p (old++xs).toArray slots depth)) (old.length+stop)
        (old.length+i) =
      old.length+land (greedy _ (order p xs.toArray slots depth)) stop i :=
  (trimmed safe slots depth).land (Nat.le_refl _) stop

/-- The bytes a job never sees: everything before the window that
    precedes position c of the input. -/
def dropped (p : Limits) (h xs : Bytes) (c : Nat) :=
  (h++xs.take c).take ((h++xs.take c).length-p.window)

variable {h : Bytes} {c : Nat}

theorem dropped_append (p : Limits) (h xs : Bytes) (c : Nat) :
    dropped p h xs c ++ (retain p.window (h++xs.take c) ++ xs.drop c) = h++xs := by
  rw [← List.append_assoc,dropped,retain,List.take_append_drop,List.append_assoc,
    List.take_append_drop]

theorem dropped_start (p : Limits) (h xs : Bytes) (cut : c ≤ xs.length) :
    (dropped p h xs c).length+(retain p.window (h++xs.take c)).length = h.length+c := by
  simp only [dropped,retain_length,List.length_take,List.length_append]
  omega

theorem dropped_safe (p : Limits) (h xs : Bytes) (c : Nat) :
    dropped p h xs c = [] ∨ p.window ≤ (retain p.window (h++xs.take c)).length := by
  rw [retain_length]
  by_cases enough : p.window ≤ (h++xs.take c).length
  · right;omega
  · left;rw [dropped,Nat.sub_eq_zero_of_le (by omega),List.take_zero]

/-- The serial strategy on the whole buffer, split as the bytes a job
    never sees followed by the buffer of that job. -/
theorem serial_split (p : Limits) (slots depth : Nat) (h xs : Bytes) (c : Nat)
    (motive : (a : Bytes) → Strategy (indexed p a.toArray slots depth) → Prop)
    (ok : motive (dropped p h xs c ++ (retain p.window (h++xs.take c) ++ xs.drop c))
      (greedy _ (order _ _ _ _))) :
    motive (h++xs) (greedy _ (order _ _ _ _)) := by
  rw [← dropped_append p h xs c]
  exact ok

/-- A job that keeps only the window before its start computes the
    parse of the serial strategy from that start. -/
theorem encode_tail (p : Limits) (slots depth : Nat) (h xs : Bytes) (cut : c ≤ xs.length) :
    encode p slots depth (retain p.window (h++xs.take c)) (xs.drop c) =
      parse (greedy _ (order p (h++xs).toArray slots depth)) (h.length+c) := by
  refine serial_split p slots depth h xs c
    (fun _ st => encode p slots depth (retain p.window (h++xs.take c)) (xs.drop c) =
      parse st (h.length+c)) ?_
  rw [← dropped_start p h xs cut]
  exact (parse_trim (dropped_safe p h xs c) slots depth).symm

/-- A stop and a landing in the coordinates of the job are the serial
    ones moved by the dropped length. -/
theorem land_tail (p : Limits) (slots depth : Nat) (h xs : Bytes) (cut : c ≤ xs.length)
    (stop : Nat) :
    land (greedy _ (order p (h++xs).toArray slots depth))
        ((dropped p h xs c).length+stop) (h.length+c) =
      (dropped p h xs c).length +
        land (greedy _ (order p (retain p.window (h++xs.take c) ++ xs.drop c).toArray
          slots depth)) stop (retain p.window (h++xs.take c)).length := by
  refine serial_split p slots depth h xs c
    (fun _ st => land st ((dropped p h xs c).length+stop) (h.length+c) =
      (dropped p h xs c).length +
        land (greedy _ (order p (retain p.window (h++xs.take c) ++ xs.drop c).toArray
          slots depth)) stop (retain p.window (h++xs.take c)).length) ?_
  rw [← dropped_start p h xs cut]
  exact land_trim (dropped_safe p h xs c) slots depth stop

theorem front_tail (p : Limits) (slots depth : Nat) (h xs : Bytes) (cut : c ≤ xs.length)
    (stop : Nat) :
    front (greedy _ (order p (h++xs).toArray slots depth))
        ((dropped p h xs c).length+stop) (h.length+c) =
      front (greedy _ (order p (retain p.window (h++xs.take c) ++ xs.drop c).toArray
        slots depth)) stop (retain p.window (h++xs.take c)).length := by
  refine serial_split p slots depth h xs c
    (fun _ st => front st ((dropped p h xs c).length+stop) (h.length+c) =
      front (greedy _ (order p (retain p.window (h++xs.take c) ++ xs.drop c).toArray
        slots depth)) stop (retain p.window (h++xs.take c)).length) ?_
  rw [← dropped_start p h xs cut]
  exact front_trim (dropped_safe p h xs c) slots depth stop

/-- Two jobs, end to end. The second job keeps the window before
    position c and the input after it, and visits position q of its own
    buffer. If the serial walk visits the same byte, the serial output
    is the first job's tokens before it and the second job's own tokens
    after it. -/
theorem encode_merge (p : Limits) (slots depth : Nat) (h xs : Bytes) {q : Nat}
    (cut : c ≤ xs.length)
    (left : land (greedy _ (order p (h++xs).toArray slots depth))
      ((dropped p h xs c).length+q) h.length = (dropped p h xs c).length+q)
    (right : land (greedy _ (order p (retain p.window (h++xs.take c) ++ xs.drop c).toArray
      slots depth)) q (retain p.window (h++xs.take c)).length = q) :
    encode p slots depth h xs =
      front (greedy _ (order p (h++xs).toArray slots depth))
          ((dropped p h xs c).length+q) h.length ++
        (encode p slots depth (retain p.window (h++xs.take c)) (xs.drop c)).drop
          (front (greedy _ (order p (retain p.window (h++xs.take c) ++ xs.drop c).toArray
            slots depth)) q (retain p.window (h++xs.take c)).length).length := by
  have meet := land_tail p slots depth h xs cut q
  rw [right] at meet
  rw [encode_tail p slots depth h xs cut,← front_tail p slots depth h xs cut q]
  exact merge left meet

/-- A visit that a job observes in its own buffer is a visit of the
    serial walk from the start of that job. -/
theorem visit_tail (p : Limits) (slots depth : Nat) (h xs : Bytes) {q : Nat}
    (cut : c ≤ xs.length)
    (seen : land (greedy _ (order p (retain p.window (h++xs.take c) ++ xs.drop c).toArray
      slots depth)) q (retain p.window (h++xs.take c)).length = q) :
    land (greedy _ (order p (h++xs).toArray slots depth))
        ((dropped p h xs c).length+q) (h.length+c) = (dropped p h xs c).length+q := by
  rw [land_tail p slots depth h xs cut q,seen]

/-- Tokens before `stop` that the job started at c computes from its
    own buffer. Both positions count from the start of the input. -/
def own (p : Limits) (slots depth : Nat) (h xs : Bytes) (c stop : Nat) : List Token :=
  front (greedy _ (order p (retain p.window (h++xs.take c) ++ xs.drop c).toArray slots depth))
    (h.length+stop-(dropped p h xs c).length) (retain p.window (h++xs.take c)).length

theorem own_eq (p : Limits) (slots depth : Nat) (h xs : Bytes) {stop : Nat}
    (cut : c ≤ xs.length) (le : c ≤ stop) :
    own p slots depth h xs c stop =
      front (greedy _ (order p (h++xs).toArray slots depth)) (h.length+stop) (h.length+c) := by
  have start := dropped_start p h xs cut
  have tail := front_tail p slots depth h xs cut (h.length+stop-(dropped p h xs c).length)
  rw [show (dropped p h xs c).length+(h.length+stop-(dropped p h xs c).length) =
    h.length+stop by omega] at tail
  exact tail.symm

/-- Every job keeps only its window. Each contributes the part of its
    own token list between its meeting position and the next one.
    Positions count from the start of the input. -/
def owned (p : Limits) (slots depth : Nat) (h xs : Bytes) : Job → List Job → List Token
  | a, [] =>
    (encode p slots depth (retain p.window (h++xs.take a.start)) (xs.drop a.start)).drop
      (own p slots depth h xs a.start a.meet).length
  | a, b::rest =>
    (own p slots depth h xs a.start b.meet).drop (own p slots depth h xs a.start a.meet).length ++
      owned p slots depth h xs b rest

/-- A job of the input in the positions of the serial buffer. -/
def Job.after (n : Nat) (a : Job) : Job := ⟨n+a.start,n+a.meet⟩

/-- Any number of jobs that each keep only their window. Under the
    facts of `Linked` their slices are the serial parse from the first
    meeting position. -/
theorem owned_eq (p : Limits) (slots depth : Nat) (h xs : Bytes) (a : Job) (rest : List Job)
    (ok : Linked (greedy _ (order p (h++xs).toArray slots depth)) (a.after h.length)
      (rest.map (Job.after h.length)))
    (cuts : ∀ j ∈ a::rest, j.start ≤ xs.length) :
    owned p slots depth h xs a rest =
      parse (greedy _ (order p (h++xs).toArray slots depth)) (h.length+a.meet) := by
  have key : owned p slots depth h xs a rest =
      slices (greedy _ (order p (h++xs).toArray slots depth)) (a.after h.length)
        (rest.map (Job.after h.length)) := by
    induction rest generalizing a with
    | nil =>
      cases ok with
      | last visit =>
        have far := land_ge (greedy _ (order p (h++xs).toArray slots depth))
          (a.after h.length).meet (a.after h.length).start
        rw [visit] at far
        simp only [Job.after] at far
        have cut := cuts a (by simp)
        simp only [owned,List.map_nil,slices,Job.after]
        rw [own_eq p slots depth h xs cut (by omega),encode_tail p slots depth h xs cut]
    | cons b rest ih =>
      cases ok with
      | next visit reach le more =>
        have far := land_ge (greedy _ (order p (h++xs).toArray slots depth))
          (a.after h.length).meet (a.after h.length).start
        rw [visit] at far
        simp only [Job.after] at far le
        have cut := cuts a (by simp)
        simp only [owned,List.map_cons,slices]
        rw [ih b more (fun j mem => cuts j (by simp at mem ⊢; right; exact mem)),
          own_eq p slots depth h xs cut (by omega),own_eq p slots depth h xs cut (by omega)]
        rfl
  rw [key]
  exact stitched ok

/-- The first job starts at the origin. Jobs that never see more than
    their window then spell the serial encoding, for any number of
    jobs. -/
theorem owned_serial (p : Limits) (slots depth : Nat) (h xs : Bytes) (rest : List Job)
    (ok : Linked (greedy _ (order p (h++xs).toArray slots depth)) ⟨h.length,h.length⟩
      (rest.map (Job.after h.length)))
    (cuts : ∀ j ∈ rest, j.start ≤ xs.length) :
    owned p slots depth h xs ⟨0,0⟩ rest = encode p slots depth h xs := by
  have first : Linked (greedy _ (order p (h++xs).toArray slots depth))
      (Job.after h.length ⟨0,0⟩) (rest.map (Job.after h.length)) := ok
  exact owned_eq p slots depth h xs ⟨0,0⟩ rest first (by
    intro j mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.zero_le _
    · exact cuts j tail)

end Graph
end RCompress.LZ
