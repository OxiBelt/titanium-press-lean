import Init

/-!
One cycle of a permutation read from several places.

A block of bzip2 is restored by a walk through its rows. Every row has one byte and
the number of the next row. The serial walk takes n steps from the origin. Here some
rows are marked, the origin among them. A chain starts at every marked row and stops
at the next one. The chains do not depend on each other. Joined from the origin on,
each at the row where the one before it stopped, they are one turn of the cycle. If
the cycle is shorter than the block, the turn is repeated.

The marks are arbitrary. All chains together take at most n steps, also for rows that
do not form one cycle.
-/
namespace RCompress.MarkedWalk

variable {T : Type} {next : Nat → Nat} {label : Nat → T} {mark : Nat → Bool}
  {n m k d r s i j fuel origin : Nat}

/-- The labels of m steps from row r. -/
def serial (next : Nat → Nat) (label : Nat → T) : Nat → Nat → List T
  | 0, _ => []
  | m+1, r => label r::serial next label m (next r)

/-- The row after m steps from row r. -/
def after (next : Nat → Nat) : Nat → Nat → Nat
  | 0, r => r
  | m+1, r => after next m (next r)

/-- The labels from a row to the next marked one, and that row. -/
def chain (next : Nat → Nat) (label : Nat → T) (mark : Nat → Bool) : Nat → Nat → List T × Nat
  | 0, r => ([],r)
  | m+1, r =>
    if mark (next r) then ([label r],next r)
    else (label r::(chain next label mark m (next r)).1,(chain next label mark m (next r)).2)

/-- Join chains until one stops at the origin. -/
def join (next : Nat → Nat) (label : Nat → T) (mark : Nat → Bool) (fuel origin : Nat) :
    Nat → Nat → List T
  | 0, _ => []
  | k+1, r =>
    if (chain next label mark fuel r).2 = origin then (chain next label mark fuel r).1
    else (chain next label mark fuel r).1++
      join next label mark fuel origin k (chain next label mark fuel r).2

/-- Repeat a turn up to n labels. -/
def turns (n : Nat) (turn : List T) : List T := (List.replicate n turn).flatten.take n

@[simp] theorem serial_length (m r : Nat) : (serial next label m r).length = m := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih => rw [serial,List.length_cons,ih]

theorem serial_add (a b r : Nat) :
    serial next label (a+b) r = serial next label a r++serial next label b (after next a r) := by
  induction a generalizing r with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih =>
    rw [Nat.succ_add,serial,ih]
    rfl

theorem after_add (a b r : Nat) : after next (a+b) r = after next b (after next a r) := by
  induction a generalizing r with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih =>
    rw [Nat.succ_add,after,ih]
    rfl

/-- A chain stops at the first marked row. -/
theorem chain_stop (pos : 1 ≤ d) (le : d ≤ fuel) (hit : mark (after next d r) = true) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ mark (after next m r) = true ∧
      (∀ i, 1 ≤ i → i < m → mark (after next i r) = false) ∧
      chain next label mark fuel r = (serial next label m r,after next m r) := by
  induction fuel generalizing d r with
  | zero => omega
  | succ fuel ih =>
    by_cases now : mark (next r) = true
    · exact ⟨1,Nat.le_refl 1,pos,now,fun i _ _ => by omega,by rw [chain,ite_eq_left now];rfl⟩
    · obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1,by omega⟩
      have more : 1 ≤ e := by
        cases e with
        | zero => exact absurd hit now
        | succ e => omega
      obtain ⟨m,low,high,there,none,eq⟩ := ih (r := next r) more (by omega) hit
      refine ⟨m+1,by omega,by omega,there,fun i one lt => ?_,?_⟩
      · obtain ⟨i,rfl⟩ : ∃ a, i = a+1 := ⟨i-1,by omega⟩
        cases i with
        | zero => exact Bool.eq_false_iff.mpr now
        | succ i => exact none (i+1) (by omega) (by omega)
      · rw [chain,ite_eq_right now,eq]
        rfl

/-- **Joined chains are the serial walk**, up to the first return to the origin. -/
theorem join_serial (own : mark origin = true) (pos : 1 ≤ d) (short : d ≤ k) (le : d ≤ fuel)
    (back : after next d r = origin) (first : ∀ i, 1 ≤ i → i < d → after next i r ≠ origin) :
    join next label mark fuel origin k r = serial next label d r := by
  induction k generalizing d r with
  | zero => omega
  | succ k ih =>
    obtain ⟨m,low,high,_,_,eq⟩ := chain_stop (next := next) (label := label) (mark := mark)
      pos le (by rw [back];exact own)
    rw [join,eq]
    by_cases same : m = d
    · rw [same]
      simp only [back,↓reduceIte]
    · have on : after next m r ≠ origin := first m low (by omega)
      simp only [on,↓reduceIte]
      have rest : after next (d-m) (after next m r) = origin := by
        rw [← after_add,Nat.add_sub_cancel' high]
        exact back
      rw [ih (d := d-m) (by omega) (by omega) (by omega) rest fun i one lt => ?_,← serial_add,
        Nat.add_sub_cancel' high]
      rw [← after_add]
      exact first (m+i) (by omega) (by omega)

/-! ## Permutations return -/

/-- The rows 0 to n-1 and a step that leads from different rows to different rows. -/
structure Rows (n : Nat) (next : Nat → Nat) : Prop where
  inside : ∀ r < n, next r < n
  apart : ∀ r < n, ∀ s < n, next r = next s → r = s

theorem Rows.after_inside (rows : Rows n next) (m : Nat) (lt : r < n) : after next m r < n := by
  induction m generalizing r with
  | zero => exact lt
  | succ m ih => exact ih (rows.inside r lt)

theorem Rows.after_apart (rows : Rows n next) (m : Nat) (lr : r < n) (ls : s < n)
    (same : after next m r = after next m s) : r = s := by
  induction m generalizing r s with
  | zero => exact same
  | succ m ih =>
    exact rows.apart r lr s ls (ih (rows.inside r lr) (rows.inside s ls) same)

/-- The walk is back at its start after at most n steps. -/
theorem Rows.back (rows : Rows n next) (lt : r < n) :
    ∃ d, 1 ≤ d ∧ d ≤ n ∧ after next d r = r := by
  refine Classical.byContradiction fun never => ?_
  have once : ((List.range (n+1)).map fun i => after next i r).Nodup := by
    refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun {i j} mi mj lt' same => ?_)
    have hi := List.mem_range.mp mi
    have hj := List.mem_range.mp mj
    refine never ⟨j-i,by omega,by omega,?_⟩
    refine (rows.after_apart i lt (rows.after_inside (j-i) lt) ?_).symm
    rw [← after_add,show j-i+i = j by omega]
    exact same
  have few := once.length_le_of_subset (l₂ := List.range n) fun x mem => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (rows.after_inside i lt)
  simp at few
  omega

theorem least {P : Nat → Prop} (some : ∃ d, P d) : ∃ d, P d ∧ ∀ i < d, ¬P i := by
  obtain ⟨d,have_⟩ := some
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases early : ∃ i < d, P i
    · obtain ⟨i,lt,hit⟩ := early
      exact ih i lt hit
    · exact ⟨d,have_,fun i lt hit => early ⟨i,lt,hit⟩⟩

theorem serial_turns (back : after next d r = r) (k : Nat) :
    (List.replicate k (serial next label d r)).flatten = serial next label (k*d) r := by
  induction k with
  | zero => rw [Nat.zero_mul];rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm,serial_add,back]

/-- **Any marks give the serial text.** The origin is marked. The chains can be read in any
    order or at the same time. -/
theorem chains_serial (rows : Rows n next) (lt : origin < n) (own : mark origin = true) :
    turns n (join next label mark n origin n origin) = serial next label n origin := by
  obtain ⟨d,⟨pos,le,back⟩,first⟩ := least (rows.back lt)
  have turn : join next label mark n origin n origin = serial next label d origin :=
    join_serial own pos le le back fun i one lt hit => first i lt ⟨one,by omega,hit⟩
  rw [turn,turns,serial_turns back,show n*d = n+(n*d-n) by
    have := Nat.mul_le_mul_left n pos
    omega]
  rw [serial_add,List.take_left' (serial_length ..)]

/-! ## The work of all chains -/

theorem serial_rows (m r : Nat) :
    serial next label m r = (List.range m).map fun i => label (after next i r) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [serial_add,ih,List.range_succ,List.map_append]
    rfl

/-- The rows that a chain visits. -/
def visits (next : Nat → Nat) (mark : Nat → Bool) (fuel r : Nat) : List Nat :=
  (chain next id mark fuel r).1

/-- Two chains meet only if they are the same one at the same step. -/
theorem Rows.meet (rows : Rows n next) (ls : s < n) (lr : r < n) (on : mark s = true)
    (none : ∀ i, 1 ≤ i → i < m → mark (after next i r) = false) (le : i ≤ j) (lt : j < m)
    (same : after next i s = after next j r) : i = j ∧ s = r := by
  have back : s = after next (j-i) r := by
    refine rows.after_apart i ls (rows.after_inside _ lr) ?_
    rw [same,← after_add,Nat.sub_add_cancel le]
  by_cases eq : i = j
  · subst eq
    rw [Nat.sub_self] at back
    exact ⟨rfl,back⟩
  · have := none (j-i) (by omega) (by omega)
    rw [← back,on] at this
    contradiction

/-- **All chains together visit a row at most once**, so they take at most n steps. -/
theorem visits_once (rows : Rows n next) {starts : List Nat} (once : starts.Nodup)
    (all : ∀ s ∈ starts, s < n ∧ mark s = true) :
    (starts.flatMap (visits next mark n)).Nodup ∧
      (starts.flatMap (visits next mark n)).length ≤ n := by
  have shape (s : Nat) (mem : s ∈ starts) :
      ∃ m, visits next mark n s = (List.range m).map (fun i => after next i s) ∧
        ∀ i, 1 ≤ i → i < m → mark (after next i s) = false := by
    obtain ⟨lt,on⟩ := all s mem
    obtain ⟨d,pos,le,back⟩ := rows.back lt
    obtain ⟨m,_,_,_,none,eq⟩ := chain_stop (next := next) (label := id) (mark := mark)
      pos le (by rw [back];exact on)
    refine ⟨m,?_,none⟩
    rw [visits,eq,serial_rows]
    rfl
  have distinct : (starts.flatMap (visits next mark n)).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun s mem => ?_,once.imp_of_mem fun {s r} ms mr ne => ?_⟩
    · obtain ⟨m,eq,none⟩ := shape s mem
      rw [eq]
      refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun {i j} _ mj lt same => ?_)
      have := (rows.meet (all s mem).1 (all s mem).1 (all s mem).2 none (Nat.le_of_lt lt)
        (List.mem_range.mp mj) same).1
      omega
    · obtain ⟨a,eqs,nones⟩ := shape s ms
      obtain ⟨b,eqr,noner⟩ := shape r mr
      rw [eqs,eqr]
      intro x left y right same
      obtain ⟨i,mi,rfl⟩ := List.mem_map.mp left
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp right
      rcases Nat.le_total i j with le | le
      · exact ne (rows.meet (all s ms).1 (all r mr).1 (all s ms).2 noner le
          (List.mem_range.mp mj) same).2
      · exact ne (rows.meet (all r mr).1 (all s ms).1 (all r mr).2 nones le
          (List.mem_range.mp mi) same.symm).2.symm
  refine ⟨distinct,?_⟩
  have few := distinct.length_le_of_subset (l₂ := List.range n) fun x mem => by
    obtain ⟨s,ms,here⟩ := List.mem_flatMap.mp mem
    obtain ⟨m,eq,_⟩ := shape s ms
    rw [eq] at here
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp here
    exact List.mem_range.mpr (rows.after_inside i (all s ms).1)
  simpa using few

end RCompress.MarkedWalk
