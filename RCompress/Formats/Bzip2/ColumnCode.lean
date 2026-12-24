import RCompress.Formats.Bzip2.Groups

/-!
The last column as symbols.

A byte is written as its place in a list with the latest bytes at the front. A run of
the front byte is a number with the digits 1 and 2, the lowest one first. The module
proves that the reader gets the column back from these symbols.
-/
namespace RCompress.Bzip2

/-- The digits of a run as symbols: 0 stands for the digit 1 and 1 for the digit 2. -/
def runDigits (n : Nat) : List Nat :=
  if n = 0 then [] else ((n-1)%2)::runDigits ((n-1)/2)
termination_by n
decreasing_by omega

/-- The symbols of the rest of a column behind a run of the front byte. The last symbol
    marks the end of the block. -/
def columnSymbols (last : Nat) : List UInt8 → Nat → List UInt8 → List Nat
  | _, run, [] => runDigits run++[last]
  | order, run, x::xs =>
    let i := order.idxOf x
    if i = 0 then columnSymbols last order (run+1) xs
    else runDigits run++(i+1)::columnSymbols last (x::(order.take i++order.drop (i+1))) 0 xs

variable {S : Type} {symbol : S → Except Fault (Nat × S)} {s t : S} {order out xs : List UInt8}
  {vs : List Nat} {last limit fuel run unit m : Nat}

theorem yields_append {us : List Nat} (all : Yields symbol s (us++vs) t) :
    ∃ mid, Yields symbol s us mid ∧ Yields symbol mid vs t := by
  induction us generalizing s with
  | nil => exact ⟨s,rfl,all⟩
  | cons u us ih =>
    obtain ⟨next,now,rest⟩ := all
    obtain ⟨mid,front,back⟩ := ih rest
    exact ⟨mid,⟨next,now,front⟩,back⟩

/-- The reader adds up the digits of a run. -/
theorem column_run (n : Nat) (all : Yields symbol s (runDigits n) t)
    (enough : (runDigits n).length ≤ fuel) (fits : out.length+(run+n*unit) ≤ limit) :
    ∃ unit', column symbol last limit fuel s order run unit out =
      column symbol last limit (fuel-(runDigits n).length) t order (run+n*unit) unit' out := by
  induction n using Nat.strongRecOn generalizing s fuel run unit with
  | ind n ih =>
    rw [runDigits] at all enough ⊢
    by_cases zero : n = 0
    · subst zero
      simp only [↓reduceIte] at all ⊢
      cases all
      exact ⟨unit,by simp⟩
    · simp only [zero,↓reduceIte] at all enough ⊢
      obtain ⟨next,now,rest⟩ := all
      rw [List.length_cons] at enough ⊢
      obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
      have split : run+n*unit = run+((n-1)%2+1)*unit+(n-1)/2*(2*unit) := by
        have : n = (n-1)%2+1+(n-1)/2*2 := by omega
        conv => lhs; rw [this]
        grind
      rw [split] at fits ⊢
      obtain ⟨unit',eq⟩ := ih ((n-1)/2) (by omega) rest (fuel := fuel) (by omega)
        (run := run+((n-1)%2+1)*unit) (unit := 2*unit) fits
      refine ⟨unit',?_⟩
      rw [column]
      simp only [now]
      rw [ite_eq_left (Nat.mod_lt _ (by omega)),ite_eq_right (by omega),eq]
      rw [Nat.add_sub_add_right]

theorem idxOf_zero {x : UInt8} (mem : x ∈ order) (zero : order.idxOf x = 0) :
    order.headD 0 = x := by
  have lt : order.idxOf x < order.length := List.idxOf_lt_length_of_mem mem
  have at_ := List.getElem_idxOf lt
  rw [List.headD_eq_head?_getD,List.head?_eq_getElem?]
  simp only [zero] at at_ lt
  rw [List.getElem?_eq_getElem lt,Option.getD_some,at_]

/-- **The reader gets the column back.** `order` is the list of the bytes in use. -/
theorem column_back (some_ : order ≠ []) (inside : ∀ x ∈ xs, x ∈ order)
    (end_ : last = order.length+1) (all : Yields symbol s (columnSymbols last order run xs) t)
    (enough : (columnSymbols last order run xs).length ≤ fuel)
    (fits : out.length+run+xs.length ≤ limit) :
    column symbol last limit fuel s order 0 1 out =
      .ok (out.reverse++List.replicate run (order.headD 0)++xs,t) := by
  have many := List.length_pos_iff.mpr some_
  induction xs generalizing order run out s fuel with
  | nil =>
    rw [columnSymbols] at all enough
    rw [List.length_append,List.length_singleton] at enough
    obtain ⟨mid,digits_,stop⟩ := yields_append all
    obtain ⟨unit',eq⟩ := column_run (last := last) (limit := limit) (order := order) (run := 0)
      (unit := 1) (out := out) run digits_ (fuel := fuel) (by omega) (by omega)
    obtain ⟨next,now,same⟩ := stop
    obtain ⟨left,left_⟩ : ∃ k, fuel-(runDigits run).length = k+1 :=
      ⟨fuel-(runDigits run).length-1,by omega⟩
    rw [eq,left_,column]
    simp only [now]
    rw [ite_eq_right (by omega),ite_eq_left trivial,Nat.zero_add,Nat.mul_one,same]
    simp
  | cons x xs ih =>
    have mem := inside x List.mem_cons_self
    have rest := fun y my => inside y (List.mem_cons_of_mem x my)
    rw [columnSymbols] at all enough
    rw [List.length_cons] at fits
    by_cases front : order.idxOf x = 0
    · simp only [front,↓reduceIte] at all enough
      rw [ih some_ rest end_ all enough (by omega) many,idxOf_zero mem front]
      simp [List.replicate_succ']
    · simp only [front,↓reduceIte] at all enough
      rw [List.length_append,List.length_cons] at enough
      obtain ⟨mid,digits_,more⟩ := yields_append all
      obtain ⟨unit',eq⟩ := column_run (last := last) (limit := limit) (order := order) (run := 0)
        (unit := 1) (out := out) run digits_ (fuel := fuel) (by omega) (by omega)
      obtain ⟨next,now,later⟩ := more
      obtain ⟨left,left_⟩ : ∃ k, fuel-(runDigits run).length = k+1 :=
        ⟨fuel-(runDigits run).length-1,by omega⟩
      have lt : order.idxOf x < order.length := List.idxOf_lt_length_of_mem mem
      have hit : pick (order.idxOf x+1-1) order =
          some (x,x::(order.take (order.idxOf x)++order.drop (order.idxOf x+1))) := by
        rw [pick,Nat.add_sub_cancel,List.getElem?_eq_getElem lt,List.getElem_idxOf]
        rfl
      have size : (x::(order.take (order.idxOf x)++order.drop (order.idxOf x+1))).length =
          order.length := by
        rw [List.length_cons,List.length_append,List.length_take,List.length_drop]
        omega
      have stay : ∀ y ∈ xs, y ∈ x::(order.take (order.idxOf x)++
          order.drop (order.idxOf x+1)) := by
        intro y my
        have old := rest y my
        rw [← List.take_append_drop (order.idxOf x) order,List.drop_eq_getElem_cons lt,
          List.getElem_idxOf] at old
        simp only [List.mem_append,List.mem_cons] at old ⊢
        rcases old with a | a | a
        · exact .inr (.inl a)
        · exact .inl a
        · exact .inr (.inr a)
      rw [eq,left_,column]
      simp only [now]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),hit]
      simp only
      rw [Nat.zero_add,Nat.mul_one,ite_eq_right (by omega)]
      rw [ih (by simp) stay (by omega) later (by omega) (by simp;omega) (by omega)]
      simp

end RCompress.Bzip2
