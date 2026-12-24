import RCompress.Formats.Bzip2.CodeWords

/-!
Symbols in groups of fifty.

Every group names one of the tables of the block. The writer spells each symbol with
the table of its group, and the reader gets the symbols back. Which table a group names
is free, as long as it has a word for every symbol of the group.
-/
namespace RCompress.Bzip2
open Wire

/-- A table that a block may hold. -/
structure Table (lengths : List Nat) : Prop where
  size : ∀ l ∈ lengths, 1 ≤ l ∧ l ≤ longest
  fits : (Code.make lengths).overfull = false

/-- The words of some symbols. `later` holds the tables of the next groups, `now` the one
    in use and `left` the number of symbols that still use it. -/
def spellAll : List (List Nat) → List Nat → Nat → List Nat → Bits
  | _, _, _, [] => []
  | t::later, _, 0, v::vs => codeWord t v++spellAll later t (groupSize-1) vs
  | [], _, 0, _::_ => []
  | later, now, left+1, v::vs => codeWord now v++spellAll later now left vs

/-- Every symbol has a word in the table of its group. -/
def Spelled : List (List Nat) → List Nat → Nat → List Nat → Prop
  | _, _, _, [] => True
  | t::later, _, 0, v::vs => v < t.length ∧ Spelled later t (groupSize-1) vs
  | [], _, 0, _::_ => False
  | later, now, left+1, v::vs => v < now.length ∧ Spelled later now left vs

/-- A source of symbols that gives these symbols one after another. -/
def Yields {S : Type} (symbol : S → Except Fault (Nat × S)) : S → List Nat → S → Prop
  | s, [], t => s = t
  | s, v::vs, t => ∃ next, symbol s = .ok (v,next) ∧ Yields symbol next vs t

variable {input : ByteArray} {tables later : List (List Nat)} {now lengths : List Nat}
  {vs selectors : List Nat} {v left pos : Nat}

theorem table_word (ok : Table lengths) (inside : v < lengths.length)
    (all : At input pos (codeWord lengths v)) :
    (Code.make lengths).read input pos (Code.make lengths).counts 0 0 0 =
      .ok (v,pos+(codeWord lengths v).length) := by
  have hit : lengths[v]? = some lengths[v] := List.getElem?_eq_getElem inside
  obtain ⟨low,high⟩ := ok.size _ (List.getElem_mem inside)
  have length : (codeWord lengths v).length = lengths[v] := by
    rw [codeWord,digits_length,hit,Option.getD_some]
  rw [length]
  exact read_word hit low high (word_fits ok.fits hit low high) all

theorem next_same {codes : List Code} {code : Code} {later : List Nat} {next : Nat}
    (read : code.read input pos code.counts 0 0 0 = .ok (v,next)) :
    nextSymbol input codes ⟨later,code,left+1,pos⟩ = .ok (v,⟨later,code,left,next⟩) := by
  unfold nextSymbol
  simp only [Nat.add_one_ne_zero,↓reduceIte,pure_bind,read]
  rfl

theorem next_new {codes : List Code} {code old : Code} {later : List Nat} {i next : Nat}
    (hit : codes[i]? = some code) (fine : code.overfull = false)
    (read : code.read input pos code.counts 0 0 0 = .ok (v,next)) :
    nextSymbol input codes ⟨i::later,old,0,pos⟩ = .ok (v,⟨later,code,groupSize-1,next⟩) := by
  unfold nextSymbol
  simp only [↓reduceIte,hit,fine,Bool.false_eq_true,pure_bind,read]
  rfl

theorem word_long (ok : Table lengths) (inside : v < lengths.length) :
    1 ≤ (codeWord lengths v).length := by
  rw [codeWord,digits_length,List.getElem?_eq_getElem inside,Option.getD_some]
  exact (ok.size _ (List.getElem_mem inside)).1

/-- **The reader gets the symbols of every group.** A symbol takes at least one bit. -/
theorem groups_read {code : Code} (good : ∀ t ∈ tables, Table t)
    (known : ∀ i ∈ selectors, i < tables.length) (use : left = 0 ∨ Table now ∧ code = Code.make now)
    (ok : Spelled (selectors.map fun i => tables[i]?.getD []) now left vs)
    (all : At input pos (spellAll (selectors.map fun i => tables[i]?.getD []) now left vs)) :
    vs.length ≤ (spellAll (selectors.map fun i => tables[i]?.getD []) now left vs).length ∧
    ∃ last : Cursor, last.pos =
        pos+(spellAll (selectors.map fun i => tables[i]?.getD []) now left vs).length ∧
      Yields (nextSymbol input (tables.map Code.make)) ⟨selectors,code,left,pos⟩ vs last := by
  induction vs generalizing selectors now left pos code with
  | nil => exact ⟨Nat.zero_le _,_,by simp [spellAll],rfl⟩
  | cons v vs ih =>
    cases left with
    | succ left =>
      obtain ⟨table,rfl⟩ := use.resolve_left (Nat.succ_ne_zero left)
      rw [spellAll] at all ⊢
      obtain ⟨here,rest⟩ := at_append.mp all
      rw [Spelled] at ok
      obtain ⟨more,last,at_,later⟩ := ih known (.inr ⟨table,rfl⟩) ok.2 rest
      refine ⟨?_,last,?_,_,next_same (table_word table ok.1 here),later⟩
      · have := word_long table ok.1
        rw [List.length_append,List.length_cons]
        omega
      · rw [at_,List.length_append,Nat.add_assoc]
    | zero =>
      cases selectors with
      | nil => exact ok.elim
      | cons i selectors =>
        have inside := known i List.mem_cons_self
        have own : tables[i]?.getD [] = tables[i] := by
          rw [List.getElem?_eq_getElem inside,Option.getD_some]
        have table : Table tables[i] := good _ (List.getElem_mem inside)
        have hit : (tables.map Code.make)[i]? = some (Code.make tables[i]) := by
          rw [List.getElem?_map,List.getElem?_eq_getElem inside]
          rfl
        rw [List.map_cons,own] at all ok ⊢
        rw [spellAll] at all ⊢
        obtain ⟨here,rest⟩ := at_append.mp all
        rw [Spelled] at ok
        obtain ⟨more,last,at_,later⟩ := ih
          (fun j mem => known j (List.mem_cons_of_mem _ mem)) (.inr ⟨table,rfl⟩) ok.2 rest
        refine ⟨?_,last,?_,_,next_new hit table.fits (table_word table ok.1 here),later⟩
        · have := word_long table ok.1
          rw [List.length_append,List.length_cons]
          omega
        · rw [at_,List.length_append,Nat.add_assoc]

/-- Enough groups and tables with a word for every symbol are all that a writer needs. -/
theorem spelled_enough (words : ∀ v ∈ vs, ∀ t ∈ later, v < t.length)
    (own : ∀ v ∈ vs, left ≠ 0 → v < now.length) (enough : vs.length ≤ left+groupSize*later.length) :
    Spelled later now left vs := by
  induction vs generalizing later now left with
  | nil => simp [Spelled]
  | cons v vs ih =>
    rw [List.length_cons] at enough
    cases left with
    | succ left =>
      rw [Spelled]
      exact ⟨own v List.mem_cons_self (Nat.succ_ne_zero _),
        ih (fun u mem => words u (List.mem_cons_of_mem _ mem))
          (fun u mem _ => own u (List.mem_cons_of_mem _ mem) (Nat.succ_ne_zero _)) (by omega)⟩
    | zero =>
      cases later with
      | nil => simp at enough
      | cons t later =>
        rw [Spelled]
        have big : 1 ≤ groupSize := by decide
        rw [List.length_cons,Nat.mul_succ] at enough
        exact ⟨words v List.mem_cons_self t List.mem_cons_self,
          ih (fun u mem w mw => words u (List.mem_cons_of_mem _ mem) w (List.mem_cons_of_mem _ mw))
            (fun u mem _ => words u (List.mem_cons_of_mem _ mem) t List.mem_cons_self)
            (by omega)⟩

end RCompress.Bzip2
