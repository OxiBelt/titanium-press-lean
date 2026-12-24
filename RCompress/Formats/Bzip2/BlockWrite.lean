import RCompress.Formats.Bzip2.ColumnCode
import RCompress.Formats.Bzip2.BlockHead
import RCompress.Formats.Bzip2.BlockBack

/-!
One block as bits and back.

An encoder is free in four things: the order of equal rotations, the row that it names
for the text, the tables and which table a group of symbols uses. The module proves for
every such choice that the reader gets the text of the block, whatever stands in front
of the block or behind it. So nothing depends on how an encoder searches, and a worker
that improves its tables cannot make a file that is wrong.
-/
namespace RCompress.Bzip2
open Wire

/-- What an encoder chooses for one block. -/
structure Choice where
  rows : List Nat
  origin : Nat
  tables : List (List Nat)
  /-- The table of every group. More groups than needed do no harm. -/
  selectors : List Nat

/-- The bytes that occur in a text. -/
def uses (x : List UInt8) (n : Nat) : Bool := decide (UInt8.ofNat n ∈ x)

/-- The symbols of a block. -/
def symbolsOf (x : List UInt8) (rows : List Nat) : List Nat :=
  columnSymbols ((usedList (uses x)).length+1) (usedList (uses x)) 0 (lastColumn x rows)

/-- The bits of a block behind its mark. -/
def blockBits (x : List UInt8) (stored : Nat) (c : Choice) : Bits :=
  headBits stored c.origin (uses x) c.tables c.selectors++
    spellAll (c.selectors.map fun i => c.tables[i]?.getD []) [] 0 (symbolsOf x c.rows)

/-- The conditions that the format sets. -/
structure Choice.Valid (c : Choice) (x : List UInt8) : Prop where
  sorted : Sorted x c.rows
  inside : c.origin < c.rows.length
  own : sortedRow x c.rows c.origin = x
  few : 2 ≤ c.tables.length
  most : c.tables.length ≤ 6
  /-- A length for every byte in use, for the two digits of runs and for the end. -/
  wide : ∀ t ∈ c.tables, t.length = (usedList (uses x)).length+2
  good : ∀ t ∈ c.tables, Table t
  cap : c.selectors.length ≤ mostSelectors
  known : ∀ i ∈ c.selectors, i < c.tables.length
  enough : (symbolsOf x c.rows).length ≤ groupSize*c.selectors.length

variable {x : List UInt8} {c : Choice} {input : ByteArray} {pos stored limit : Nat}

theorem runDigits_small (n : Nat) : ∀ v ∈ runDigits n, v < 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [runDigits]
    split
    · simp
    · exact List.forall_mem_cons.mpr ⟨Nat.mod_lt _ (by omega),ih _ (by omega)⟩

theorem columnSymbols_small {last run : Nat} {order xs : List UInt8} (some_ : order ≠ [])
    (inside : ∀ y ∈ xs, y ∈ order) (end_ : last = order.length+1) :
    ∀ v ∈ columnSymbols last order run xs, v < order.length+2 := by
  have many := List.length_pos_iff.mpr some_
  induction xs generalizing order run with
  | nil =>
    intro v mem
    rw [columnSymbols,List.mem_append,List.mem_singleton] at mem
    rcases mem with a | rfl
    · have := runDigits_small run v a
      omega
    · omega
  | cons x xs ih =>
    have mem := inside x List.mem_cons_self
    have rest := fun y my => inside y (List.mem_cons_of_mem x my)
    have lt : order.idxOf x < order.length := List.idxOf_lt_length_of_mem mem
    rw [columnSymbols]
    by_cases front : order.idxOf x = 0
    · simp only [front,↓reduceIte]
      exact ih some_ rest end_ many
    · simp only [front,↓reduceIte]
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
      have later := ih (run := 0) (by simp) stay (by omega) (by omega)
      rw [size] at later
      intro v
      rw [List.mem_append,List.mem_cons]
      rintro (a | rfl | a)
      · have := runDigits_small run v a
        omega
      · omega
      · exact later v a

/-- The last column has bytes of the text only. -/
theorem lastColumn_mem (rows : List Nat) (some_ : x ≠ []) :
    ∀ b ∈ lastColumn x rows, b ∈ usedList (uses x) := by
  intro b mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  refine usedList_mem ?_
  rw [uses,UInt8.ofNat_toNat]
  have ne : rotation x i ≠ [] := by
    intro nil
    have := congrArg List.length nil
    rw [rotation_length,List.length_nil] at this
    exact some_ (List.length_eq_zero_iff.mp this)
  have last : (rotation x i).getLastD 0 ∈ rotation x i := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast ne,Option.getD_some]
    exact List.getLast_mem ne
  rw [rotation,List.mem_append] at last
  refine decide_eq_true ?_
  rcases last with a | a
  · exact List.mem_of_mem_drop a
  · exact List.mem_of_mem_take a

theorem uses_some (some_ : x ≠ []) : usedList (uses x) ≠ [] := by
  obtain ⟨b,more,rfl⟩ := List.exists_cons_of_ne_nil some_
  refine List.ne_nil_of_mem (usedList_mem (b := b) ?_)
  rw [uses,UInt8.ofNat_toNat]
  exact decide_eq_true List.mem_cons_self

/-- **The reader gets every block back.** -/
theorem block_read (gaps : List Nat) (ok : c.Valid x) (word : stored < 2^32)
    (small : x.length ≤ limit) (cap : x.length ≤ largest)
    (all : At input pos (blockBits x stored c)) :
    readBlock gaps input limit pos = .ok ⟨(expandAll x).1,x.length,(expandAll x).1.length,
      (expandAll x).2,stored,checksum (expandAll x).1,pos+(blockBits x stored c).length⟩ := by
  obtain ⟨head,body⟩ := at_append.mp all
  have size : c.rows.length = x.length := by simpa using ok.sorted.all.length_eq
  have wide : (lastColumn x c.rows).length = x.length := by
    rw [lastColumn,List.length_map,size]
  have inside := ok.inside
  have some_ : x ≠ [] := by
    intro nil
    rw [nil,List.length_nil] at size
    omega
  have found := uses_some some_
  have row : c.origin < 2^24 := by
    have : largest < 2^24 := by decide
    omega
  have many : 1 ≤ (symbolsOf x c.rows).length := by
    refine List.length_pos_iff.mpr fun nil => ?_
    have stop (last : Nat) (order xs : List UInt8) (run : Nat) :
        columnSymbols last order run xs ≠ [] := by
      induction xs generalizing order run with
      | nil => simp [columnSymbols]
      | cons y ys ih =>
        rw [columnSymbols]
        split
        · exact ih _ _
        · simp
    exact stop _ _ _ _ nil
  have one : 1 ≤ c.selectors.length := by
    have := ok.enough
    refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun zero => ?_)
    rw [zero] at this
    omega
  have front := head_read word row found ok.few ok.most
    (fun t mem => ⟨ok.wide t mem,(ok.good t mem).size⟩) one ok.cap ok.known head
  have bytes := lastColumn_mem c.rows some_
  have spelled : Spelled (c.selectors.map fun i => c.tables[i]?.getD []) [] 0
      (symbolsOf x c.rows) := by
    refine spelled_enough (fun v mv t mt => ?_) (fun v _ no => absurd rfl no)
      (by rw [List.length_map,Nat.zero_add];exact ok.enough)
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mt
    have there := ok.known i mi
    rw [List.getElem?_eq_getElem there,Option.getD_some,ok.wide _ (List.getElem_mem there)]
    exact columnSymbols_small found bytes rfl v mv
  obtain ⟨long,last,at_,yields⟩ :=
    groups_read (code := ⟨[],[]⟩) ok.good ok.known (.inl rfl) spelled body
  have room := at_end body (by
    intro nil
    rw [nil,List.length_nil] at long
    omega)
  have back := column_back (limit := limit) (out := []) (fuel := 8*input.size+1) found bytes rfl
    yields (show (symbolsOf x c.rows).length ≤ 8*input.size+1 by omega)
    (by rw [wide];simpa using small)
  have text := unsort_sorted ok.sorted ok.inside ok.own
  unfold readBlock
  rw [front]
  simp only
  rw [back]
  simp only [List.reverse_nil,List.replicate_zero,List.nil_append]
  rw [finish,ite_eq_right (by rw [wide];simp only;omega)]
  simp only [↓reduceIte,text,wide,at_,blockBits,List.length_append,Nat.add_assoc]

end RCompress.Bzip2
