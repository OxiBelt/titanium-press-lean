import RCompress.Formats.Bzip2.Groups

/-!
What stands in front of the symbols of a block.

The writer spells the bytes in use, the tables that the groups name and the code
lengths of every table. The module proves that the reader gets all of them back.
-/
namespace RCompress.Bzip2
open Wire

variable {input : ByteArray} {pos : Nat}

/-! ## The bytes in use -/

/-- Some byte of a range of sixteen is in use. -/
def inRange (used : Nat → Bool) (high : Nat) : Bool :=
  (List.range 16).any fun low => used (16*high+low)

def rowBits (used : Nat → Bool) (high : Nat) : Bits :=
  if inRange used high then (List.range 16).map fun low => used (16*high+low) else []

/-- One bit for every range, and one for every byte of the ranges in use. -/
def usedBits (used : Nat → Bool) : Bits :=
  (List.range 16).map (inRange used)++(List.range 16).flatMap (rowBits used)

def usedRow (used : Nat → Bool) (high : Nat) : List UInt8 :=
  ((List.range 16).filter fun low => used (16*high+low)).map fun low => UInt8.ofNat (16*high+low)

/-- The bytes in use in ascending order. -/
def usedList (used : Nat → Bool) : List UInt8 := (List.range 16).flatMap (usedRow used)

theorem usedList_mem {used : Nat → Bool} {b : UInt8} (on : used b.toNat = true) :
    b ∈ usedList used := by
  have small := b.toNat_lt
  refine List.mem_flatMap.mpr ⟨b.toNat/16,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨b.toNat%16,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩⟩
  · rw [Nat.div_add_mod]
    exact on
  · rw [Nat.div_add_mod,UInt8.ofNat_toNat]

/-- One range of the reader, with the bits of all ranges in hand. -/
def rowStep (input : ByteArray) (ranges : Nat) (s : List UInt8 × Nat) (high : Nat) :
    Except Fault (List UInt8 × Nat) := do
  if ranges.testBit (15-high) then
    let present ← need input s.2 16
    let more := (List.range 16).filter fun low => present.testBit (15-low)
    return (s.1++more.map fun low => UInt8.ofNat (16*high+low),s.2+16)
  else return s

theorem row_step {used : Nat → Bool} {ranges high : Nat} {found : List UInt8}
    (on : ranges.testBit (15-high) = inRange used high) (all : At input pos (rowBits used high)) :
    rowStep input ranges (found,pos) high =
      .ok (found++usedRow used high,pos+(rowBits used high).length) := by
  rw [rowStep,on]
  by_cases some_ : inRange used high = true
  · have row : rowBits used high = (List.range 16).map fun low => used (16*high+low) :=
      ite_eq_left some_
    rw [row] at all ⊢
    have present := need_at all (by simp)
    simp only [List.length_map,List.length_range] at present ⊢
    have same : (List.range 16).filter (fun low =>
        (number ((List.range 16).map fun low => used (16*high+low))).testBit (15-low)) =
          (List.range 16).filter fun low => used (16*high+low) := by
      refine List.filter_congr fun low mem => ?_
      have := number_bit ((List.range 16).map fun low => used (16*high+low)) (i := low)
        (by simpa using mem)
      simpa using this
    simp only [some_,↓reduceIte,present]
    rw [usedRow,← same]
    rfl
  · have none_ : usedRow used high = [] := by
      rw [usedRow,List.filter_eq_nil_iff.mpr,List.map_nil]
      intro low mem hit
      exact some_ (List.any_eq_true.mpr ⟨low,mem,hit⟩)
    rw [none_,rowBits,ite_eq_right some_,ite_eq_right some_]
    simp
    rfl

theorem used_read (used : Nat → Bool) (all : At input pos (usedBits used)) :
    bytesUsed input pos = .ok (usedList used,pos+(usedBits used).length) := by
  obtain ⟨front,rows⟩ := at_append.mp all
  have ranges := need_at front (by simp)
  have on (h : Nat) (lt : h < 16) :
      (number ((List.range 16).map (inRange used))).testBit (15-h) = inRange used h := by
    have := number_bit ((List.range 16).map (inRange used)) (i := h) (by simpa using lt)
    simpa using this
  simp only [List.length_map,List.length_range] at ranges rows
  generalize number ((List.range 16).map (inRange used)) = r at ranges on
  have go (hs : List Nat) (small : ∀ h ∈ hs, h < 16) (found : List UInt8) (pos : Nat)
      (all : At input pos (hs.flatMap (rowBits used))) :
      hs.foldlM (rowStep input r) (found,pos) =
        .ok (found++hs.flatMap (usedRow used),pos+(hs.flatMap (rowBits used)).length) := by
    induction hs generalizing found pos with
    | nil => simp;rfl
    | cons h hs ih =>
      rw [List.flatMap_cons] at all
      obtain ⟨now,later⟩ := at_append.mp all
      have rest := fun k mem => small k (List.mem_cons_of_mem h mem)
      rw [List.foldlM_cons,row_step (on h (small h List.mem_cons_self)) now]
      change hs.foldlM (rowStep input r) _ = _
      rw [ih rest _ _ later]
      simp [Nat.add_assoc]
  have whole := go (List.range 16) (fun h => List.mem_range.mp) [] (pos+16) rows
  unfold bytesUsed
  rw [ranges]
  change (List.range 16).foldlM (rowStep input r) ([],pos+16) = _
  rw [whole]
  simp [usedList,usedBits,Nat.add_assoc]

/-! ## The tables that the groups name -/

/-- Every selector is its place in a list with the latest ones at the front, as so many
    ones in front of a zero. -/
def selectorBits : List Nat → List Nat → Bits
  | _, [] => []
  | order, t::ts =>
    let i := order.idxOf t
    (List.replicate i true++[false])++selectorBits (t::(order.take i++order.drop (i+1))) ts

theorem ones_read {i left bound : Nat} (lt : i < left) (le : left ≤ bound)
    (all : At input pos (List.replicate i true++[false])) :
    ones input bound pos left = .ok (bound-left+i,pos+i+1) := by
  induction i generalizing left pos with
  | zero =>
    obtain ⟨left,rfl⟩ : ∃ k, left = k+1 := ⟨left-1,by omega⟩
    rw [ones,need_bit all]
    rfl
  | succ i ih =>
    obtain ⟨left,rfl⟩ : ∃ k, left = k+1 := ⟨left-1,by omega⟩
    rw [List.replicate_succ,List.cons_append] at all
    obtain ⟨now,later⟩ := at_cons.mp all
    rw [ones,need_bit now]
    change ones input bound (pos+1) left = _
    rw [ih (by omega) (by omega) later]
    congr 2 <;> omega

/-- One selector of the reader. -/
def selectorStep (input : ByteArray) (tables : Nat) (s : List Nat × List Nat × Nat) (_ : Nat) :
    Except Fault (List Nat × List Nat × Nat) := do
  let (i,pos) ← ones input tables s.2.2 tables
  match pick i s.1 with
  | none => throw .selector
  | some (t,order) => return (order,t::s.2.1,pos)

theorem selectors_read {tables : Nat} {ts : List Nat} (known : ∀ t ∈ ts, t < tables)
    (all : At input pos (selectorBits (List.range tables) ts)) :
    selectorList input tables ts.length pos =
      .ok (ts,pos+(selectorBits (List.range tables) ts).length) := by
  have go (ts order chosen hs : List Nat) (pos : Nat) (size : order.length = tables)
      (count : hs.length = ts.length) (known : ∀ t ∈ ts, t ∈ order)
      (all : At input pos (selectorBits order ts)) :
      ∃ last, hs.foldlM (selectorStep input tables) (order,chosen,pos) =
        .ok (last,ts.reverse++chosen,pos+(selectorBits order ts).length) := by
    induction ts generalizing order chosen hs pos with
    | nil =>
      rw [List.length_eq_zero_iff.mp count]
      exact ⟨order,rfl⟩
    | cons t ts ih =>
      obtain ⟨h,hs,rfl⟩ : ∃ h more, hs = h::more := by
        cases hs with
        | nil => contradiction
        | cons h more => exact ⟨h,more,rfl⟩
      have mem := known t List.mem_cons_self
      have lt : order.idxOf t < order.length := List.idxOf_lt_length_of_mem mem
      rw [selectorBits] at all ⊢
      obtain ⟨now,later⟩ := at_append.mp all
      have hit : pick (order.idxOf t) order =
          some (t,t::(order.take (order.idxOf t)++order.drop (order.idxOf t+1))) := by
        rw [pick,List.getElem?_eq_getElem lt,List.getElem_idxOf]
        rfl
      have same : (t::(order.take (order.idxOf t)++order.drop (order.idxOf t+1))).length =
          tables := by
        rw [List.length_cons,List.length_append,List.length_take,List.length_drop]
        omega
      have stay : ∀ y ∈ ts, y ∈ t::(order.take (order.idxOf t)++
          order.drop (order.idxOf t+1)) := by
        intro y my
        have old := known y (List.mem_cons_of_mem t my)
        rw [← List.take_append_drop (order.idxOf t) order,List.drop_eq_getElem_cons lt,
          List.getElem_idxOf] at old
        simp only [List.mem_append,List.mem_cons] at old ⊢
        rcases old with a | a | a
        · exact .inr (.inl a)
        · exact .inl a
        · exact .inr (.inr a)
      rw [List.length_append,List.length_replicate,List.length_singleton,← Nat.add_assoc] at later
      obtain ⟨last,rest⟩ := ih _ (t::chosen) hs _ same (Nat.succ.inj count) stay later
      refine ⟨last,?_⟩
      have step : selectorStep input tables (order,chosen,pos) h =
          .ok (t::(order.take (order.idxOf t)++order.drop (order.idxOf t+1)),t::chosen,
            pos+order.idxOf t+1) := by
        rw [selectorStep]
        simp only
        rw [ones_read (by omega) (Nat.le_refl _) now,Nat.sub_self,Nat.zero_add]
        change (match pick (order.idxOf t) order with
          | none => _
          | some (t,order) => _) = _
        rw [hit]
        rfl
      rw [List.foldlM_cons,step]
      change hs.foldlM (selectorStep input tables) _ = _
      rw [rest]
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
        List.length_append,List.length_replicate,List.length_cons,Except.ok.injEq,
        Prod.mk.injEq,true_and]
      omega
  obtain ⟨last,whole⟩ := go ts (List.range tables) [] (List.range ts.length) pos (by simp)
    (by simp) (fun t mem => List.mem_range.mpr (known t mem)) all
  unfold selectorList
  change ((List.range ts.length).foldlM (selectorStep input tables) (List.range tables,[],pos) >>=
    fun s => pure (s.2.1.reverse,s.2.2)) = _
  rw [whole]
  change Except.ok ((ts.reverse++[]).reverse,_) = _
  rw [List.append_nil,List.reverse_reverse]

/-! ## Code lengths -/

/-- From one length to the next: two bits for every step of one, and a zero. -/
def stepBits (now l : Nat) : Bits :=
  if now ≤ l then (List.replicate (l-now) [true,false]).flatten++[false]
  else (List.replicate (now-l) [true,true]).flatten++[false]

def lengthBits : Nat → List Nat → Bits
  | _, [] => []
  | now, l::ls => stepBits now l++lengthBits l ls

/-- The code lengths of one table. The first one is written twice. -/
def tableBits (lengths : List Nat) : Bits :=
  digits 5 (lengths.headD 0)++lengthBits (lengths.headD 0) lengths

variable {fuel now l : Nat}

theorem up_read (k : Nat) (enough : k < fuel) (low : 1 ≤ now) (high : now+k ≤ longest)
    (all : At input pos ((List.replicate k [true,false]).flatten++[false])) :
    codeLength input fuel now pos = .ok (now+k,pos+(2*k+1)) := by
  induction k generalizing fuel now pos with
  | zero =>
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    have fine : (decide (now < 1) || decide (longest < now)) = false := by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
      omega
    rw [codeLength]
    simp only [fine,Bool.false_eq_true,↓reduceIte,need_bit (show At input pos [false] from all)]
    rfl
  | succ k ih =>
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    have fine : (decide (now < 1) || decide (longest < now)) = false := by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
      omega
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc,List.cons_append,
      List.cons_append,List.nil_append] at all
    obtain ⟨one,more⟩ := at_cons.mp all
    obtain ⟨two,later⟩ := at_cons.mp more
    rw [codeLength]
    simp only [fine,Bool.false_eq_true,↓reduceIte,need_bit one,need_bit two]
    change codeLength input fuel (now+1) (pos+2) = _
    rw [ih (by omega) (by omega) (by omega) later]
    congr 2 <;> omega

theorem down_read (k : Nat) (enough : k < fuel) (low : k+1 ≤ now) (high : now ≤ longest)
    (all : At input pos ((List.replicate k [true,true]).flatten++[false])) :
    codeLength input fuel now pos = .ok (now-k,pos+(2*k+1)) := by
  induction k generalizing fuel now pos with
  | zero =>
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    have fine : (decide (now < 1) || decide (longest < now)) = false := by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
      omega
    rw [codeLength]
    simp only [fine,Bool.false_eq_true,↓reduceIte,need_bit (show At input pos [false] from all)]
    rfl
  | succ k ih =>
    obtain ⟨fuel,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
    have fine : (decide (now < 1) || decide (longest < now)) = false := by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
      omega
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc,List.cons_append,
      List.cons_append,List.nil_append] at all
    obtain ⟨one,more⟩ := at_cons.mp all
    obtain ⟨two,later⟩ := at_cons.mp more
    rw [codeLength]
    simp only [fine,Bool.false_eq_true,↓reduceIte,need_bit one,need_bit two]
    change codeLength input fuel (now-1) (pos+2) = _
    rw [ih (by omega) (by omega) (by omega) later]
    congr 2 <;> omega

theorem pairs_length (k : Nat) (a b : Bool) :
    ((List.replicate k [a,b]).flatten++[false]).length = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc,List.length_append,ih]
    simp only [List.length_cons,List.length_nil]
    omega

theorem step_read (from_ : 1 ≤ now ∧ now ≤ longest) (to : 1 ≤ l ∧ l ≤ longest)
    (all : At input pos (stepBits now l)) :
    codeLength input (8*input.size) now pos = .ok (l,pos+(stepBits now l).length) := by
  have room := at_end all (by unfold stepBits;split <;> simp)
  unfold stepBits at all room ⊢
  split at all
  next up =>
    rw [ite_eq_left up,pairs_length] at room ⊢
    rw [up_read (l-now) (by omega) from_.1 (by omega) all]
    congr 2
    omega
  next down =>
    rw [ite_eq_right down,pairs_length] at room ⊢
    rw [down_read (now-l) (by omega) (by omega) from_.2 all]
    congr 2
    omega

/-- One code length of the reader. -/
def lengthStep (input : ByteArray) (s : List Nat × Nat × Nat) (_ : Nat) :
    Except Fault (List Nat × Nat × Nat) := do
  let (now,pos) ← codeLength input (8*input.size) s.2.1 s.2.2
  return (now::s.1,now,pos)

theorem lengths_read {lengths : List Nat} (some_ : lengths ≠ [])
    (size : ∀ l ∈ lengths, 1 ≤ l ∧ l ≤ longest) (all : At input pos (tableBits lengths)) :
    codeLengths input lengths.length pos = .ok (lengths,pos+(tableBits lengths).length) := by
  obtain ⟨first,rest⟩ := at_append.mp all
  have head : 1 ≤ lengths.headD 0 ∧ lengths.headD 0 ≤ longest := by
    cases lengths with
    | nil => contradiction
    | cons l ls => exact size l List.mem_cons_self
  have number_ := need_digits first (by omega) (by
    have : longest < 2^5 := by decide
    omega)
  rw [digits_length] at rest
  have go (ls found hs : List Nat) (now pos : Nat) (count : hs.length = ls.length)
      (from_ : 1 ≤ now ∧ now ≤ longest) (size : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ longest)
      (all : At input pos (lengthBits now ls)) :
      ∃ last, hs.foldlM (lengthStep input) (found,now,pos) =
        .ok (ls.reverse++found,last,pos+(lengthBits now ls).length) := by
    induction ls generalizing found hs now pos with
    | nil =>
      rw [List.length_eq_zero_iff.mp count]
      exact ⟨now,rfl⟩
    | cons l ls ih =>
      obtain ⟨h,hs,rfl⟩ : ∃ h more, hs = h::more := by
        cases hs with
        | nil => contradiction
        | cons h more => exact ⟨h,more,rfl⟩
      rw [lengthBits] at all ⊢
      obtain ⟨now_,later⟩ := at_append.mp all
      have own := size l List.mem_cons_self
      obtain ⟨last,rest⟩ := ih (l::found) hs l _ (Nat.succ.inj count) own
        (fun k mem => size k (List.mem_cons_of_mem l mem)) later
      refine ⟨last,?_⟩
      have step : lengthStep input (found,now,pos) h =
          .ok (l::found,l,pos+(stepBits now l).length) := by
        rw [lengthStep]
        simp only
        rw [step_read from_ own now_]
        rfl
      rw [List.foldlM_cons,step]
      change hs.foldlM (lengthStep input) _ = _
      rw [rest]
      simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
        List.length_append,Nat.add_assoc]
  obtain ⟨last,whole⟩ := go lengths [] (List.range lengths.length) (lengths.headD 0) (pos+5)
    (by simp) head size rest
  unfold codeLengths
  rw [number_]
  change ((List.range lengths.length).foldlM (lengthStep input) ([],lengths.headD 0,pos+5) >>=
    fun s => pure (s.1.reverse,s.2.2)) = _
  rw [whole]
  change Except.ok ((lengths.reverse++[]).reverse,_) = _
  rw [List.append_nil,List.reverse_reverse,tableBits,List.length_append,digits_length,
    Nat.add_assoc]

/-! ## All of it -/

/-- Everything between the mark and the first symbol. The bit behind the checksum says
    that the block is not marked as random. -/
def headBits (stored origin : Nat) (used : Nat → Bool) (tables : List (List Nat))
    (selectors : List Nat) : Bits :=
  digits 32 stored++([false]++(digits 24 origin++(usedBits used++(digits 3 tables.length++
    (digits 15 selectors.length++(selectorBits (List.range tables.length) selectors++
      tables.flatMap tableBits))))))

/-- One table of the reader. -/
def tableStep (input : ByteArray) (count : Nat) (s : List Code × Nat) (_ : Nat) :
    Except Fault (List Code × Nat) := do
  let (lengths,pos) ← codeLengths input count s.2
  return (s.1++[Code.make lengths],pos)

theorem tables_read {tables : List (List Nat)} {count : Nat} (some_ : 1 ≤ count)
    (size : ∀ t ∈ tables, t.length = count ∧ ∀ l ∈ t, 1 ≤ l ∧ l ≤ longest)
    (hs : List Nat) (same : hs.length = tables.length) (found : List Code)
    (all : At input pos (tables.flatMap tableBits)) :
    hs.foldlM (tableStep input count) (found,pos) =
      .ok (found++tables.map Code.make,pos+(tables.flatMap tableBits).length) := by
  induction tables generalizing hs found pos with
  | nil =>
    rw [List.length_eq_zero_iff.mp same]
    simp
    rfl
  | cons t tables ih =>
    obtain ⟨h,hs,rfl⟩ : ∃ h more, hs = h::more := by
      cases hs with
      | nil => contradiction
      | cons h more => exact ⟨h,more,rfl⟩
    rw [List.flatMap_cons] at all
    obtain ⟨now,later⟩ := at_append.mp all
    obtain ⟨width,good⟩ := size t List.mem_cons_self
    have ne : t ≠ [] := by
      intro nil
      rw [nil,List.length_nil] at width
      omega
    have step : tableStep input count (found,pos) h =
        .ok (found++[Code.make t],pos+(tableBits t).length) := by
      rw [tableStep,← width]
      simp only
      rw [lengths_read ne good now]
      rfl
    rw [List.foldlM_cons,step]
    change hs.foldlM (tableStep input count) _ = _
    rw [ih (fun u mem => size u (List.mem_cons_of_mem t mem)) hs (Nat.succ.inj same) _ later]
    simp [Nat.add_assoc]

theorem ok_bind {A B : Type} (a : A) (f : A → Except Fault B) : (Except.ok a >>= f) = f a := rfl

/-- **The reader gets the front of a block back.** -/
theorem head_read {stored origin : Nat} {used : Nat → Bool} {tables : List (List Nat)}
    {selectors : List Nat} (word : stored < 2^32) (row : origin < 2^24)
    (some_ : usedList used ≠ []) (few : 2 ≤ tables.length) (most : tables.length ≤ 6)
    (size : ∀ t ∈ tables, t.length = (usedList used).length+2 ∧ ∀ l ∈ t, 1 ≤ l ∧ l ≤ longest)
    (one : 1 ≤ selectors.length) (cap : selectors.length ≤ mostSelectors)
    (known : ∀ i ∈ selectors, i < tables.length)
    (all : At input pos (headBits stored origin used tables selectors)) :
    readFront input pos = .ok ⟨stored,0,origin,usedList used,tables.map Code.make,selectors,
      pos+(headBits stored origin used tables selectors).length⟩ := by
  unfold headBits at all
  obtain ⟨a,all⟩ := at_append.mp all
  obtain ⟨b,all⟩ := at_append.mp all
  obtain ⟨c,all⟩ := at_append.mp all
  obtain ⟨d,all⟩ := at_append.mp all
  obtain ⟨e,all⟩ := at_append.mp all
  obtain ⟨f,all⟩ := at_append.mp all
  obtain ⟨g,h⟩ := at_append.mp all
  simp only [digits_length,List.length_singleton] at b c d e f g h
  have a' := need_digits a (by omega) word
  have b' := need_bit b
  have c' := need_digits c (by omega) row
  have d' := used_read used d
  have e' := need_digits e (by omega) (by omega)
  have f' := need_digits f (by omega) (by
    have : mostSelectors < 2^15 := by decide
    omega)
  have g' := selectors_read known g
  have h' := tables_read (Nat.le_add_left 1 _) size (List.range tables.length) (by simp) [] h
  rw [show pos+32+1 = pos+33 from rfl] at c' d' e' f' g' h'
  rw [show pos+33+24 = pos+57 from rfl] at d' e' f' g' h'
  generalize start : pos+57+(usedBits used).length = q at d' e' f' g' h'
  rw [show q+3+15 = q+18 from rfl] at g' h'
  have empty : (usedList used).isEmpty = false := by simpa using some_
  have legal : (decide (tables.length < 2) || decide (6 < tables.length)) = false := by
    simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
    omega
  have many : selectors.length ≠ 0 := by omega
  unfold readFront
  simp only [a',b',c',d',e',f',g',ok_bind,empty,legal,many,Bool.false_eq_true,↓reduceIte]
  change ((List.range tables.length).foldlM (tableStep input ((usedList used).length+2))
    ([],_) >>= fun s => _) = _
  rw [h',ok_bind,List.take_of_length_le cap]
  have length : (headBits stored origin used tables selectors).length =
      32+(1+(24+((usedBits used).length+(3+(15+((selectorBits (List.range tables.length)
        selectors).length+(tables.flatMap tableBits).length)))))) := by
    simp only [headBits,List.length_append,digits_length,List.length_singleton]
  rw [length]
  have end_ : q+18+(selectorBits (List.range tables.length) selectors).length+
      (tables.flatMap tableBits).length = pos+(32+(1+(24+((usedBits used).length+(3+(15+
        ((selectorBits (List.range tables.length) selectors).length+
          (tables.flatMap tableBits).length))))))) := by omega
  rw [end_]
  rfl

end RCompress.Bzip2
