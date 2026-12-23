import Init

/-!
The first step of bzip2: runs of equal bytes.

One to three equal bytes stay as they are. Four to 255 equal bytes become four of
them and a byte that counts the others. A run of more than 255 bytes gives several
tokens. The encoder is one scan with a token in progress, and every token knows
where its text starts in the encoded data.

A block takes the tokens whose text starts in its part of the encoded data. Every
block decodes on its own, whatever the size of the parts is.
-/
namespace RCompress.Bzip2

/-- Equal bytes and the place of their text in the encoded data. -/
structure Token where
  offset : Nat
  byte : UInt8
  count : Nat
  deriving Repr, DecidableEq

/-- Bytes that a run of at most 255 bytes takes. -/
def width (count : Nat) : Nat := if count < 4 then count else 5

namespace Token

/-- The position behind the text of a token. -/
def stop (t : Token) : Nat := t.offset+width t.count

/-- The bytes that a token stands for. -/
def data (t : Token) : List UInt8 := List.replicate t.count t.byte

/-- The text of a token. -/
def spell (t : Token) : List UInt8 :=
  if t.count < 4 then List.replicate t.count t.byte
  else List.replicate 4 t.byte ++ [UInt8.ofNat (t.count-4)]

end Token

/-- Encode the rest of the input behind a token in progress. -/
def scan (s : Token) : List UInt8 → List Token
  | [] => [s]
  | b::rest =>
    if b = s.byte ∧ s.count < 255 then scan {s with count := s.count+1} rest
    else s::scan ⟨s.stop,b,1⟩ rest

/-- The serial encoder. -/
def tokens : List UInt8 → List Token
  | [] => []
  | b::rest => scan ⟨0,b,1⟩ rest

/-- The text of some tokens. -/
def text (ts : List Token) : List UInt8 := ts.flatMap Token.spell

/-- The bytes that some tokens stand for. -/
def bytes (ts : List Token) : List UInt8 := ts.flatMap Token.data

/-- Undo the step. A count that is missing at the end is an error. -/
def expand : List UInt8 → Option (List UInt8)
  | a::b::c::d::rest =>
    if b = a ∧ c = a ∧ d = a then
      match rest with
      | [] => none
      | n::more => (expand more).map (List.replicate (n.toNat+4) a ++ ·)
    else (expand (b::c::d::rest)).map (a::·)
  | xs => some xs
termination_by xs => xs.length

variable {s t : Token} {ts us : List Token} {xs ys zs : List UInt8} {o lo hi : Nat}

/-! ## The tokens stand for the input -/

theorem scan_bytes (s : Token) (xs : List UInt8) : bytes (scan s xs) = s.data++xs := by
  induction xs generalizing s with
  | nil => simp [scan,bytes]
  | cons b rest ih =>
    rw [scan]
    split
    next same =>
      rw [ih,Token.data,Token.data,same.1,List.replicate_succ',List.append_assoc]
      rfl
    next =>
      rw [bytes,List.flatMap_cons,← bytes,ih]
      rfl

theorem tokens_bytes (xs : List UInt8) : bytes (tokens xs) = xs := by
  cases xs with
  | nil => rfl
  | cons b rest => exact scan_bytes ..

/-- Every token has 1 to 255 bytes. -/
def Counted (ts : List Token) : Prop := ∀ t ∈ ts, 1 ≤ t.count ∧ t.count ≤ 255

theorem scan_counted (low : 1 ≤ s.count) (high : s.count ≤ 255) (xs : List UInt8) :
    Counted (scan s xs) := by
  induction xs generalizing s with
  | nil => simp [scan,Counted,low,high]
  | cons b rest ih =>
    rw [scan]
    split
    next same => exact ih (Nat.le_add_left ..) same.2
    next =>
      exact List.forall_mem_cons.mpr ⟨⟨low,high⟩,ih (Nat.le_refl 1) (show 1 ≤ 255 by omega)⟩

theorem tokens_counted (xs : List UInt8) : Counted (tokens xs) := by
  cases xs with
  | nil => simp [tokens,Counted]
  | cons b rest => exact scan_counted (Nat.le_refl 1) (show 1 ≤ 255 by omega) rest

/-! ## Decoding -/

/-- A token without a count is followed by another byte value. -/
def Proper : List Token → Prop
  | s::t::rest => (s.count < 4 → s.byte ≠ t.byte) ∧ Proper (t::rest)
  | _ => True

theorem scan_head (s : Token) (xs : List UInt8) :
    ∃ t rest, scan s xs = t::rest ∧ t.byte = s.byte := by
  induction xs generalizing s with
  | nil => exact ⟨s,[],rfl,rfl⟩
  | cons b rest ih =>
    rw [scan]
    split
    · exact ih _
    · exact ⟨s,_,rfl,rfl⟩

theorem scan_proper (s : Token) (xs : List UInt8) : Proper (scan s xs) := by
  induction xs generalizing s with
  | nil => trivial
  | cons b rest ih =>
    rw [scan]
    split
    · exact ih _
    next other =>
      have later := ih ⟨s.stop,b,1⟩
      obtain ⟨t,more,eq,byte⟩ := scan_head ⟨s.stop,b,1⟩ rest
      rw [eq] at later ⊢
      refine ⟨fun few same => other ⟨?_,by omega⟩,later⟩
      rw [same,byte]

theorem tokens_proper (xs : List UInt8) : Proper (tokens xs) := by
  cases xs with
  | nil => trivial
  | cons b rest => exact scan_proper ..

theorem proper_tail (ok : Proper (t::ts)) : Proper ts := by
  cases ts with
  | nil => trivial
  | cons => exact ok.2

theorem proper_suffix (ok : Proper (ts++us)) : Proper us := by
  induction ts with
  | nil => exact ok
  | cons t ts ih => exact ih (proper_tail ok)

theorem proper_prefix (ok : Proper (ts++us)) : Proper ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    cases ts with
    | nil => trivial
    | cons => exact ⟨ok.1,ih ok.2⟩

/-- A byte that does not start four equal ones is copied. -/
theorem expand_cons {a : UInt8} (short : ∀ rest, xs ≠ a::a::a::rest) :
    expand (a::xs) = (expand xs).map (a::·) := by
  match xs with
  | [] | [_] | [_,_] => simp [expand]
  | b::c::d::rest =>
    have other : ¬(b = a ∧ c = a ∧ d = a) := by
      rintro ⟨rfl,rfl,rfl⟩
      exact short rest rfl
    cases rest with
    | nil => rw [expand.eq_1,ite_eq_right other]
    | cons n more => rw [expand.eq_2,ite_eq_right other]

theorem expand_short {a : UInt8} {k : Nat} (few : k < 4) (other : xs.head? ≠ some a) :
    expand (List.replicate k a++xs) = (expand xs).map (List.replicate k a++·) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,expand_cons,ih (by omega),Option.map_map]
    · rfl
    · intro rest eq
      have at_ := congrArg (·[k]?) eq
      rw [List.getElem?_append_right (by simp)] at at_
      simp only [List.length_replicate,Nat.sub_self] at at_
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [List.head?_eq_getElem?,at_] at other

theorem spell_head (low : 1 ≤ t.count) (rest : List UInt8) :
    (t.spell++rest).head? = some t.byte := by
  obtain ⟨n,eq⟩ : ∃ n, t.count = n+1 := ⟨t.count-1,by omega⟩
  rw [Token.spell]
  split
  · simp [eq,List.replicate_succ]
  · simp [List.replicate_succ]

/-- **Tokens decode on their own.** -/
theorem expand_text (ok : Proper ts) (counted : Counted ts) :
    expand (text ts) = some (bytes ts) := by
  induction ts with
  | nil => simp [text,bytes,expand]
  | cons t ts ih =>
    have own := counted t List.mem_cons_self
    have later := ih (proper_tail ok) fun u mem => counted u (List.mem_cons_of_mem _ mem)
    have cut : text (t::ts) = t.spell++text ts := rfl
    have put : bytes (t::ts) = t.data++bytes ts := rfl
    rw [cut,put]
    by_cases few : t.count < 4
    · have spelled : t.spell = List.replicate t.count t.byte := ite_eq_left few
      rw [spelled,expand_short few,later]
      · rfl
      · cases ts with
        | nil => simp [text]
        | cons u us =>
          have next := counted u (by simp)
          rw [show text (u::us) = u.spell++text us from rfl,spell_head next.1]
          simpa [eq_comm] using ok.1 few
    · have spelled : t.spell = List.replicate 4 t.byte++[UInt8.ofNat (t.count-4)] :=
        ite_eq_right few
      have back : (UInt8.ofNat (t.count-4)).toNat+4 = t.count := by
        rw [UInt8.toNat_ofNat']
        omega
      rw [spelled]
      simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append]
      rw [expand]
      simp only [and_self,↓reduceIte,later,back,Option.map_some]
      rfl

/-- **Decoding undoes encoding.** -/
theorem expand_tokens (xs : List UInt8) : expand (text (tokens xs)) = some xs := by
  rw [expand_text (tokens_proper xs) (tokens_counted xs),tokens_bytes]

/-! ## Places -/

/-- Every token starts behind the one in front of it. -/
def Chained : Nat → List Token → Prop
  | _, [] => True
  | o, t::ts => t.offset = o ∧ Chained t.stop ts

theorem scan_chained (s : Token) (xs : List UInt8) : Chained s.offset (scan s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,trivial⟩
  | cons b rest ih =>
    rw [scan]
    split
    · exact ih {s with count := s.count+1}
    · exact ⟨rfl,ih ⟨s.stop,b,1⟩⟩

theorem tokens_chained (xs : List UInt8) : Chained 0 (tokens xs) := by
  cases xs with
  | nil => trivial
  | cons b rest => exact scan_chained ⟨0,b,1⟩ rest

theorem spell_length (t : Token) : t.spell.length = width t.count := by
  rw [Token.spell,width]
  split <;> simp

theorem text_cons (t : Token) (ts : List Token) :
    (text (t::ts)).length = width t.count+(text ts).length := by
  rw [show text (t::ts) = t.spell++text ts from rfl,List.length_append,spell_length]

/-- The offset of a token is the length of the text in front of it. -/
theorem chained_offset (chain : Chained o (ts++t::us)) : t.offset = o+(text ts).length := by
  induction ts generalizing o with
  | nil => simpa [text] using chain.1
  | cons u ts ih =>
    rw [ih chain.2,text_cons,Token.stop,chain.1]
    omega

/-! ## Blocks -/

/-- The tokens whose text starts at `lo` or behind it, but in front of `hi`. -/
def block (lo hi : Nat) (ts : List Token) : List Token :=
  (ts.dropWhile fun t => decide (t.offset < lo)).takeWhile fun t => decide (t.offset < hi)

theorem drop_twice (le : lo ≤ hi) (ts : List Token) :
    (ts.dropWhile fun t => decide (t.offset < lo)).dropWhile (fun t => decide (t.offset < hi)) =
      ts.dropWhile fun t => decide (t.offset < hi) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases front : t.offset < lo
    · rw [List.dropWhile_cons_of_pos (by simpa using front),ih,
        List.dropWhile_cons_of_pos (by simp;omega)]
    · rw [List.dropWhile_cons_of_neg (by simpa using front)]

theorem block_rest (le : lo ≤ hi) (ts : List Token) :
    block lo hi ts++ts.dropWhile (fun t => decide (t.offset < hi)) =
      ts.dropWhile fun t => decide (t.offset < lo) := by
  rw [← drop_twice le,block,List.takeWhile_append_dropWhile]

theorem drop_all (all : ∀ t ∈ ts, t.offset < hi) :
    ts.dropWhile (fun t => decide (t.offset < hi)) = [] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.dropWhile_cons_of_pos (by simpa using all t List.mem_cons_self)]
    exact ih fun u mem => all u (List.mem_cons_of_mem _ mem)

/-- **Every token is in one block, and the order stays.** -/
theorem blocks_join (M K : Nat) (ts : List Token) (all : ∀ t ∈ ts, t.offset < K*M) :
    ((List.range K).map fun k => block (k*M) ((k+1)*M) ts).flatten = ts := by
  have some (K : Nat) : ((List.range K).map fun k => block (k*M) ((k+1)*M) ts).flatten++
      ts.dropWhile (fun t => decide (t.offset < K*M)) = ts := by
    induction K with
    | zero =>
      cases ts with
      | nil => rfl
      | cons t ts => simp
    | succ K ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,List.append_assoc]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      rw [block_rest (Nat.mul_le_mul_right M (Nat.le_succ K)),ih]
  have := some K
  rwa [drop_all all,List.append_nil] at this

/-- **A block of M bytes holds at most M + 4**, because its last token starts inside. -/
theorem block_length (chain : Chained o ts) (lo hi : Nat) :
    (text (block lo hi ts)).length ≤ hi+4-lo := by
  have within (ts : List Token) (o : Nat) (chain : Chained o ts) :
      (text (ts.takeWhile fun t => decide (t.offset < hi))).length ≤ hi+4-o := by
    induction ts generalizing o with
    | nil => simp [text]
    | cons t ts ih =>
      by_cases inside : t.offset < hi
      · rw [List.takeWhile_cons_of_pos (by simpa using inside),text_cons]
        have := ih t.stop chain.2
        have at_ := chain.1
        have most : width t.count ≤ 5 := by unfold width;split <;> omega
        unfold Token.stop at this
        omega
      · rw [List.takeWhile_cons_of_neg (by simpa using inside)]
        simp [text]
  induction ts generalizing o with
  | nil => simp [block,text]
  | cons t ts ih =>
    by_cases front : t.offset < lo
    · rw [block,List.dropWhile_cons_of_pos (by simpa using front)]
      exact ih chain.2
    · rw [block,List.dropWhile_cons_of_neg (by simpa using front)]
      have := within (t::ts) o chain
      have at_ := chain.1
      omega

theorem block_infix (lo hi : Nat) (ts : List Token) :
    ∃ front back, ts = front++(block lo hi ts++back) := by
  refine ⟨ts.takeWhile fun t => decide (t.offset < lo),
    (ts.dropWhile fun t => decide (t.offset < lo)).dropWhile fun t => decide (t.offset < hi),?_⟩
  rw [block,List.takeWhile_append_dropWhile,List.takeWhile_append_dropWhile]

/-- **Every block decodes without the others.** -/
theorem expand_block (lo hi : Nat) (xs : List UInt8) :
    expand (text (block lo hi (tokens xs))) = some (bytes (block lo hi (tokens xs))) := by
  obtain ⟨front,back,eq⟩ := block_infix lo hi (tokens xs)
  have ok := tokens_proper xs
  have counted := tokens_counted xs
  refine expand_text ?_ fun t mem => counted t ?_
  · rw [eq] at ok
    exact proper_prefix (proper_suffix ok)
  · rw [eq]
    simp [mem]

theorem bytes_join (tss : List (List Token)) : bytes tss.flatten = (tss.map bytes).flatten := by
  induction tss with
  | nil => rfl
  | cons ts tss ih =>
    rw [List.flatten_cons,List.map_cons,List.flatten_cons,← ih]
    exact List.flatMap_append

/-- The blocks together stand for the input. -/
theorem blocks_bytes (M K : Nat) (xs : List UInt8) (all : ∀ t ∈ tokens xs, t.offset < K*M) :
    ((List.range K).map fun k => bytes (block (k*M) ((k+1)*M) (tokens xs))).flatten = xs := by
  have join := congrArg bytes (blocks_join M K (tokens xs) all)
  rwa [tokens_bytes,bytes_join,List.map_map] at join

end RCompress.Bzip2
