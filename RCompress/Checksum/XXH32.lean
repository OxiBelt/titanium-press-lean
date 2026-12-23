import RCompress.Core.Bytes

/-!
XXH32 with seed zero as a chain of bijections.

The hash reads 16 bytes at a time into four lanes. A lane adds a word times one
odd constant, rotates and multiplies by another one, all modulo 2^32. For every
word this step is a bijection of the lane states, and for every state a bijection
of the words. After any number of words two different states are still different.
A worker that starts in the middle with a guessed state has the right lanes at
its end only if the guess was right.

The step is not affine in the state. The rules that join two CRC-32 or two
Adler-32 values need such a map, so they do not carry over. This is no proof that
no other rule exists. Every map of the 2^32 states of a lane can be written down
as a table.
-/
namespace RCompress.XXH32

def p1 : UInt32 := 2654435761
def p2 : UInt32 := 2246822519
def p3 : UInt32 := 3266489917
def p4 : UInt32 := 668265263
def p5 : UInt32 := 374761393

def rot (x k : UInt32) : UInt32 := (x <<< k) ||| (x >>> (32-k))

/-- One word of the input in one lane. -/
def step (s w : UInt32) : UInt32 := rot (s+w*p2) 13*p1

/-- A lane after a list of words. -/
def run (s : UInt32) (ws : List UInt32) : UInt32 := ws.foldl step s

/-! ## The step can be undone -/

/-- The inverses of the two odd constants. -/
def q1 : UInt32 := 244002641
def q2 : UInt32 := 3066638151

theorem unit1 : p1*q1 = 1 := by decide

theorem unit2 : p2*q2 = 1 := by decide

theorem rot_back (x : UInt32) : rot (rot x 13) 19 = x ∧ rot (rot x 19) 13 = x := by
  have a : (13#32 % 32).toNat = 13 := by decide
  have b : (19#32 % 32).toNat = 19 := by decide
  constructor <;>
  · apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    simp only [rot,UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,UInt32.toBitVec_shiftRight,
      UInt32.toBitVec_sub,UInt32.toBitVec_ofNat,BitVec.reduceSub,BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq',BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight,a,b]
    grind

/-- The state in front of a word from the state behind it. -/
def before (t w : UInt32) : UInt32 := rot (t*q1) 19-w*p2

/-- The word that leads from one state to another. -/
def between (s t : UInt32) : UInt32 := (rot (t*q1) 19-s)*q2

theorem step_iff (s w t : UInt32) : step s w = t ↔ s+w*p2 = rot (t*q1) 19 := by
  constructor
  · rintro rfl
    rw [step,UInt32.mul_assoc,unit1,UInt32.mul_one,(rot_back _).1]
  · intro eq
    rw [step,eq,(rot_back _).2,UInt32.mul_assoc,UInt32.mul_comm q1,unit1,UInt32.mul_one]

/-- **A bijection of the states.** For every word each state has exactly one predecessor. -/
theorem step_state (s w t : UInt32) : step s w = t ↔ s = before t w := by
  rw [step_iff,before]
  constructor
  · intro eq
    rw [← eq,UInt32.add_sub_cancel]
  · rintro rfl
    rw [UInt32.sub_add_cancel]

/-- **A bijection of the words.** Exactly one word leads from one state to another. -/
theorem step_word (s w t : UInt32) : step s w = t ↔ w = between s t := by
  rw [step_iff,between]
  constructor
  · intro eq
    rw [← eq,UInt32.add_comm s,UInt32.add_sub_cancel,UInt32.mul_assoc,unit2,UInt32.mul_one]
  · rintro rfl
    rw [UInt32.mul_assoc,UInt32.mul_comm q2,unit2,UInt32.mul_one,UInt32.add_comm,
      UInt32.sub_add_cancel]

/-- The state in front of a list of words. -/
def undo (t : UInt32) (ws : List UInt32) : UInt32 := ws.foldr (fun w t => before t w) t

/-- **A whole list of words is a bijection of the states.** -/
theorem run_state (s : UInt32) (ws : List UInt32) (t : UInt32) :
    run s ws = t ↔ s = undo t ws := by
  induction ws generalizing s with
  | nil => exact Iff.rfl
  | cons w ws ih =>
    change run (step s w) ws = t ↔ s = before (undo t ws) w
    rw [ih,step_state]

/-- **A wrong guess never becomes right.** Two states agree behind a list of words only if
    they agree in front of it. -/
theorem run_guess (s t : UInt32) (ws : List UInt32) : run s ws = run t ws ↔ s = t := by
  constructor
  · intro eq
    rw [(run_state s ws _).mp eq,← (run_state t ws _).mp rfl]
  · rintro rfl
    rfl

/-- The lane is a chain: the state behind the first words is the start for the others. -/
theorem run_append (s : UInt32) (ws us : List UInt32) : run s (ws++us) = run (run s ws) us :=
  List.foldl_append

/-! ## The step is not affine -/

/-- **No affine map does the work of one word.** The states 0, 1 and 2^19 behind the addition
    already contradict each other. So a rule that takes every chunk as a map a s + b modulo
    2^32 fails for a chunk with one word for each lane. -/
theorem step_affine (w : UInt32) : ¬∃ a b, ∀ s, step s w = a*s+b := by
  rintro ⟨a,b,all⟩
  have move (x : UInt32) : rot x 13*p1 = a*x+(a*(0-w*p2)+b) := by
    have eq := all (x-w*p2)
    rw [step,UInt32.sub_add_cancel] at eq
    rw [eq,UInt32.sub_eq_add_neg,UInt32.sub_eq_add_neg,UInt32.zero_add,UInt32.mul_add,
      UInt32.add_assoc]
  have zero := move 0
  have one := move 1
  have high := move 524288
  rw [UInt32.mul_zero,UInt32.zero_add] at zero
  rw [← zero,show rot 0 13*p1 = 0 by decide,UInt32.add_zero] at one high
  rw [UInt32.mul_one] at one
  subst one
  exact absurd high (by decide)

/-- Exclusive or does not pass through a word of zeros either, as it would for CRC-32. -/
theorem step_linear : ¬∀ s t, step (s ^^^ t) 0 = step s 0 ^^^ step t 0 ^^^ step 0 0 :=
  fun all => absurd (all 524288 1048576) (by decide)

/-! ## The whole hash -/

/-- Little-endian value of up to four bytes. -/
def load (xs : Bytes) : UInt32 := xs.foldr (fun b v => b.toUInt32+256*v) 0

structure Lanes where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  deriving Repr, DecidableEq

def base : Lanes := ⟨p1+p2,p2,0,0-p1⟩

/-- Complete words of the input. -/
def words : Bytes → List UInt32
  | a::b::c::d::rest => load [a,b,c,d]::words rest
  | _ => []

/-- Four words at a time, one for each lane. -/
def stripes (v : Lanes) : List UInt32 → Lanes
  | a::b::c::d::rest => stripes ⟨step v.a a,step v.b b,step v.c c,step v.d d⟩ rest
  | _ => v

def combine (v : Lanes) : UInt32 := rot v.a 1+rot v.b 7+rot v.c 12+rot v.d 18

/-- Fewer than 16 bytes at the end. -/
def ending (h : UInt32) : Bytes → UInt32
  | a::b::c::d::rest => ending (rot (h+load [a,b,c,d]*p3) 17*p4) rest
  | rest => rest.foldl (fun h b => rot (h+b.toUInt32*p5) 11*p1) h

def avalanche (h : UInt32) : UInt32 :=
  let h := (h ^^^ (h >>> 15))*p2
  let h := (h ^^^ (h >>> 13))*p3
  h ^^^ (h >>> 16)

/-- The hash from the lanes behind all complete stripes. -/
def finish (size : Nat) (v : Lanes) (tail : Bytes) : UInt32 :=
  avalanche (ending ((if size < 16 then p5 else combine v)+UInt32.ofNat size) tail)

def hash (xs : Bytes) : UInt32 :=
  finish xs.length (stripes base (words xs)) (xs.drop (16*(xs.length/16)))

/-- The lanes of consecutive chunks form a chain. The later chunk starts from the state that
    the earlier one leaves behind. -/
theorem stripes_append (v : Lanes) : ∀ (ws us : List UInt32), ws.length%4 = 0 →
    stripes v (ws++us) = stripes (stripes v ws) us
  | [], _, _ => rfl
  | [_], _, whole => absurd whole (by simp)
  | [_,_], _, whole => absurd whole (by simp)
  | [_,_,_], _, whole => absurd whole (by simp)
  | a::b::c::d::ws, us, whole =>
    stripes_append ⟨step v.a a,step v.b b,step v.c c,step v.d d⟩ ws us (by
      simp only [List.length_cons] at whole
      omega)

/-- **Four lanes keep a wrong guess as well.** The lanes agree behind a chunk only if they
    agree in front of it. -/
theorem stripes_guess (v u : Lanes) (ws : List UInt32) :
    stripes v ws = stripes u ws ↔ v = u := by
  refine ⟨?_,fun same => by rw [same]⟩
  have back : ∀ (n : Nat) (ws : List UInt32) (v u : Lanes), ws.length ≤ n →
      stripes v ws = stripes u ws → v = u := by
    intro n
    induction n with
    | zero =>
      intro ws v u le eq
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp le)] at eq
      exact eq
    | succ n ih =>
      intro ws v u le eq
      match ws, le, eq with
      | [], _, eq => exact eq
      | [_], _, eq => exact eq
      | [_,_], _, eq => exact eq
      | [_,_,_], _, eq => exact eq
      | a::b::c::d::ws, le, eq =>
        have one := ih ws _ _ (by simp only [List.length_cons] at le; omega) eq
        simp only [Lanes.mk.injEq] at one
        obtain ⟨ea,eb,ec,ed⟩ := one
        have same (s t w : UInt32) (eq : step s w = step t w) : s = t :=
          (run_guess s t [w]).mp eq
        obtain ⟨_,_,_,_⟩ := v
        obtain ⟨_,_,_,_⟩ := u
        rw [Lanes.mk.injEq]
        exact ⟨same _ _ _ ea,same _ _ _ eb,same _ _ _ ec,same _ _ _ ed⟩
  exact back ws.length ws v u (Nat.le_refl _)

theorem words_length : ∀ xs : Bytes, (words xs).length = xs.length/4
  | [] => rfl
  | [_] => by simp [words]
  | [_,_] => by simp [words]
  | [_,_,_] => by simp [words]
  | a::b::c::d::xs => by
    rw [words,List.length_cons,words_length xs]
    simp only [List.length_cons]
    omega

theorem words_append : ∀ xs ys : Bytes, xs.length%4 = 0 → words (xs++ys) = words xs++words ys
  | [], _, _ => rfl
  | [_], _, whole => absurd whole (by simp)
  | [_,_], _, whole => absurd whole (by simp)
  | [_,_,_], _, whole => absurd whole (by simp)
  | a::b::c::d::xs, ys, whole => by
    have rest := words_append xs ys (by simp only [List.length_cons] at whole; omega)
    change load [a,b,c,d]::words (xs++ys) = load [a,b,c,d]::(words xs++words ys)
    rw [rest]

/-- The hash of a content in two pieces. The later piece needs the lanes behind the earlier one,
    and nothing else of it but its length. -/
theorem hash_append (xs ys : Bytes) (whole : xs.length%16 = 0) :
    hash (xs++ys) = finish (xs.length+ys.length)
      (stripes (stripes base (words xs)) (words ys)) (ys.drop (16*(ys.length/16))) := by
  rw [hash,List.length_append,words_append _ _ (by omega),
    stripes_append _ _ _ (by rw [words_length]; omega),
    show 16*((xs.length+ys.length)/16) = xs.length+16*(ys.length/16) by omega,
    List.drop_length_add_append]

end RCompress.XXH32
