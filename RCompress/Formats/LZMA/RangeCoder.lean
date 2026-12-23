import RCompress.Spec.LZ

/-!
The range coder of LZMA.

An interval of 32 bits is split for every bit. The part for a zero comes first. A
range below 2^24 is multiplied by 256, and one byte leaves the encoder or enters the
decoder. `spell` is the encoder on unbounded numbers. `Writer` is the encoder of LZMA
with a 33-bit low end, one byte that waits for a carry and a count of 255 bytes behind
it. Both give the same bytes, and the decoder reads the bits back for all weights that
follow from earlier bits. It ends with the code 0 and has read every byte.

The writer starts from the same state for every chunk. The module makes no claim about
speed.
-/
namespace RCompress.LZMA

/-- How a bit is weighted: with an 11-bit probability of a zero, or with equal parts. -/
inductive Weight where
  | adaptive (p : Nat)
  | direct
  deriving Repr, DecidableEq

/-- The ranges for a zero and for a one. -/
def Weight.parts (w : Weight) (R : Nat) : Nat × Nat := match w with
  | .adaptive p => (R/2048*p,R-R/2048*p)
  | .direct => (R/2,R/2)

/-- Probabilities that LZMA can reach. -/
def Weight.Fair : Weight → Prop
  | .adaptive p => 31 ≤ p ∧ p ≤ 2017
  | .direct => True

/-- The range behind a bit before it is normalized, and the distance of its lower end. -/
def Weight.choose (w : Weight) (R : Nat) (b : Bool) : Nat × Nat :=
  if b then ((w.parts R).2,(w.parts R).1) else ((w.parts R).1,0)

/-! ## The encoder on unbounded numbers -/

/-- The distance from the lower end of the interval to the end of the code word, counted in
    units of the last byte, and the number of bytes that are shifted out. -/
def spell : Nat → List (Weight × Bool) → Nat × Nat
  | _, [] => (0,0)
  | R, (w,b)::rest =>
    let (R',add) := w.choose R b
    if R' < 2^24 then
      let (v,k) := spell (256*R') rest
      (add*256^(k+1)+v,k+1)
    else
      let (v,k) := spell R' rest
      (add*256^k+v,k)

/-- The lowest k bytes of a number, the most significant one first. -/
def digits : Nat → Nat → Bytes
  | 0, _ => []
  | k+1, v => UInt8.ofNat (v/256^k) :: digits k v

/-- The bytes of a chunk. The first one is always zero. -/
def encode (bits : List (Weight × Bool)) : Bytes :=
  let (v,k) := spell (2^32-1) bits
  digits (k+5) v

/-! ## The decoder -/

structure Reader where
  range : Nat
  code : Nat
  rest : Bytes
  deriving Repr, DecidableEq

/-- Read one bit. It fails when a byte is missing. -/
def Reader.read (r : Reader) (w : Weight) : Option (Bool × Reader) :=
  let b := decide ((w.parts r.range).1 ≤ r.code)
  let (R,add) := w.choose r.range b
  if R < 2^24 then match r.rest with
    | [] => none
    | x::xs => some (b,⟨256*R,256*(r.code-add)+x.toNat,xs⟩)
  else some (b,⟨R,r.code-add,r.rest⟩)

/-- The decoder reads a zero and four bytes of code. -/
def Reader.start : Bytes → Option Reader
  | x::a::b::c::d::rest =>
    if x = 0 then some ⟨2^32-1,((a.toNat*256+b.toNat)*256+c.toNat)*256+d.toNat,rest⟩ else none
  | _ => none

/-- A model whose weights follow from the bits so far. -/
structure Source (S : Type) where
  weight : S → Weight
  step : S → Bool → S

variable {S : Type} {m : Source S} {s : S} {R k v : Nat} {w : Weight} {b : Bool} {bits : List Bool}

namespace Source

/-- The bits with their weights. -/
def mark (m : Source S) (s : S) : List Bool → List (Weight × Bool)
  | [] => []
  | b::bits => (m.weight s,b) :: m.mark (m.step s b) bits

/-- Read n bits. The decoder computes the weights from the bits it has read. -/
def readMany (m : Source S) : Nat → S → Reader → Option (List Bool × S × Reader)
  | 0, s, r => some ([],s,r)
  | n+1, s, r => do
    let (b,r) ← r.read (m.weight s)
    let (bits,s,r) ← m.readMany n (m.step s b) r
    return (b::bits,s,r)

end Source

/-! ## Reading back -/

/-- Ranges that the coder can be in between two bits. -/
def Wide (R : Nat) : Prop := 2^24 ≤ R ∧ R ≤ 2^32

/-- The number of bytes that leave when the range is normalized. -/
def moved (R : Nat) : Nat := if R < 2^24 then 1 else 0

/-- Both parts are positive after a normalization step, and they fit into the range. -/
theorem choose_wide (wide : Wide R) (fair : w.Fair) (b : Bool) :
    let R' := (w.choose R b).1
    Wide (256^moved R'*R') ∧ (w.choose R b).2+R' ≤ R := by
  unfold Wide moved at *
  cases w with
  | direct =>
    cases b <;> simp only [Weight.choose,Weight.parts,Bool.false_eq_true,↓reduceIte] <;>
      (split <;> omega)
  | adaptive p =>
    obtain ⟨low,high⟩ := fair
    have unit : 2^13 ≤ R/2048 := by omega
    have whole : R/2048*2048 ≤ R := Nat.div_mul_le_self R 2048
    have h1 : R/2048*31 ≤ R/2048*p := Nat.mul_le_mul_left _ low
    have h2 : R/2048*p ≤ R/2048*2017 := Nat.mul_le_mul_left _ high
    cases b <;> simp only [Weight.choose,Weight.parts,Bool.false_eq_true,↓reduceIte] <;>
      (generalize R/2048*p = part at *;split <;> omega)

theorem spell_cons (w : Weight) (b : Bool) (rest : List (Weight × Bool)) :
    let R' := (w.choose R b).1
    let next := spell (256^moved R'*R') rest
    spell R ((w,b)::rest) =
      ((w.choose R b).2*256^(next.2+moved R')+next.1,next.2+moved R') := by
  simp only [spell,moved]
  split <;> simp

/-- The code word stays inside the interval. -/
theorem spell_inside {es : List (Weight × Bool)} (wide : Wide R)
    (fair : ∀ e ∈ es, e.1.Fair) : (spell R es).1 < R*256^(spell R es).2 := by
  induction es generalizing R with
  | nil =>
    simp only [spell]
    have := wide.1
    omega
  | cons e es ih =>
    obtain ⟨w,b⟩ := e
    obtain ⟨wide',fit⟩ := choose_wide wide (fair _ List.mem_cons_self) b
    have eq := spell_cons (R := R) w b es
    dsimp only at eq fit wide'
    rw [eq]
    have inner := ih wide' fun e mem => fair e (List.mem_cons_of_mem _ mem)
    generalize moved (w.choose R b).1 = u at *
    generalize spell _ es = next at *
    dsimp only
    have : (w.choose R b).2*256^(next.2+u)+256^u*(w.choose R b).1*256^next.2 ≤
        R*256^(next.2+u) := by
      rw [Nat.pow_add,show 256^u*(w.choose R b).1*256^next.2 =
        (w.choose R b).1*(256^next.2*256^u) by grind,← Nat.add_mul]
      exact Nat.mul_le_mul_right _ fit
    omega

@[simp] theorem digits_length (k v : Nat) : (digits k v).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [digits,List.length_cons,ih]

/-- Higher bytes do not matter. -/
theorem digits_mod (k v : Nat) : digits k (v%256^k) = digits k v := by
  have general (j k v : Nat) (le : j ≤ k) : digits j (v%256^k) = digits j v := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [digits,digits,ih (by omega)]
      congr 1
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat']
      have split : 256^k = 256^j*256^(k-j) := by rw [← Nat.pow_add];congr 1;omega
      have more : 256^(k-j) = 256*256^(k-j-1) := by
        rw [← Nat.pow_succ']
        congr 1
        omega
      rw [split,Nat.mod_mul_right_div_self,more]
      exact Nat.mod_mul_right_mod ..
  exact general k k v (Nat.le_refl k)

theorem digits_add (k c v : Nat) : digits k (c*256^k+v) = digits k v := by
  rw [← digits_mod k (c*256^k+v),Nat.mul_comm,Nat.mul_add_mod,digits_mod]

/-- The state of a decoder in front of a code word that is followed by other bytes. -/
def Reader.facing (R : Nat) (word : Nat × Nat) (tail : Bytes) : Reader :=
  ⟨R,word.1/256^word.2,digits word.2 word.1++tail⟩

/-- One bit. The decoder finds the part of the interval that the encoder chose. -/
theorem read_one (wide : Wide R) (fair : w.Fair) (b : Bool) {es : List (Weight × Bool)}
    (rest : ∀ e ∈ es, e.1.Fair) (tail : Bytes) :
    let R' := 256^moved (w.choose R b).1*(w.choose R b).1
    (Reader.facing R (spell R ((w,b)::es)) tail).read w =
      some (b,Reader.facing R' (spell R' es) tail) := by
  obtain ⟨wide',fit⟩ := choose_wide wide fair b
  have eq := spell_cons (R := R) w b es
  dsimp only at eq wide' ⊢
  rw [eq]
  have inner := spell_inside wide' rest
  generalize next : spell (256^moved (w.choose R b).1*(w.choose R b).1) es = word at *
  obtain ⟨v,k⟩ := word
  have small : v/256^(k+moved (w.choose R b).1) < (w.choose R b).1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)),Nat.pow_add]
    calc v < _ := inner
      _ = _ := by grind
  have code : ((w.choose R b).2*256^(k+moved (w.choose R b).1)+v)/
      256^(k+moved (w.choose R b).1) = (w.choose R b).2+v/256^(k+moved (w.choose R b).1) := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),Nat.add_comm]
  have side : decide ((w.parts R).1 ≤ (w.choose R b).2+v/256^(k+moved (w.choose R b).1)) = b := by
    cases b with
    | false =>
      simp only [Weight.choose,Bool.false_eq_true,↓reduceIte] at small ⊢
      simpa using small
    | true => simp [Weight.choose]
  unfold Reader.read Reader.facing
  dsimp only
  rw [code,side,Nat.add_sub_cancel_left]
  by_cases low : (w.choose R b).1 < 2^24
  · have one : moved (w.choose R b).1 = 1 := by simp [moved,low]
    simp only [one] at *
    rw [ite_eq_left low,digits,List.cons_append]
    dsimp only
    have top : (w.choose R b).2*256^(k+1)+v = (w.choose R b).2*256*256^k+v := by
      rw [Nat.pow_succ]
      grind
    rw [top,digits_add,Nat.add_comm ((w.choose R b).2*256*256^k) v,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),UInt8.toNat_ofNat',
      Nat.pow_succ,← Nat.div_div_eq_div_mul]
    have : (v/256^k+(w.choose R b).2*256)%2^8 = v/256^k%256 := by omega
    rw [this,show 256*(v/256^k/256)+v/256^k%256 = v/256^k by omega,Nat.pow_one]
  · have zero : moved (w.choose R b).1 = 0 := by simp [moved,low]
    simp only [zero,Nat.add_zero,Nat.pow_zero,Nat.one_mul] at *
    rw [ite_eq_right low,digits_add]

/-- **The decoder reads the bits back**, for every model whose weights follow from the bits
    so far. It ends with the code 0 in front of the bytes that follow the chunk, and its
    model is the one of the encoder. -/
theorem read_mark (wide : Wide R) (fair : ∀ s, (m.weight s).Fair) (tail : Bytes) :
    ∃ R', m.readMany bits.length s (.facing R (spell R (m.mark s bits)) tail) =
      some (bits,bits.foldl m.step s,⟨R',0,tail⟩) := by
  induction bits generalizing s R with
  | nil => exact ⟨R,by simp [Source.mark,Source.readMany,Reader.facing,spell,digits]⟩
  | cons b bits ih =>
    have weights : ∀ (bits : List Bool) (s : S), ∀ e ∈ m.mark s bits, e.1.Fair := by
      intro bits
      induction bits with
      | nil => intro s e mem;contradiction
      | cons b bits ih =>
        intro s e mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact fair s
        · exact ih _ e later
    have one := read_one wide (fair s) b (weights bits (m.step s b)) tail
    obtain ⟨R',more⟩ := ih (s := m.step s b) (choose_wide wide (fair s) b).1
    refine ⟨R',?_⟩
    dsimp only at one
    rw [List.length_cons,Source.readMany,Source.mark,one]
    simp only [Option.bind_eq_bind,Option.bind_some,more,Option.pure_def,List.foldl_cons]

/-- Five bytes hold a number below 2^32 with a zero in front. -/
theorem start_digits {k v : Nat} (small : v < (2^32-1)*256^k) (tail : Bytes) :
    Reader.start (digits (k+5) v++tail) = some (.facing (2^32-1) (v,k) tail) := by
  have pos : 0 < 256^k := Nat.pow_pos (by omega)
  have word : v/256^k < 2^32-1 := (Nat.div_lt_iff_lt_mul pos).mpr small
  have high (j : Nat) : v/256^(k+j) = v/256^k/256^j := by
    rw [Nat.pow_add,Nat.div_div_eq_div_mul]
  simp only [digits,List.cons_append,Reader.start,high,Reader.facing]
  generalize v/256^k = x at word
  rw [ite_eq_left]
  · congr 2
    simp only [UInt8.toNat_ofNat']
    omega
  · apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat',Nat.div_eq_of_lt (by omega)]
    rfl

/-- **Round trip of a chunk.** The bytes behind the chunk are untouched. -/
theorem round_trip (fair : ∀ s, (m.weight s).Fair) (s : S) (bits : List Bool) (tail : Bytes) :
    ∃ r R', Reader.start (encode (m.mark s bits)++tail) = some r ∧
      m.readMany bits.length s r = some (bits,bits.foldl m.step s,⟨R',0,tail⟩) := by
  have wide : Wide (2^32-1) := by unfold Wide;omega
  have weights : ∀ e ∈ m.mark s bits, e.1.Fair := by
    induction bits generalizing s with
    | nil => intro e mem;contradiction
    | cons b bits ih =>
      intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact fair s
      · exact ih _ e later
  obtain ⟨R',read⟩ := read_mark (s := s) (bits := bits) wide fair tail
  exact ⟨_,R',start_digits (spell_inside wide weights) tail,read⟩

/-! ## The encoder of LZMA -/

/-- The low end of the interval has up to 33 bits. `cache` is the last byte that a carry can
    still change, and `pending` counts the bytes 255 behind it. -/
structure Writer where
  low : Nat
  range : Nat
  cache : Nat
  pending : Nat
  out : Bytes
  deriving Repr, DecidableEq

namespace Writer

def start : Writer := ⟨0,2^32-1,0,0,[]⟩

/-- Move one byte out of the low end. A byte 255 has to wait for the next carry. -/
def shift (w : Writer) : Writer :=
  if w.low < 0xFF000000 ∨ 2^32 ≤ w.low then
    let carry := w.low/2^32
    ⟨w.low%2^24*256,w.range,w.low/2^24%256,0,
      w.out++UInt8.ofNat (w.cache+carry)::List.replicate w.pending (UInt8.ofNat (255+carry))⟩
  else ⟨w.low%2^24*256,w.range,w.cache,w.pending+1,w.out⟩

def put (w : Writer) (e : Weight × Bool) : Writer :=
  let (R,add) := e.1.choose w.range e.2
  if R < 2^24 then shift ⟨w.low+add,256*R,w.cache,w.pending,w.out⟩
  else ⟨w.low+add,R,w.cache,w.pending,w.out⟩

/-- Five shifts empty the low end. -/
def finish (w : Writer) : Bytes := w.shift.shift.shift.shift.shift.out

end Writer

/-- The encoder of one chunk. -/
def write (es : List (Weight × Bool)) : Bytes := (es.foldl Writer.put .start).finish

/-- The number that is spelled by bytes, the most significant one first. -/
def number (bs : Bytes) : Nat := bs.foldl (fun n b => 256*n+b.toNat) 0

theorem number_append (as bs : Bytes) :
    number (as++bs) = number as*256^bs.length+number bs := by
  have shifted (bs : Bytes) (n : Nat) :
      bs.foldl (fun n b => 256*n+b.toNat) n = n*256^bs.length+number bs := by
    induction bs generalizing n with
    | nil => simp [number]
    | cons b bs ih =>
      rw [number,List.foldl_cons,List.foldl_cons,ih,ih (256*0+b.toNat),List.length_cons,
        Nat.pow_succ]
      grind
  rw [number,List.foldl_append,shifted]
  rfl

theorem number_cons (b : UInt8) (bs : Bytes) :
    number (b::bs) = b.toNat*256^bs.length+number bs := by
  have := number_append [b] bs
  simpa [number] using this

theorem number_lt (bs : Bytes) : number bs < 256^bs.length := by
  induction bs with
  | nil => simp [number]
  | cons b bs ih =>
    rw [number_cons,List.length_cons,Nat.pow_succ]
    have := b.toNat_lt
    have : b.toNat*256^bs.length ≤ 255*256^bs.length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem digits_number (bs : Bytes) : digits bs.length (number bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have lt := number_lt bs
    rw [number_cons,List.length_cons,digits,digits_add,ih,Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),Nat.div_eq_of_lt lt,Nat.zero_add,
      UInt8.ofNat_toNat]

theorem number_replicate (k : Nat) : number (List.replicate k 255) = 256^k-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have pos : 0 < 256^k := Nat.pow_pos (by omega)
    rw [List.replicate_succ,number_cons,ih,List.length_replicate,Nat.pow_succ,
      show (255 : UInt8).toNat = 255 from rfl]
    omega

theorem number_zeros (k : Nat) : number (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,number_cons,ih];simp

namespace Writer

variable {x : Writer}

/-- The low end of the interval as an unbounded number. -/
def total (x : Writer) : Nat :=
  ((number x.out*256+x.cache)*256^x.pending+(256^x.pending-1))*2^32+x.low

def count (x : Writer) : Nat := x.out.length+x.pending

/-- A carry can reach the waiting byte only if that byte is less than 255. -/
def Safe (x : Writer) (R : Nat) : Prop :=
  x.cache ≤ 255 ∧ x.low < 2^33 ∧ x.low+R ≤ 2^33 ∧
    (x.cache < 255 ∨ x.low < 2^32 ∧ x.low+R ≤ 2^32)

/-- **One shift.** The low end is multiplied by 256, whether a carry arrives or not. -/
theorem shift_total (safe : x.Safe R) (small : R ≤ 2^24) :
    x.shift.total = 256*x.total ∧ x.shift.count = x.count+1 ∧ x.shift.Safe (256*R) ∧
      x.shift.range = x.range ∧ x.shift.low = x.low%2^24*256 := by
  obtain ⟨low,range,cache,pending,out⟩ := x
  obtain ⟨byte,bits,fit,free⟩ := safe
  dsimp only at byte bits fit free
  unfold shift
  dsimp only
  by_cases flush : low < 0xFF000000 ∨ 2^32 ≤ low
  · rw [ite_eq_left flush]
    refine ⟨?_,by simp [count];omega,?_,rfl,rfl⟩
    · have tail : number (UInt8.ofNat (cache+low/2^32) ::
          List.replicate pending (UInt8.ofNat (255+low/2^32))) =
            cache*256^pending+(256^pending-1)+low/2^32 := by
        have pos : 0 < 256^pending := Nat.pow_pos (by omega)
        rw [number_cons,List.length_replicate,UInt8.toNat_ofNat']
        rcases (show low/2^32 = 0 ∨ low/2^32 = 1 by omega) with zero | one
        · rw [zero,Nat.add_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
          exact congrArg _ (number_replicate pending)
        · rw [one,Nat.mod_eq_of_lt (by omega),Nat.add_mul,Nat.one_mul]
          rw [show UInt8.ofNat (255+1) = 0 from rfl,number_zeros]
          omega
      have all := number_append out (UInt8.ofNat (cache+low/2^32) ::
          List.replicate pending (UInt8.ofNat (255+low/2^32)))
      rw [tail,List.length_cons,List.length_replicate] at all
      simp only [total,all,Nat.pow_zero,Nat.sub_self,Nat.add_zero,Nat.mul_one]
      have join : number out*256^(pending+1)+(cache*256^pending+(256^pending-1)+low/2^32) =
          (number out*256+cache)*256^pending+(256^pending-1)+low/2^32 := by
        rw [Nat.pow_succ,Nat.add_mul]
        grind
      obtain ⟨P,eq⟩ : ∃ P, P = (number out*256+cache)*256^pending+(256^pending-1) := ⟨_,rfl⟩
      rw [join,← eq]
      omega
    · unfold Safe
      dsimp only
      omega
  · rw [ite_eq_right flush]
    refine ⟨?_,by simp [count];omega,?_,rfl,rfl⟩
    · have pos : 0 < 256^pending := Nat.pow_pos (by omega)
      simp only [total]
      have join : (number out*256+cache)*256^(pending+1)+(256^(pending+1)-1) =
          256*((number out*256+cache)*256^pending+(256^pending-1))+255 := by
        rw [Nat.pow_succ,← Nat.mul_assoc]
        omega
      rw [join]
      generalize (number out*256+cache)*256^pending+(256^pending-1) = P
      omega
    · unfold Safe
      dsimp only
      omega

/-- The writer keeps the low end of the unbounded encoder. -/
theorem put_total {es : List (Weight × Bool)} (safe : x.Safe x.range) (wide : Wide x.range)
    (fair : ∀ e ∈ es, e.1.Fair) :
    (es.foldl put x).total = x.total*256^(spell x.range es).2+(spell x.range es).1 ∧
      (es.foldl put x).count = x.count+(spell x.range es).2 ∧
      (es.foldl put x).Safe 0 := by
  induction es generalizing x with
  | nil =>
    refine ⟨by simp [spell],by simp [spell],?_⟩
    unfold Safe at *
    dsimp only [List.foldl_nil]
    omega
  | cons e es ih =>
    obtain ⟨w,b⟩ := e
    obtain ⟨wide',fit⟩ := choose_wide wide (fair _ List.mem_cons_self) b
    have eq := spell_cons (R := x.range) w b es
    dsimp only at eq fit wide'
    rw [eq,List.foldl_cons]
    have step : (x.put (w,b)).range = 256^moved (w.choose x.range b).1*(w.choose x.range b).1 ∧
        (x.put (w,b)).Safe (x.put (w,b)).range ∧
        (x.put (w,b)).total = (x.total+(w.choose x.range b).2)*
          256^moved (w.choose x.range b).1 ∧
        (x.put (w,b)).count = x.count+moved (w.choose x.range b).1 := by
      unfold put
      dsimp only
      by_cases low : (w.choose x.range b).1 < 2^24
      · have one : moved (w.choose x.range b).1 = 1 := by simp [moved,low]
        rw [ite_eq_left low,one,Nat.pow_one]
        have next : (Writer.mk (x.low+(w.choose x.range b).2) (256*(w.choose x.range b).1)
            x.cache x.pending x.out).Safe (w.choose x.range b).1 := by
          rw [one] at wide'
          unfold Safe at *
          dsimp only
          have := wide'.1
          omega
        obtain ⟨t,c,s,r,_⟩ := shift_total next (by omega)
        refine ⟨r,by rw [r];exact s,?_,c⟩
        rw [t]
        simp only [total]
        omega
      · have zero : moved (w.choose x.range b).1 = 0 := by simp [moved,low]
        rw [ite_eq_right low,zero,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
        refine ⟨rfl,?_,by simp only [total];omega,rfl⟩
        unfold Safe at *
        dsimp only
        omega
    obtain ⟨range,safe',tot,cnt⟩ := step
    obtain ⟨t,c,s⟩ := ih safe' (by rw [range];exact wide') fun e mem =>
      fair e (List.mem_cons_of_mem _ mem)
    rw [range] at t c
    refine ⟨?_,by rw [c,cnt];omega,s⟩
    rw [t,tot,Nat.pow_add]
    grind

end Writer

/-- **The encoder of LZMA writes the digits of the unbounded low end.** Late carries and
    chains of 255 bytes are handled exactly. -/
theorem write_eq {es : List (Weight × Bool)} (fair : ∀ e ∈ es, e.1.Fair) :
    write es = encode es := by
  have safe : Writer.start.Safe Writer.start.range :=
    ⟨by decide,by decide,by decide,.inl (by decide)⟩
  have wide : Wide Writer.start.range := ⟨by decide,by decide⟩
  obtain ⟨tot,cnt,s0⟩ := Writer.put_total safe wide fair
  unfold write encode
  generalize es.foldl Writer.put .start = x at *
  have start : Writer.start.total = 0 ∧ Writer.start.count = 0 := ⟨rfl,rfl⟩
  rw [start.1,Nat.zero_mul,Nat.zero_add] at tot
  rw [start.2,Nat.zero_add] at cnt
  change _ = (let (v,k) := spell Writer.start.range es;digits (k+5) v)
  dsimp only
  rw [← tot,← cnt,Writer.finish]
  obtain ⟨t1,c1,s1,_,l1⟩ := Writer.shift_total s0 (by omega)
  obtain ⟨t2,c2,s2,_,l2⟩ := Writer.shift_total s1 (by omega)
  obtain ⟨t3,c3,s3,_,l3⟩ := Writer.shift_total s2 (by omega)
  obtain ⟨t4,c4,s4,_,l4⟩ := Writer.shift_total s3 (by omega)
  obtain ⟨t5,c5,s5,_,l5⟩ := Writer.shift_total s4 (by omega)
  have empty : x.shift.shift.shift.shift.low = 0 := by omega
  generalize x.shift.shift.shift.shift = y at *
  have last : y.shift.pending = 0 ∧ y.shift.cache = 0 ∧ y.shift.low = 0 := by
    unfold Writer.shift
    simp [empty]
  have value : number y.shift.out = x.total := by
    have : y.shift.total = number y.shift.out*256*2^32 := by
      simp [Writer.total,last]
    omega
  have length : y.shift.out.length = x.count+5 := by
    have : y.shift.count = y.shift.out.length := by simp [Writer.count,last]
    omega
  rw [← value,← length,digits_number]

end RCompress.LZMA
