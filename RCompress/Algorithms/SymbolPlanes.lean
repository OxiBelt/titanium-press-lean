import RCompress.Algorithms.Provenance

/-!
Two byte planes for one symbolic chunk.

A symbol is stored as a low and a high byte. A byte v is (v,0). A reference to
window position i is (i mod 256, 128 + i / 256), which needs n ≤ 32768. The
planes are independent byte expansions of the same copies. They differ only in
the window they start from and in the literals, which are zero in the high
plane. One table with 65536 entries turns a pair back into a byte when the
window is known.
-/
namespace RCompress.LZ.Provenance

variable {p : Limits} {n : Nat} {ts : List Token} {h a : Bytes}

def Sym.low : Sym n → UInt8
  | .byte b => b
  | .ref i => UInt8.ofNat (i%256)

/-- Zero for a byte, at least 128 for a reference. -/
def Sym.high : Sym n → UInt8
  | .byte _ => 0
  | .ref i => UInt8.ofNat (128+i/256)

/-- The number that a pair of planes spells at one position. -/
def word (low high : UInt8) : Nat := low.toNat+256*high.toNat

theorem word_lt (low high : UInt8) : word low high < 65536 := by
  have := low.toNat_lt
  have := high.toNat_lt
  unfold word
  omega

@[simp] theorem word_byte (b : UInt8) : word (Sym.byte (n := n) b).low (Sym.byte (n := n) b).high =
    b.toNat := by
  simp [word,Sym.low,Sym.high]

theorem word_ref (small : n ≤ 32768) (i : Fin n) :
    word (Sym.ref i).low (Sym.ref i).high = 32768+i := by
  have := i.isLt
  simp only [word,Sym.low,Sym.high,UInt8.toNat_ofNat']
  omega

/-- Different symbols have different pairs. -/
theorem planes_injective (small : n ≤ 32768) {x y : Sym n}
    (low : x.low = y.low) (high : x.high = y.high) : x = y := by
  have same : word x.low x.high = word y.low y.high := by rw [low,high]
  cases x with
  | byte b =>
    cases y with
    | byte c => exact congrArg Sym.byte low
    | ref j => rw [word_byte,word_ref small] at same;have := b.toNat_lt;omega
  | ref i =>
    cases y with
    | byte c => rw [word_byte,word_ref small] at same;have := c.toNat_lt;omega
    | ref j =>
      rw [word_ref small,word_ref small] at same
      exact congrArg Sym.ref (Fin.ext (by omega))

/-- The high plane alone tells bytes and references apart. -/
theorem high_zero (small : n ≤ 32768) (x : Sym n) : x.high = 0 ↔ ∃ b, x = .byte b := by
  cases x with
  | byte b => exact ⟨fun _ => ⟨b,rfl⟩,fun _ => rfl⟩
  | ref i =>
    have := i.isLt
    refine ⟨fun zero => ?_,by rintro ⟨_,eq⟩;contradiction⟩
    have num := congrArg UInt8.toNat zero
    simp only [Sym.high,UInt8.toNat_ofNat',UInt8.toNat_zero] at num
    omega

/-! ## Each plane is an ordinary byte expansion -/

/-- Dummy window of the low plane. -/
def lowWindow (n : Nat) : Vector UInt8 n := Vector.ofFn fun i => UInt8.ofNat (i%256)

/-- Dummy window of the high plane. -/
def highWindow (n : Nat) : Vector UInt8 n := Vector.ofFn fun i => UInt8.ofNat (128+i/256)

theorem low_unknown (n : Nat) : (unknown n).map Sym.low = lowWindow n := by
  ext i hi
  simp [unknown,lowWindow,Sym.low]

theorem high_unknown (n : Nat) : (unknown n).map Sym.high = highWindow n := by
  ext i hi
  simp [unknown,highWindow,Sym.high]

/-- The high plane sees a zero in place of every literal and the same copies. -/
def blank : Token → Token
  | .lit _ => .lit 0
  | .copy d l => .copy d l

theorem replay_blank (h : Bytes) (ts : List Token) :
    replay p (fun _ => 0) h ts = decode p h (ts.map blank) := by
  rw [← replay_decode]
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih =>
    have one : emit p (fun _ => 0) h t = emit p id h (blank t) := by cases t <;> rfl
    simp only [List.map_cons,replay,one,ih]

theorem low_plane (ts : List Token) :
    decode p (lowWindow n).toList ts = (trace p n ts).map (List.map Sym.low) := by
  rw [← replay_decode,← low_unknown,Vector.toList_map]
  exact replay_map (lit := Sym.byte) Sym.low _

theorem high_plane (ts : List Token) :
    decode p (highWindow n).toList (ts.map blank) = (trace p n ts).map (List.map Sym.high) := by
  rw [← replay_blank,← high_unknown,Vector.toList_map]
  exact replay_map (lit := Sym.byte) Sym.high _

/-! ## Lookup -/

/-- Entry v is v for v < 256 and entry 32768 + i is window position i. No other
    entry is ever read. -/
def entry (w : Vector UInt8 n) (k : Nat) : UInt8 :=
  if k < 256 then UInt8.ofNat k else w[k-32768]?.getD 0

/-- The lookup table of one window. -/
def table (w : Vector UInt8 n) : Vector UInt8 65536 := Vector.ofFn fun k => entry w k

/-- Table lookup. A pair of bytes is always a valid index. -/
def look (w : Vector UInt8 n) (low high : UInt8) : UInt8 :=
  (table w)[word low high]'(word_lt low high)

theorem look_entry (w : Vector UInt8 n) (low high : UInt8) :
    look w low high = entry w (word low high) := by
  simp [look,table]

/-- One entry without the rest of the table. Compiled code uses it in place of `look`. -/
def pick (w : Vector UInt8 n) (low high : UInt8) : UInt8 := entry w (word low high)

@[csimp] theorem look_pick : @look = @pick := by
  funext n w low high
  exact look_entry w low high

theorem look_resolve (small : n ≤ 32768) (w : Vector UInt8 n) (x : Sym n) :
    look w x.low x.high = resolve w x := by
  rw [look_entry]
  cases x with
  | byte b =>
    have := b.toNat_lt
    rw [word_byte,entry,ite_eq_left (by omega),UInt8.ofNat_toNat]
    rfl
  | ref i =>
    rw [word_ref small,entry,ite_eq_right (by omega)]
    simp [resolve]

theorem zip_planes {β : Type} (f : UInt8 → UInt8 → β) (s : List (Sym n)) :
    List.zipWith f (s.map Sym.low) (s.map Sym.high) = s.map fun x => f x.low x.high := by
  rw [List.zipWith_map,List.zipWith_self]

/-- **Two planes and a table.** The history enters after both planes are decoded.
    A pair that names one of the n - |h| missing positions rejects the chunk. -/
theorem expands_planes (le : p.window ≤ n) (small : n ≤ 32768) :
    Expands p h ts a ↔ ∃ low high,
      Expands p (lowWindow n).toList ts low ∧
      Expands p (highWindow n).toList (ts.map blank) high ∧
      (∀ k ∈ List.zipWith word low high, k < 256 ∨ 32768+(n-h.length) ≤ k) ∧
      a = List.zipWith (look (frame n h)) low high := by
  have reach (s : List (Sym n)) : (∀ k ∈ List.zipWith word (s.map Sym.low) (s.map Sym.high),
      k < 256 ∨ 32768+(n-h.length) ≤ k) ↔ Known (n-h.length) s := by
    rw [zip_planes]
    constructor
    · intro ok i mem
      have := ok _ (List.mem_map_of_mem mem)
      rw [word_ref small] at this
      omega
    · intro ok k at_
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp at_
      cases x with
      | byte b => rw [word_byte];have := b.toNat_lt;omega
      | ref i => rw [word_ref small];have := ok i mem;omega
  have values (s : List (Sym n)) : List.zipWith (look (frame n h)) (s.map Sym.low)
      (s.map Sym.high) = s.map (resolve (frame n h)) := by
    rw [zip_planes]
    exact List.map_congr_left fun x _ => look_resolve small _ x
  rw [expands_trace le]
  simp only [← decode_iff,low_plane,high_plane,Option.map_eq_some_iff]
  constructor
  · rintro ⟨s,run,known,rfl⟩
    exact ⟨_,_,⟨s,run,rfl⟩,⟨s,run,rfl⟩,(reach s).mpr known,(values s).symm⟩
  · rintro ⟨_,_,⟨s,run,rfl⟩,⟨s',run',rfl⟩,ok,rfl⟩
    cases run.symm.trans run'
    exact ⟨s,run,(reach s).mp ok,values s⟩

end RCompress.LZ.Provenance
