import RCompress.Algorithms.SharedOutput

/-!
Two planes for bytes and absolute positions.

A symbol of the private output is stored as a byte v and a 16-bit number g. A finished
byte b is (b,0). Position q is ((q - base) mod 256, 256 + (q - base) / 256). The base is
a multiple of 65536, and 255 pieces of 65536 bytes can be named from there. Both planes
are executions of the same copies.

The finished output is read in pieces of 65536 bytes. The upper half of g selects a
piece, the lower half and v an entry of it. Piece 0 is a table that maps every byte to
itself, so a finished byte and a position take the same lookup. The module makes no claim
about speed.
-/
namespace RCompress.LZ.Shared

variable {base start w : Nat} {final : Nat → UInt8} {f : Nat → Nat} {is : List (Item Nat)}
  {x y : Mark}

namespace Mark

/-- The positions that a pair can name. -/
def Fits (base : Nat) : Mark → Prop
  | .byte _ => True
  | .at q => base ≤ q ∧ q < base+255*65536

instance (base : Nat) (x : Mark) : Decidable (x.Fits base) := by
  cases x <;> unfold Fits <;> infer_instance

def low (base : Nat) : Mark → UInt8
  | .byte b => b
  | .at q => UInt8.ofNat ((q-base)%256)

/-- Zero for a byte, at least 256 for a position. -/
def high (base : Nat) : Mark → UInt16
  | .byte _ => 0
  | .at q => UInt16.ofNat (256+(q-base)/256)

theorem high_at {q : Nat} (ok : (Mark.at q).Fits base) :
    ((Mark.at q).high base).toNat = 256+(q-base)/256 := by
  obtain ⟨_,lt⟩ := ok
  simp only [high,UInt16.toNat_ofNat']
  omega

theorem low_at (base q : Nat) : ((Mark.at q).low base).toNat = (q-base)%256 := by
  simp only [low,UInt8.toNat_ofNat']
  omega

/-- The number alone tells finished bytes and positions apart. -/
theorem high_zero (ok : x.Fits base) : x.high base = 0 ↔ ∃ b, x = .byte b := by
  cases x with
  | byte b => exact ⟨fun _ => ⟨b,rfl⟩,fun _ => rfl⟩
  | «at» q =>
    refine ⟨fun zero => ?_,by rintro ⟨_,eq⟩;contradiction⟩
    have num := congrArg UInt16.toNat zero
    rw [high_at ok,UInt16.toNat_zero] at num
    omega

/-- **Different symbols have different pairs.** -/
theorem pair_injective (hx : x.Fits base) (hy : y.Fits base) (low : x.low base = y.low base)
    (high : x.high base = y.high base) : x = y := by
  cases x with
  | byte b =>
    obtain ⟨c,rfl⟩ := (high_zero hy).mp high.symm
    exact congrArg Mark.byte low
  | «at» p =>
    cases y with
    | byte c =>
      obtain ⟨_,eq⟩ := (high_zero hx).mp high
      contradiction
    | «at» q =>
      have a := congrArg UInt8.toNat low
      have b := congrArg UInt16.toNat high
      rw [low_at,low_at] at a
      rw [high_at hx,high_at hy] at b
      obtain ⟨_,_⟩ := hx
      obtain ⟨_,_⟩ := hy
      exact congrArg Mark.at (by omega)

end Mark

/-! ## Lookup -/

/-- Entry i of piece k of the finished output. -/
def piece (final : Nat → UInt8) (k i : Nat) : UInt8 := final (65536*k+i)

/-- The pieces that the upper half of g selects. Entry v of piece 0 is v. -/
def shelf (final : Nat → UInt8) (base : Nat) : Nat → Nat → UInt8
  | 0, i => UInt8.ofNat i
  | k+1, i => piece final (base/65536+k) i

/-- The byte of a pair. -/
def look (final : Nat → UInt8) (base : Nat) (v : UInt8) (g : UInt16) : UInt8 :=
  shelf final base (g.toNat/256) (g.toNat%256*256+v.toNat)

/-- Every pair is a valid index into 256 pieces of 65536 entries. -/
theorem look_bounds (v : UInt8) (g : UInt16) :
    g.toNat/256 < 256 ∧ g.toNat%256*256+v.toNat < 65536 := by
  have := g.toNat_lt
  have := v.toNat_lt
  omega

/-- **The lookup is the byte of the symbol.** For a position it reads the entry of that
    position and no other one. -/
theorem look_value (whole : base%65536 = 0) (final : Nat → UInt8) (ok : x.Fits base) :
    look final base (x.low base) (x.high base) = x.value final := by
  cases x with
  | byte b => simp [look,Mark.low,Mark.high,shelf,Mark.value]
  | «at» q =>
    have num := Mark.high_at ok
    have low := Mark.low_at base q
    obtain ⟨le,lt⟩ := ok
    have upper : ((Mark.at q).high base).toNat/256 = (q-base)/65536+1 := by omega
    rw [look,low,upper,shelf,piece,Mark.value]
    congr 1
    omega

/-! ## Each plane is an execution of the same copies -/

/-- What a worker writes into the low plane for a position in front of its group. -/
def lowSeed (final : Nat → UInt8) (f : Nat → Nat) (base i q : Nat) : UInt8 :=
  if q < f i then final q else UInt8.ofNat ((q-base)%256)

/-- What it writes into the high plane at the same moment. -/
def highSeed (f : Nat → Nat) (base i q : Nat) : UInt16 :=
  if q < f i then 0 else UInt16.ofNat (256+(q-base)/256)

def lowPlane (final : Nat → UInt8) (f : Nat → Nat) (base start : Nat) (is : List (Item Nat)) :
    List UInt8 := solo id (lowSeed final f base) start [] is

/-- Literals are zero in the high plane. -/
def highPlane (f : Nat → Nat) (base start : Nat) (is : List (Item Nat)) : List UInt16 :=
  solo (fun _ => 0) (highSeed f base) start [] is

theorem low_plane (final : Nat → UInt8) (f : Nat → Nat) (base start : Nat)
    (is : List (Item Nat)) :
    lowPlane final f base start is = (drafted final f start is).map (Mark.low base) := by
  have map := solo_map (lit := Mark.byte) (see := glance final f) (start := start)
    (Mark.low base) [] is
  have seed : (fun i q => (glance final f i q).low base) = lowSeed final f base := by
    funext i q
    unfold glance lowSeed
    split <;> rfl
  rw [seed] at map
  exact map

theorem high_plane (final : Nat → UInt8) (f : Nat → Nat) (base start : Nat)
    (is : List (Item Nat)) :
    highPlane f base start is = (drafted final f start is).map (Mark.high base) := by
  have map := solo_map (lit := Mark.byte) (see := glance final f) (start := start)
    (Mark.high base) [] is
  have seed : (fun i q => (glance final f i q).high base) = highSeed f base := by
    funext i q
    unfold glance highSeed
    split <;> rfl
  rw [seed] at map
  exact map

/-! ## Which groups fit -/

/-- The base of a group when no distance exceeds w. -/
def baseOf (start w : Nat) : Nat := (start-w)/65536*65536

theorem baseOf_whole (start w : Nat) : baseOf start w%65536 = 0 := Nat.mul_mod_left ..

/-- Distances up to 254 pieces always fit. -/
theorem fits_window (small : w ≤ 254*65536) (near : ∀ d n, Item.copy d n ∈ is → d ≤ w) :
    ∀ x ∈ drafted final f start is, x.Fits (baseOf start w) := by
  intro x mem
  cases x with
  | byte b => trivial
  | «at» q =>
    obtain ⟨lt,reach,_⟩ := draft_marks near mem
    unfold baseOf Mark.Fits
    omega

/-- For any distances it is enough that no frontier was below the base. -/
theorem fits_frontier (low : ∀ i, base ≤ f i) (room : start ≤ base+255*65536) :
    ∀ x ∈ drafted final f start is, x.Fits base := by
  intro x mem
  cases x with
  | byte b => trivial
  | «at» q =>
    obtain ⟨w,near⟩ := copies_near is
    obtain ⟨lt,_,i,le⟩ := draft_marks near mem
    have := low i
    unfold Mark.Fits
    omega

/-- **Two planes and pieces of the output give the serial bytes.** -/
theorem planes_serial (h : Bytes) (f : Nat → Nat) (is : List (Item Nat))
    (whole : base%65536 = 0) (fits : ∀ x ∈ drafted (byteAt h) f h.length is, x.Fits base) :
    List.zipWith (look (byteAt h) base) (lowPlane (byteAt h) f base h.length is)
      (highPlane f base h.length is) = serial h is := by
  rw [low_plane,high_plane (byteAt h),List.zipWith_map,List.zipWith_self,
    ← fill_serial h f is,fill]
  exact List.map_congr_left fun x mem => look_value whole _ (fits x mem)

/-- The groups in order on planes. No distance exceeds w. -/
def commitPlanes (w : Nat) (h : Bytes) : List ((Nat → Nat) × List (Item Nat)) → Bytes
  | [] => []
  | g::gs =>
    let base := baseOf h.length w
    let a := List.zipWith (look (byteAt h) base) (lowPlane (byteAt h) g.1 base h.length g.2)
      (highPlane g.1 base h.length g.2)
    a ++ commitPlanes w (h++a) gs

/-- **Groups on planes are serial execution.** -/
theorem commitPlanes_serial (small : w ≤ 254*65536) (h : Bytes)
    (gs : List ((Nat → Nat) × List (Item Nat)))
    (near : ∀ g ∈ gs, ∀ d n, Item.copy d n ∈ g.2 → d ≤ w) :
    commitPlanes w h gs = serial h (gs.flatMap (·.2)) := by
  induction gs generalizing h with
  | nil => rfl
  | cons g gs ih =>
    rw [commitPlanes,planes_serial h g.1 g.2 (baseOf_whole ..)
      (fits_window small (near g List.mem_cons_self)),
      ih _ fun g mem => near g (List.mem_cons_of_mem _ mem),List.flatMap_cons,serial_append]

end RCompress.LZ.Shared
