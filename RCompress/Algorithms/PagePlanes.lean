import RCompress.Algorithms.NearCopies
import RCompress.Algorithms.PlaneDecoder

/-!
Two byte planes that use every pair of bytes.

A symbol is one of 256 bytes or one of n positions. Two bytes have 65536 values.
So two planes can tell the symbols apart exactly when n is at most 65280, and a
window of 65535 positions is too large for them by 255. With 65280 positions no
pair is left over. A byte v is (v,0), and position i is (i mod 256, 1 + i / 256).
The lookup table for a known window is then the list of the 256 byte values
followed by the window.

The planes are ordinary byte expansions of the same copies, as in the layout for
32768 positions. A part whose copies stay near is decoded by a worker without
its history. The tokens in front of a later start are decoded when the window is
known. The chain over all parts is the serial decoder.
-/
namespace RCompress.LZ.Provenance

variable {p : Limits} {n : Nat} {ts : List Token} {h x a : Bytes}

/-! ## How many positions fit into two bytes -/

/-- High byte of a symbol, zero for a byte and at least one for a position. -/
def Sym.page : Sym n → UInt8
  | .byte _ => 0
  | .ref i => UInt8.ofNat (1+i/256)

@[simp] theorem word_own (b : UInt8) :
    word (Sym.byte (n := n) b).low (Sym.byte (n := n) b).page = b.toNat := by
  simp [word,Sym.low,Sym.page]

theorem word_page (small : n ≤ 65280) (i : Fin n) :
    word (Sym.ref i).low (Sym.ref i).page = 256+i := by
  have := i.isLt
  simp only [word,Sym.low,Sym.page,UInt8.toNat_ofNat']
  omega

theorem word_injective {a b c d : UInt8} (eq : word a b = word c d) : a = c ∧ b = d := by
  have := a.toNat_lt
  have := c.toNat_lt
  unfold word at eq
  exact ⟨UInt8.toNat_inj.mp (by omega),UInt8.toNat_inj.mp (by omega)⟩

/-- Different symbols have different pairs. -/
theorem pages_injective (small : n ≤ 65280) {x y : Sym n} (low : x.low = y.low)
    (page : x.page = y.page) : x = y := by
  have same : word x.low x.page = word y.low y.page := by rw [low,page]
  cases x with
  | byte b =>
    cases y with
    | byte c => exact congrArg Sym.byte low
    | ref j => rw [word_own,word_page small] at same;have := b.toNat_lt;omega
  | ref i =>
    cases y with
    | byte c => rw [word_own,word_page small] at same;have := c.toNat_lt;omega
    | ref j =>
      rw [word_page small,word_page small] at same
      exact congrArg Sym.ref (Fin.ext (by omega))

/-- Two bytes cannot name more than 65280 positions next to the 256 bytes. -/
theorem pairs_most (code : Sym n → UInt8 × UInt8) (inj : ∀ x y, code x = code y → x = y) :
    n ≤ 65280 := by
  let all : List (Sym n) :=
    (List.range 256).map (fun v => .byte (UInt8.ofNat v)) ++ (List.finRange n).map .ref
  let value : Sym n → Nat := fun x => word (code x).1 (code x).2
  have once : all.Nodup := by
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ List.nodup_range)
      intro v w hv hw ne eq
      have := congrArg UInt8.toNat (Sym.byte.inj eq)
      simp only [UInt8.toNat_ofNat',List.mem_range] at this hv hw
      omega
    · refine List.pairwise_map.mpr ((List.nodup_finRange n).imp ?_)
      intro i j ne eq
      exact ne (Sym.ref.inj eq)
    · rintro x hx y hy rfl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
      contradiction
  have apart : (all.map value).Nodup := by
    refine List.pairwise_map.mpr (once.imp fun ne eq => ne (inj _ _ ?_))
    exact Prod.ext (word_injective eq).1 (word_injective eq).2
  have most := apart.length_le_of_subset (l₂ := List.range 65536) fun k mem => by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (word_lt _ _)
  simp only [all,List.length_map,List.length_append,List.length_range,List.length_finRange]
    at most
  omega

/-- **The cut-off.** A code for the symbols in two bytes exists exactly when the window has
    at most 65280 positions. -/
theorem pairs_iff : (∃ code : Sym n → UInt8 × UInt8, ∀ x y, code x = code y → x = y) ↔
    n ≤ 65280 := by
  constructor
  · rintro ⟨code,inj⟩
    exact pairs_most code inj
  · intro small
    refine ⟨fun x => (x.low,x.page),fun x y eq => ?_⟩
    exact pages_injective small (congrArg Prod.fst eq) (congrArg Prod.snd eq)

/-! ## The planes -/

/-- Dummy window of the high plane. The low plane has the same one as before. -/
def pageWindow (n : Nat) : Vector UInt8 n := Vector.ofFn fun i => UInt8.ofNat (1+i/256)

theorem page_unknown (n : Nat) : (unknown n).map Sym.page = pageWindow n := by
  ext i hi
  simp [unknown,pageWindow,Sym.page]

/-- The low plane of the tokens behind the known bytes `x` of a part. -/
theorem low_follow (x : Bytes) (ts : List Token) :
    decode p ((lowWindow n).toList++x) ts = (follow p n x ts).map (List.map Sym.low) := by
  have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) Sym.low
    ((unknown n).toList++x.map .byte)
  rw [List.map_append,← Vector.toList_map,low_unknown,List.map_map,
    show Sym.low ∘ Sym.byte (n := n) = id from rfl,List.map_id,replay_decode] at run
  exact run

/-- The high plane of the same tokens. Known bytes and literals are zero in it. -/
theorem page_follow (x : Bytes) (ts : List Token) :
    decode p ((pageWindow n).toList++List.replicate x.length 0) (ts.map blank) =
      (follow p n x ts).map (List.map Sym.page) := by
  have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) Sym.page
    ((unknown n).toList++x.map .byte)
  rw [List.map_append,← Vector.toList_map,page_unknown,List.map_map,
    show Sym.page ∘ Sym.byte (n := n) = fun _ => 0 from rfl,List.map_const',
    replay_blank] at run
  exact run

/-! ## Lookup -/

/-- Entry v is v for v < 256 and entry 256 + i is window position i. -/
def cell (w : Vector UInt8 n) (k : Nat) : UInt8 :=
  if k < 256 then UInt8.ofNat k else w[k-256]?.getD 0

/-- The byte of a pair once the window is known. -/
def find (w : Vector UInt8 n) (low page : UInt8) : UInt8 := cell w (word low page)

/-- The lookup table: the 256 byte values and behind them the window. -/
def sheet (w : Vector UInt8 n) : Bytes := (List.range 256).map UInt8.ofNat++w.toList

theorem find_sheet (w : Vector UInt8 n) (low page : UInt8) :
    find w low page = (sheet w)[word low page]?.getD 0 := by
  rw [find,cell,sheet]
  split
  next lt =>
    rw [List.getElem?_append_left (by simpa using lt)]
    simp [lt]
  next ge =>
    rw [List.getElem?_append_right (by simpa using ge)]
    simp

/-- With 65280 positions every pair has its entry. -/
theorem sheet_full (w : Vector UInt8 65280) : (sheet w).length = 65536 := by
  simp [sheet]

theorem find_resolve (small : n ≤ 65280) (w : Vector UInt8 n) (x : Sym n) :
    find w x.low x.page = resolve w x := by
  rw [find]
  cases x with
  | byte b =>
    have := b.toNat_lt
    rw [word_own,cell,ite_eq_left (by omega),UInt8.ofNat_toNat]
    rfl
  | ref i =>
    rw [word_page small,cell,ite_eq_right (by omega)]
    simp [resolve]

/-- No pair names one of the k oldest positions. -/
def present (k : Nat) (c : Bytes × Bytes) : Bool :=
  (List.zipWith word c.1 c.2).all fun x => x < 256 || 256+k ≤ x

/-- One lookup per pair. -/
def fillIn (w : Vector UInt8 n) (c : Bytes × Bytes) : Bytes := List.zipWith (find w) c.1 c.2

/-- Both planes of the tokens behind the known bytes `x`, made by the byte decoder. -/
def pagesFrom (p : Limits) (n : Nat) (x : Bytes) (ts : List Token) : Option (Bytes × Bytes) := do
  let low ← decode p ((lowWindow n).toList++x) ts
  let high ← decode p ((pageWindow n).toList++List.replicate x.length 0) (ts.map blank)
  return (low,high)

/-- Both planes of a part, made by a worker that does not know what lies in front of it. -/
def pages (p : Limits) (n : Nat) (ts : List Token) : Option (Bytes × Bytes) :=
  pagesFrom p n [] ts

theorem pages_follow (x : Bytes) (ts : List Token) : pagesFrom p n x ts =
    (follow p n x ts).map fun s => (s.map Sym.low,s.map Sym.page) := by
  rw [pagesFrom,low_follow,page_follow]
  cases follow p n x ts <;> rfl

theorem zip_pages {β : Type} (f : UInt8 → UInt8 → β) (s : List (Sym n)) :
    List.zipWith f (s.map Sym.low) (s.map Sym.page) = s.map fun x => f x.low x.page := by
  rw [List.zipWith_map,List.zipWith_self]

theorem present_iff (small : n ≤ 65280) (k : Nat) (s : List (Sym n)) :
    present k (s.map Sym.low,s.map Sym.page) = true ↔ Known k s := by
  rw [present,zip_pages,List.all_eq_true]
  constructor
  · intro ok i mem
    have := ok _ (List.mem_map_of_mem mem)
    rw [word_page small] at this
    simp only [Bool.or_eq_true,decide_eq_true_eq] at this
    omega
  · intro ok k at_
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp at_
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    cases x with
    | byte b => rw [word_own];have := b.toNat_lt;omega
    | ref i => rw [word_page small];have := ok i mem;omega

theorem fill_resolve (small : n ≤ 65280) (w : Vector UInt8 n) (s : List (Sym n)) :
    fillIn w (s.map Sym.low,s.map Sym.page) = s.map (resolve w) := by
  rw [fillIn,zip_pages]
  exact List.map_congr_left fun x _ => find_resolve small w x

/-- **Two planes and one lookup per byte.** `h` lies in front of the part and `x` are the
    bytes of the part that the worker knew. The part is rejected exactly when a pair names
    one of the n - |h| missing positions or a token is not legal. -/
theorem pages_from (small : n ≤ 65280) (near : Near n x.length ts) (h : Bytes) :
    decode p (h++x) ts = (pagesFrom p n x ts).bind fun c =>
      if present (n-h.length) c then some (fillIn (frame n h) c) else none := by
  apply Option.ext
  intro out
  rw [decode_iff,expands_follow near,pages_follow]
  cases follow p n x ts with
  | none => simp
  | some s =>
    simp only [Option.some.injEq,Option.map_some,Option.bind_some,exists_eq_left',
      present_iff small,fill_resolve small]
    by_cases ok : Known (n-h.length) s
    · simp [ok,eq_comm]
    · simp [ok]

/-- The same for a worker that knows no byte of the part. -/
theorem pages_decode (small : n ≤ 65280) (near : Near n 0 ts) (h : Bytes) :
    decode p h ts = (pages p n ts).bind fun c =>
      if present (n-h.length) c then some (fillIn (frame n h) c) else none := by
  have all := pages_from (p := p) (x := []) small near h
  rwa [List.append_nil] at all

/-- The statement as a relation. Two ordinary byte expansions, one test on the pairs and one
    lookup per byte give the serial expansion and nothing else. -/
theorem expands_pages (small : n ≤ 65280) (near : Near n 0 ts) :
    Expands p h ts a ↔ ∃ low high,
      Expands p (lowWindow n).toList ts low ∧
      Expands p (pageWindow n).toList (ts.map blank) high ∧
      (∀ k ∈ List.zipWith word low high, k < 256 ∨ 256+(n-h.length) ≤ k) ∧
      a = List.zipWith (find (frame n h)) low high := by
  rw [← decode_iff,pages_decode small near]
  simp only [← decode_iff,pages,pagesFrom,List.append_nil,List.length_nil,List.replicate_zero,
    Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq]
  constructor
  · rintro ⟨_,⟨low,one,high,two,rfl⟩,found⟩
    split at found
    next ok =>
      cases found
      refine ⟨low,high,one,two,fun k mem => ?_,rfl⟩
      simpa using List.all_eq_true.mp ok k mem
    next => contradiction
  · rintro ⟨low,high,one,two,ok,rfl⟩
    have good : present (n-h.length) (low,high) = true :=
      List.all_eq_true.mpr fun k mem => by simpa using ok k mem
    exact ⟨_,⟨low,one,high,two,rfl⟩,ite_eq_left good⟩

/-- Any range of the output needs the pairs of that range only. The bytes that the next part
    can reach are the last ones, so the serial step has a constant size. -/
theorem fill_range (w : Vector UInt8 n) (c : Bytes × Bytes) (i m : Nat) :
    ((fillIn w c).drop i).take m =
      fillIn w ((c.1.drop i).take m,(c.2.drop i).take m) := by
  simp only [fillIn,List.drop_zipWith,List.take_zipWith]

/-! ## A chain of parts -/

/-- A part of a stream. The head is decoded when the bytes in front of the part are known.
    The body is decoded by a worker that does not know them. -/
structure Part where
  head : List Token
  body : List Token
  deriving Repr

/-- The tokens of all parts in order. -/
def tokensOf (cs : List Part) : List Token := cs.flatMap fun c => c.head++c.body

/-- The chain over the parts, `h` is the output in front of them. The planes of all bodies
    may exist before the chain begins. -/
def linked (p : Limits) (n : Nat) (h : Bytes) : List Part → Option Bytes
  | [] => some []
  | c::cs => do
    let planes ← pages p n c.body
    let x ← decode p (retain p.window h) c.head
    if present (n-(h++x).length) planes then
      let y := x++fillIn (frame n (h++x)) planes
      (linked p n (h++y) cs).map (y++·)
    else none

/-- **The chain of parts is the serial decoder**, for every division of the stream whose
    bodies obey the rule for near copies. It rejects the same streams. -/
theorem linked_decode (small : n ≤ 65280) {cs : List Part} (near : ∀ c ∈ cs, Near n 0 c.body)
    (h : Bytes) : linked p n h cs = decode p h (tokensOf cs) := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    have more := ih fun d mem => near d (List.mem_cons_of_mem _ mem)
    have all : tokensOf (c::cs) = c.head++(c.body++tokensOf cs) := by simp [tokensOf]
    rw [all,Planes.decode_append,linked,Planes.decode_retain (Nat.le_refl _)]
    cases decode p h c.head with
    | none => cases pages p n c.body <;> rfl
    | some x =>
      rw [Option.bind_some,Planes.decode_append,
        pages_decode small (near c List.mem_cons_self)]
      cases pages p n c.body with
      | none => rfl
      | some planes =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        split
        next =>
          simp only [Option.bind_some,more,List.append_assoc,Option.map_map]
          congr 1
        next => rfl

/-- The rule for a later start makes any division fit for the chain. -/
def divide (n : Nat) (ts : List Token) : Part := ⟨(restart n ts).1,(restart n ts).2⟩

/-- **Every division works** when each worker starts again behind a copy that is too far. -/
theorem linked_restart (small : n ≤ 65280) (h : Bytes) (tss : List (List Token)) :
    linked p n h (tss.map (divide n)) = decode p h tss.flatten := by
  rw [linked_decode small]
  · congr 1
    induction tss with
    | nil => rfl
    | cons ts tss ih =>
      have one : (divide n ts).head++(divide n ts).body = ts := (restart_first n ts).1
      rw [List.map_cons,tokensOf,List.flatMap_cons,one,List.flatten_cons,← ih,tokensOf]
  · intro c mem
    obtain ⟨ts,_,rfl⟩ := List.mem_map.mp mem
    exact (restart_first n ts).2.1

end RCompress.LZ.Provenance
