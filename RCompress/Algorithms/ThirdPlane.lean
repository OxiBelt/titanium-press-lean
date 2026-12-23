import RCompress.Algorithms.PagePlanes

/-!
A third plane for the oldest positions.

Two byte planes name the 256 bytes and 65280 positions. A window of up to 130816
positions needs one more bit. A symbol gets a rank: first the bytes, then the
newest 65280 positions, then the older ones. The low and the middle byte of the
rank are the two planes. The third plane is one for the old positions and zero
for everything else.

All three planes are byte expansions of the same copies, so every legal part can
be decoded without its history. While all copies stay near, the third plane is
zero and the others are the known two planes. A worker can therefore begin with
two planes and add the third one at the first copy that is too far.
-/
namespace RCompress.LZ.Provenance

variable {p : Limits} {n k : Nat} {ts : List Token} {h a : Bytes}

/-! ## Ranks -/

/-- Bytes, then the newest 65280 positions, then the older ones. -/
def Sym.rank : Sym n → Nat
  | .byte b => b.toNat
  | .ref i => if i+65280 < n then 65536+i else 256+(i+65280-n)

/-- The window position of a rank that is not a byte. -/
def spot (n v : Nat) : Nat := if v < 65536 then v-256+n-65280 else v-65536

theorem rank_ref (i : Fin n) : 256 ≤ (Sym.ref i).rank ∧ spot n (Sym.ref i).rank = i := by
  have := i.isLt
  simp only [Sym.rank,spot]
  split
  next => exact ⟨by omega,by rw [ite_eq_right (by omega)];omega⟩
  next => exact ⟨by omega,by rw [ite_eq_left (by omega)];omega⟩

/-- Different symbols have different ranks. -/
theorem rank_injective {x y : Sym n} (eq : x.rank = y.rank) : x = y := by
  cases x with
  | byte b =>
    have := b.toNat_lt
    cases y with
    | byte c => exact congrArg Sym.byte (UInt8.toNat_inj.mp eq)
    | ref j => have := (rank_ref j).1;simp only [Sym.rank] at *;omega
  | ref i =>
    cases y with
    | byte c => have := c.toNat_lt;have := (rank_ref i).1;simp only [Sym.rank] at *;omega
    | ref j =>
      refine congrArg Sym.ref (Fin.ext ?_)
      rw [← (rank_ref i).2,← (rank_ref j).2,eq]

/-- One lookup. Rank v < 256 is a byte, and all others are window positions. -/
def seek (w : Vector UInt8 n) (v : Nat) : UInt8 :=
  if v < 256 then UInt8.ofNat v else w[spot n v]?.getD 0

theorem seek_rank (w : Vector UInt8 n) (x : Sym n) : seek w x.rank = resolve w x := by
  cases x with
  | byte b =>
    have := b.toNat_lt
    rw [seek,Sym.rank,ite_eq_left (by omega),UInt8.ofNat_toNat]
    rfl
  | ref i =>
    rw [seek,ite_eq_right (Nat.not_lt.mpr (rank_ref i).1),(rank_ref i).2]
    simp [resolve]

theorem rank_lt (x : Sym n) : x.rank < 65536+(n-65280) := by
  cases x with
  | byte b => have := b.toNat_lt;simp only [Sym.rank];omega
  | ref i => have := i.isLt;simp only [Sym.rank];split <;> omega

/-- The lookup table is the one of two planes with the k oldest positions behind it. -/
theorem seek_sheet (w : Vector UInt8 (k+65280)) {v : Nat} (lt : v < 65536+k) : seek w v =
    ((List.range 256).map UInt8.ofNat++(w.toList.drop k++w.toList.take k))[v]?.getD 0 := by
  have size : w.toList.length = k+65280 := Vector.length_toList
  rw [seek]
  split
  next lt =>
    rw [List.getElem?_append_left (by simpa using lt)]
    simp [lt]
  next ge =>
    rw [List.getElem?_append_right (by simpa using ge),List.length_map,List.length_range,spot]
    split
    next =>
      rw [List.getElem?_append_left (by rw [List.length_drop];omega),List.getElem?_drop,
        show v-256+(k+65280)-65280 = k+(v-256) by omega]
      simp
    next =>
      rw [List.getElem?_append_right (by rw [List.length_drop];omega),List.length_drop,size,
        show v-256-(k+65280-k) = v-65536 by omega,List.getElem?_take,ite_eq_left (by omega)]
      simp

/-! ## Three planes -/

def Sym.first (x : Sym n) : UInt8 := UInt8.ofNat x.rank
def Sym.second (x : Sym n) : UInt8 := UInt8.ofNat (x.rank/256)
def Sym.third (x : Sym n) : UInt8 := UInt8.ofNat (x.rank/65536)

/-- The value of three bytes. -/
def triple (low mid top : UInt8) : Nat := word low mid+65536*top.toNat

theorem triple_rank (small : n ≤ 130816) (x : Sym n) :
    triple x.first x.second x.third = x.rank := by
  have := rank_lt x
  simp only [triple,word,Sym.first,Sym.second,Sym.third,UInt8.toNat_ofNat']
  omega

/-- The third plane is one for the positions that two planes cannot name, and zero for all
    other symbols. -/
theorem third_flag (small : n ≤ 130816) (x : Sym n) :
    x.third = 0 ∧ x.rank < 65536 ∨ x.third = 1 ∧ 65536 ≤ x.rank := by
  have := rank_lt x
  by_cases lt : x.rank < 65536
  · exact .inl ⟨by rw [Sym.third,Nat.div_eq_of_lt lt];rfl,lt⟩
  · refine .inr ⟨?_,by omega⟩
    rw [Sym.third,show x.rank/65536 = 1 by omega]
    rfl

/-- The ranks of a part from three byte expansions. The literals enter the first plane as they
    are and the others as zeros. -/
def ranks (p : Limits) (n : Nat) (ts : List Token) : Option (List Nat) := do
  let low ← decode p ((unknown n).map Sym.first).toList ts
  let mid ← decode p ((unknown n).map Sym.second).toList (ts.map blank)
  let top ← decode p ((unknown n).map Sym.third).toList (ts.map blank)
  return List.zipWith (fun v t => v+65536*t.toNat) (List.zipWith word low mid) top

/-- A plane in which literals are zero is one view of the symbolic replay. -/
theorem flat_trace (f : Sym n → UInt8) (zero : ∀ b, f (.byte b) = 0) (ts : List Token) :
    decode p ((unknown n).map f).toList (ts.map blank) = (trace p n ts).map (List.map f) := by
  have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) f (unknown n).toList
  rw [← Vector.toList_map,show f ∘ Sym.byte (n := n) = fun _ => 0 from funext zero,
    replay_blank] at run
  exact run

/-- The three planes hold the ranks of the symbolic replay. -/
theorem ranks_trace (small : n ≤ 130816) (ts : List Token) :
    ranks p n ts = (trace p n ts).map (List.map Sym.rank) := by
  have own (b : UInt8) : (Sym.byte (n := n) b).first = b := UInt8.ofNat_toNat
  have none_ (b : UInt8) : (Sym.byte (n := n) b).second = 0 ∧
      (Sym.byte (n := n) b).third = 0 := by
    have := b.toNat_lt
    simp only [Sym.second,Sym.third,Sym.rank,Nat.div_eq_of_lt (show b.toNat < 256 by omega),
      Nat.div_eq_of_lt (show b.toNat < 65536 by omega)]
    exact ⟨rfl,rfl⟩
  have low : decode p ((unknown n).map Sym.first).toList ts =
      (trace p n ts).map (List.map Sym.first) := by
    have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) Sym.first (unknown n).toList
    rw [← Vector.toList_map,show Sym.first ∘ Sym.byte (n := n) = id from funext own,
      replay_decode] at run
    exact run
  rw [ranks,low,flat_trace _ fun b => (none_ b).1,flat_trace _ fun b => (none_ b).2]
  have all (s : List (Sym n)) : List.zipWith (fun v t => v+65536*t.toNat)
      (List.zipWith word (s.map Sym.first) (s.map Sym.second)) (s.map Sym.third) =
        s.map Sym.rank := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      simp only [List.map_cons,List.zipWith_cons_cons,ih]
      congr 1
      exact triple_rank small x
  cases trace p n ts with
  | none => rfl
  | some s => exact congrArg some (all s)

/-- The rank does not name one of the m oldest positions. -/
def spare (n m v : Nat) : Bool := v < 256 || m ≤ spot n v

theorem spare_rank (m : Nat) (x : Sym n) : spare n m x.rank = true ↔ ∀ i, x = .ref i → m ≤ i := by
  cases x with
  | byte b => have := b.toNat_lt;simp [spare,Sym.rank,show b.toNat < 256 by omega]
  | ref i =>
    have low := (rank_ref i).1
    simp [spare,(rank_ref i).2,Nat.not_lt.mpr low]

/-- **Every legal part can be decoded alone.** Three byte expansions, one test on the ranks and
    one lookup per byte give the serial expansion, for every history h. No copy is too far
    as long as the format has at most n <= 130816 positions. -/
theorem expands_ranks (small : n ≤ 130816) (le : p.window ≤ n) :
    Expands p h ts a ↔ ∃ vs, ranks p n ts = some vs ∧
      vs.all (spare n (n-h.length)) = true ∧ a = vs.map (seek (frame n h)) := by
  rw [expands_trace le,ranks_trace small]
  have test (s : List (Sym n)) :
      (s.map Sym.rank).all (spare n (n-h.length)) = true ↔ Known (n-h.length) s := by
    rw [List.all_map,List.all_eq_true]
    constructor
    · intro ok i mem
      exact (spare_rank _ _).mp (ok _ mem) i rfl
    · intro ok x mem
      exact (spare_rank _ x).mpr fun i eq => ok i (eq ▸ mem)
  have look (s : List (Sym n)) :
      (s.map Sym.rank).map (seek (frame n h)) = s.map (resolve (frame n h)) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => seek_rank _ x
  constructor
  · rintro ⟨s,run,ok,rfl⟩
    exact ⟨_,by rw [run,Option.map_some],(test s).mpr ok,(look s).symm⟩
  · rintro ⟨vs,run,ok,rfl⟩
    obtain ⟨s,made,rfl⟩ := Option.map_eq_some_iff.mp run
    exact ⟨s,made,(test s).mp ok,look s⟩

/-- Any range of the output needs the ranks of that range only. -/
theorem seek_range (w : Vector UInt8 n) (vs : List Nat) (i m : Nat) :
    ((vs.map (seek w)).drop i).take m = ((vs.drop i).take m).map (seek w) := by
  rw [← List.map_drop,← List.map_take]

/-! ## The third plane begins late -/

/-- The symbols of the smaller window inside the larger one. -/
def older {m : Nat} (k : Nat) : Sym m → Sym (k+m)
  | .byte b => .byte b
  | .ref i => .ref ⟨k+i,Nat.add_lt_add_left i.isLt k⟩

/-- The k oldest positions do not occur while all copies are near. -/
theorem trace_older {m : Nat} (near : Near m 0 ts) :
    trace p (k+m) ts = (trace p m ts).map (List.map (older k)) := by
  have size : (unknown (k+m)).toList.length = k+m := Vector.length_toList
  have own : (unknown (k+m)).toList.drop k = (unknown m).toList.map (older k) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [unknown,older]
  have run := replay_map (p := p) (ts := ts) (lit := Sym.byte) (older k) (unknown m).toList
  rw [show older k ∘ Sym.byte = Sym.byte (n := k+m) from rfl,← own] at run
  have skip := replay_near (p := p) (lit := Sym.byte) ((unknown (k+m)).toList.take k)
    ((unknown (k+m)).toList.drop k) near (by rw [List.length_drop];omega)
  rw [List.take_append_drop] at skip
  rw [trace,trace,← run,skip]

theorem older_rank (k : Nat) (x : Sym 65280) : (older k x).rank = word x.low x.page := by
  cases x with
  | byte b => exact (word_own b).symm
  | ref i =>
    rw [word_page (Nat.le_refl _)]
    simp only [older,Sym.rank]
    rw [ite_eq_right (by omega)]
    omega

/-- **Two planes are enough until a copy is too far.** Up to there the third plane is zero, and
    the others are the two planes of the smaller window. -/
theorem ranks_near (small : k ≤ 65536) (near : Near 65280 0 ts) :
    ranks p (k+65280) ts = (pages p 65280 ts).map fun c => List.zipWith word c.1 c.2 := by
  rw [ranks_trace (by omega),trace_older near,pages,pages_follow,follow_nil]
  generalize trace p 65280 ts = run
  cases run with
  | none => rfl
  | some s =>
    simp only [Option.map_some,List.map_map,Option.some.injEq,zip_pages]
    exact List.map_congr_left fun x _ => older_rank k x

/-- The dummy window of the third plane has ones for the k oldest positions, then zeros. -/
theorem third_window (small : k ≤ 65536) {m : Nat} (size : m = 65280) :
    ((unknown (k+m)).map Sym.third).toList = List.replicate k 1++List.replicate m 0 := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have lt : i < k+m := by simpa using hi
    simp only [unknown,Vector.getElem_toList,Vector.getElem_map,Vector.getElem_ofFn,Sym.third,
      Sym.rank,List.getElem_append,List.length_replicate,List.getElem_replicate]
    by_cases old : i < k
    · rw [ite_eq_left (by omega),show (65536+i)/65536 = 1 by omega]
      simp [old]
    · rw [ite_eq_right (by omega),Nat.div_eq_of_lt (by omega)]
      simp [old]

/-- **The third plane can begin at the first copy that is too far.** `ts` are the tokens in front
    of it. Their part of the plane is zero, so a worker that begins with two planes adds the
    dummy window and as many zeros as it has bytes, and goes on. -/
theorem third_late {us : List Token} (near : Near 65280 0 ts) (legal : ∀ t ∈ ts, Legal p t) :
    decode p ((unknown (k+65280)).map Sym.third).toList ((ts++us).map blank) =
      (decode p (((unknown (k+65280)).map Sym.third).toList++List.replicate (span ts) 0)
        (us.map blank)).map (List.replicate (span ts) 0++·) := by
  have zero (x : Sym 65280) : (older k x).third = 0 := by
    have := x.low.toNat_lt
    have := x.page.toNat_lt
    rw [Sym.third,older_rank,Nat.div_eq_of_lt (by unfold word;omega)]
    rfl
  obtain ⟨s,run⟩ := Option.isSome_iff_exists.mp
    (near_replay (lit := Sym.byte) near legal (u := (unknown 65280).toList)
      (Nat.le_of_eq Vector.length_toList.symm))
  have front : decode p ((unknown (k+65280)).map Sym.third).toList (ts.map blank) =
      some (List.replicate (span ts) 0) := by
    rw [flat_trace _ (fun b => by
      have := b.toNat_lt
      rw [Sym.third,Sym.rank,Nat.div_eq_of_lt (by omega)]
      rfl),trace_older near,show trace p 65280 ts = some s from run,Option.map_some,
      Option.map_some,List.map_map,show Sym.third ∘ older k = fun _ => 0 from funext zero,
      List.map_const',trace_length run]
    rfl
  rw [List.map_append,Planes.decode_append,front,Option.bind_some]

end RCompress.LZ.Provenance
