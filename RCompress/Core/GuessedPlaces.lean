import RCompress.Core.PlaceBytes

/-!
Pieces written before their lengths are known.

The place of a piece is the sum of the lengths in front of it. A writer that
does not know them can guess. When every piece gets the room that it can fill at
most, no two writers meet, and a piece stands at its true place exactly when all
pieces in front of it fill their room. One short piece at the end therefore costs
nothing. Behind any other short piece the later ones have to move forward. The
moves are safe in the order of the stream, because a piece never lands on a later
piece that still has to move.

A plan is a list of pieces with their rooms. The statements are about lists of
bytes. They make no claim about speed.
-/
namespace RCompress.Wire.Guess

variable {plan : List (Nat × Bytes)} {o t i : Nat}

/-- Places when every piece gets its whole room. -/
def guessed : Nat → List (Nat × Bytes) → List (Nat × Bytes)
  | _, [] => []
  | o, (room,b)::rest => (o,b)::guessed (o+room) rest

/-- The lengths of the pieces do not exceed their rooms. -/
def Fits (plan : List (Nat × Bytes)) : Prop := ∀ x ∈ plan, x.2.length ≤ x.1

theorem Fits.head {x : Nat × Bytes} {rest : List (Nat × Bytes)} (fits : Fits (x::rest)) :
    x.2.length ≤ x.1 := fits x List.mem_cons_self

theorem Fits.tail {x : Nat × Bytes} {rest : List (Nat × Bytes)} (fits : Fits (x::rest)) :
    Fits rest := fun y mem => fits y (List.mem_cons_of_mem _ mem)

@[simp] theorem guessed_length (o : Nat) (plan : List (Nat × Bytes)) :
    (guessed o plan).length = plan.length := by
  induction plan generalizing o with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨room,b⟩ := x
    simp [guessed,ih]

@[simp] theorem starts_length (o : Nat) (pieces : List Bytes) :
    (starts o pieces).length = pieces.length := by
  induction pieces generalizing o with
  | nil => rfl
  | cons b bs ih => simp [starts,ih]

/-- The guessed place of piece i is the sum of the rooms in front of it. -/
theorem guessed_get (o : Nat) (plan : List (Nat × Bytes)) (i : Nat) :
    (guessed o plan)[i]? = plan[i]?.map fun x => (o+((plan.take i).map (·.1)).sum,x.2) := by
  induction plan generalizing o i with
  | nil => simp [guessed]
  | cons x rest ih =>
    obtain ⟨room,b⟩ := x
    cases i with
    | zero => simp [guessed]
    | succ i => simp [guessed,ih,Nat.add_assoc]

/-- The true place of piece i is the sum of the lengths in front of it. -/
theorem starts_get (o : Nat) (plan : List (Nat × Bytes)) (i : Nat) :
    (starts o (plan.map (·.2)))[i]? =
      plan[i]?.map fun x => (o+((plan.take i).map (·.2.length)).sum,x.2) := by
  induction plan generalizing o i with
  | nil => simp [starts]
  | cons x rest ih =>
    cases i with
    | zero => simp [starts]
    | succ i => simp [starts,ih,Nat.add_assoc]

/-- Two sums agree exactly when no term is short. -/
theorem sums_eq (fits : Fits plan) :
    (plan.map (·.2.length)).sum ≤ (plan.map (·.1)).sum ∧
      ((plan.map (·.2.length)).sum = (plan.map (·.1)).sum ↔ ∀ x ∈ plan, x.2.length = x.1) := by
  induction plan with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨le,eq⟩ := ih fits.tail
    have one := fits.head
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,← eq]
    omega

/-- A true place never lies behind the guessed one. -/
theorem place_before (fits : Fits plan) (i : Nat) :
    ((plan.take i).map (·.2.length)).sum ≤ ((plan.take i).map (·.1)).sum :=
  (sums_eq fun x mem => fits x (List.mem_of_mem_take mem)).1

/-- **A guessed place is right exactly when every earlier piece fills its room.** -/
theorem place_right (fits : Fits plan) (lt : i < plan.length) :
    (guessed 0 plan)[i]? = (starts 0 (plan.map (·.2)))[i]? ↔
      ∀ x ∈ plan.take i, x.2.length = x.1 := by
  rw [guessed_get,starts_get,List.getElem?_eq_getElem lt,
    ← (sums_eq fun x mem => fits x (List.mem_of_mem_take mem)).2]
  simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,and_true,Nat.zero_add]
  exact eq_comm

/-- All places up to and including the first short piece are right, and no later one is. -/
theorem place_first {k : Nat} (fits : Fits plan) (full : ∀ x ∈ plan.take k, x.2.length = x.1)
    (inside : k < plan.length) (short : plan[k].2.length < plan[k].1) (lt : i < plan.length) :
    (guessed 0 plan)[i]? = (starts 0 (plan.map (·.2)))[i]? ↔ i ≤ k := by
  rw [place_right fits lt]
  constructor
  · intro all
    refine Nat.le_of_not_lt fun later => ?_
    have mem : plan[k] ∈ plan.take i := by
      rw [List.mem_take_iff_getElem]
      exact ⟨k,by omega,rfl⟩
    have := all _ mem
    omega
  · intro le x mem
    exact full x (List.take_subset_take_left plan le mem)

/-- **Nothing has to move when only the last piece may be short.** -/
theorem guessed_exact (full : ∀ x ∈ plan.dropLast, x.2.length = x.1) (o : Nat) :
    guessed o plan = starts o (plan.map (·.2)) := by
  induction plan generalizing o with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨room,b⟩ := x
    cases rest with
    | nil => rfl
    | cons y rest =>
      rw [List.dropLast_cons_of_ne_nil (by simp)] at full
      have one : b.length = room := full (room,b) List.mem_cons_self
      rw [guessed,List.map_cons,starts,ih fun x mem => full x (List.mem_cons_of_mem _ mem),one]

/-- Blocks of at most `size` bytes, each written at a multiple of `size`. -/
def blocks (size : Nat) (pieces : List Bytes) : List (Nat × Bytes) := pieces.map ((size,·))

/-- Block i goes to i times the largest block size before any length is known. -/
theorem blocks_get (size : Nat) (pieces : List Bytes) (i : Nat) :
    (guessed 0 (blocks size pieces))[i]? = pieces[i]?.map ((i*size,·)) := by
  rw [guessed_get,blocks,List.getElem?_map]
  cases at_ : pieces[i]? with
  | none => rfl
  | some b =>
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    simp only [Option.map_some,← List.map_take,List.map_map,Function.comp_def,List.map_const',
      List.sum_replicate_nat,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt),Nat.zero_add]

/-- **Full blocks.** When every block but the last one has the full size, the writes at
    multiples of the size give the decoded content, in any order. -/
theorem blocks_placed {size : Nat} {pieces : List Bytes} {jobs : List (Nat × Bytes)}
    (full : ∀ b ∈ pieces.dropLast, b.length = size)
    (perm : jobs.Perm (guessed 0 (blocks size pieces))) {buf : Bytes}
    (room : buf.length = pieces.flatten.length) : placeAll buf jobs = pieces.flatten := by
  have back : (blocks size pieces).map (·.2) = pieces := by
    rw [blocks,List.map_map]
    exact List.map_id pieces
  rw [guessed_exact (by
    intro x mem
    rw [blocks,← List.map_dropLast] at mem
    obtain ⟨b,at_,rfl⟩ := List.mem_map.mp mem
    exact full b at_),back] at perm
  exact place_exact perm room

/-! ## Moving the pieces to their places -/

theorem guessed_later {x : Nat × Bytes} (mem : x ∈ guessed o plan) : o ≤ x.1 := by
  induction plan generalizing o with
  | nil => contradiction
  | cons y rest ih =>
    obtain ⟨room,b⟩ := y
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right ..) (ih later)

/-- Writers at guessed places do not meet. -/
theorem guessed_apart (fits : Fits plan) {x y : Nat × Bytes} (hx : x ∈ guessed o plan)
    (hy : y ∈ guessed o plan) :
    x = y ∨ x.1+x.2.length ≤ y.1 ∨ y.1+y.2.length ≤ x.1 := by
  induction plan generalizing o with
  | nil => contradiction
  | cons z rest ih =>
    obtain ⟨room,b⟩ := z
    have one : b.length ≤ room := fits.head
    rcases List.mem_cons.mp hx with rfl | lx <;> rcases List.mem_cons.mp hy with rfl | ly
    · exact .inl rfl
    · have := guessed_later ly
      exact .inr (.inl (by dsimp only;omega))
    · have := guessed_later lx
      exact .inr (.inr (by dsimp only;omega))
    · exact ih fits.tail lx ly

/-- The writes at guessed places may happen in any order. -/
theorem guessed_any (fits : Fits plan) {jobs : List (Nat × Bytes)}
    (perm : jobs.Perm (guessed o plan)) (buf : Bytes) :
    placeAll buf jobs = placeAll buf (guessed o plan) := by
  refine perm.foldl_eq' (fun x hx y hy z => ?_) buf
  rcases guessed_apart fits (perm.mem_iff.mp hx) (perm.mem_iff.mp hy) with rfl | apart
  · rfl
  · exact place_comm z apart

/-- The bytes of a range. -/
def slice (buf : Bytes) (offset size : Nat) : Bytes := (buf.drop offset).take size

theorem slice_get (buf : Bytes) (offset size i : Nat) :
    (slice buf offset size)[i]? = if i < size then buf[offset+i]? else none := by
  rw [slice,List.getElem?_take,List.getElem?_drop]

/-- A write leaves every range alone that ends in front of it or begins behind it. -/
theorem slice_place {buf piece : Bytes} {offset a size : Nat}
    (apart : a+size ≤ offset ∨ offset+piece.length ≤ a) :
    slice (place buf offset piece) a size = slice buf a size := by
  apply List.ext_getElem?
  intro i
  rw [slice_get,slice_get,place_get]
  split
  next lt =>
    cases buf[a+i]? with
    | none => rfl
    | some old =>
      simp only [Option.map_some,Option.some.injEq]
      split
      · rfl
      · rw [List.getElem?_eq_none (by omega)]
        rfl
  next => rfl

/-- A written piece can be read back. -/
theorem slice_own {buf piece : Bytes} {offset : Nat} (room : offset+piece.length ≤ buf.length) :
    slice (place buf offset piece) offset piece.length = piece := by
  apply List.ext_getElem?
  intro i
  rw [slice_get,place_get]
  split
  next lt =>
    rw [List.getElem?_eq_getElem (show offset+i < buf.length by omega),Option.map_some,
      ite_eq_right (by omega),show offset+i-offset = i by omega,List.getElem?_eq_getElem lt]
    rfl
  next ge => rw [List.getElem?_eq_none (by omega)]

/-- Every piece of a plan stands at its guessed place. -/
def Stands (buf : Bytes) (o : Nat) (plan : List (Nat × Bytes)) : Prop :=
  ∀ x ∈ guessed o plan, slice buf x.1 x.2.length = x.2

/-- After all writes every piece stands at its guessed place. -/
theorem guessed_stands (fits : Fits plan) (o : Nat) (buf : Bytes)
    (room : ∀ x ∈ guessed o plan, x.1+x.2.length ≤ buf.length) :
    Stands (placeAll buf (guessed o plan)) o plan := by
  induction plan generalizing o buf with
  | nil => intro x mem;contradiction
  | cons y rest ih =>
    obtain ⟨size,b⟩ := y
    have one : b.length ≤ size := fits.head
    have keep (jobs : List (Nat × Bytes)) (c : Bytes) (far : ∀ x ∈ jobs, o+b.length ≤ x.1) :
        slice (placeAll c jobs) o b.length = slice c o b.length := by
      induction jobs generalizing c with
      | nil => rfl
      | cons j jobs ih =>
        rw [placeAll,List.foldl_cons]
        refine (ih _ fun x mem => far x (List.mem_cons_of_mem _ mem)).trans ?_
        exact slice_place (.inl (far j List.mem_cons_self))
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · refine (keep (guessed (o+size) rest) (place buf o b) fun x mem => ?_).trans ?_
      · have := guessed_later mem
        omega
      · exact slice_own (room (o,b) List.mem_cons_self)
    · refine ih fits.tail (o+size) (place buf o b) (fun x mem => ?_) x later
      rw [place_length]
      exact room x (List.mem_cons_of_mem _ mem)

/-- Move the pieces one after another, the first one first. The list holds rooms and
    lengths, `o` and `t` are the guessed and the true place of the next piece. A piece is
    read as a whole before it is written, so the two ranges may overlap. -/
def compact (buf : Bytes) : Nat → Nat → List (Nat × Nat) → Bytes
  | _, _, [] => buf
  | o, t, (room,size)::rest =>
    compact (place buf t (slice buf o size)) (o+room) (t+size) rest

theorem compact_from (fits : Fits plan) (buf : Bytes) (behind : t ≤ o)
    (stands : Stands buf o plan) (room : ∀ x ∈ guessed o plan, x.1+x.2.length ≤ buf.length) :
    slice (compact buf o t (plan.map fun x => (x.1,x.2.length))) 0
        (t+((plan.map (·.2)).flatten).length) =
      slice buf 0 t++(plan.map (·.2)).flatten := by
  induction plan generalizing o t buf with
  | nil => simp [compact]
  | cons y rest ih =>
    obtain ⟨size,b⟩ := y
    have one : b.length ≤ size := fits.head
    have here : slice buf o b.length = b := stands (o,b) List.mem_cons_self
    have fit : o+b.length ≤ buf.length := room (o,b) List.mem_cons_self
    have next : Stands (place buf t b) (o+size) rest := by
      intro x mem
      have far := guessed_later mem
      rw [slice_place (.inr (by omega))]
      exact stands x (List.mem_cons_of_mem _ mem)
    have done := ih fits.tail (place buf t b) (o := o+size) (t := t+b.length) (by omega) next
      fun x mem => by
        rw [place_length]
        exact room x (List.mem_cons_of_mem _ mem)
    have front : slice (place buf t b) 0 (t+b.length) = slice buf 0 t++b := by
      have two (c : Bytes) : slice c 0 (t+b.length) = slice c 0 t++slice c t b.length := by
        simp only [slice,List.drop_zero]
        rw [List.take_add]
      rw [two,slice_place (.inl (by omega)),slice_own (by omega)]
    rw [front,Nat.add_assoc,← List.length_append] at done
    simp only [List.map_cons,compact,here,List.flatten_cons]
    rw [done,List.append_assoc]

/-- **Late lengths cost one pass of moves.** The pieces are written at guessed places in
    any order. When all lengths are known, moving them to their true places in the order
    of the stream gives the concatenation. -/
theorem compact_placed (fits : Fits plan) {jobs : List (Nat × Bytes)}
    (perm : jobs.Perm (guessed 0 plan)) {buf : Bytes}
    (room : ∀ x ∈ guessed 0 plan, x.1+x.2.length ≤ buf.length) :
    (compact (placeAll buf jobs) 0 0 (plan.map fun x => (x.1,x.2.length))).take
        ((plan.map (·.2)).flatten).length = (plan.map (·.2)).flatten := by
  have size (jobs : List (Nat × Bytes)) (b : Bytes) :
      (placeAll b jobs).length = b.length := by
    induction jobs generalizing b with
    | nil => rfl
    | cons j jobs ih => exact (ih _).trans (place_length ..)
  rw [guessed_any fits perm]
  have done := compact_from fits (placeAll buf (guessed 0 plan)) (Nat.le_refl 0)
    (guessed_stands fits 0 buf room) (by rw [size];exact room)
  simpa [slice] using done

end RCompress.Wire.Guess
