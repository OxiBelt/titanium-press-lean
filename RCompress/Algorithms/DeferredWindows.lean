import RCompress.Algorithms.DeferredCopies
import RCompress.Algorithms.WindowMaps

/-!
Waiting copies without one serial pass over all of them.

A segment can finish on its own as soon as the window in front of it is there. So only
the windows have to pass from segment to segment. There are two ways to find them.

`finish_maps` takes them from the maps between windows. Every worker computes the map of
its own segment, and the maps combine in any tree (`WindowMaps`). A map has a fixed size.

`finish_fronts` runs in order only those waiting copies that the last window of a
segment depends on. `need` finds them from the last copy to the first. The rest of the
copies runs behind them, with no segment waiting for another one. The list of needed
copies has no bound of its own: in a segment that repeats itself to its end every copy
is needed. `need_everything` is such a segment.
-/
namespace RCompress.LZ.Deferred
open Provenance

variable {p : Limits} {n : Nat} {h out full buf : Bytes} {ts : List Token} {c : Patch}
  {cs : List Patch} {tss : List (List Token)} {rule : List Cell → Nat → Nat → Bool}

/-! ## Windows from maps -/

/-- Bytes in front of the history do no harm. -/
theorem expands_frame (le : p.window ≤ n) (run : Expands p h ts out) :
    Expands p (frame n h).toList ts out := by
  obtain ⟨s,traced,_,eq⟩ := (expands_trace le).mp run
  refine (expands_trace le).mpr ⟨s,traced,?_,by rw [frame_window];exact eq⟩
  rw [Vector.length_toList,Nat.sub_self]
  exact known_zero s

/-- **Every segment finishes with the window from the maps.** The windows in front of all
    segments come from the maps of the segments, in order or from any tree. Then no
    segment needs another one. -/
theorem finish_maps (careful : Careful rule) (le : p.window ≤ n)
    (run : Expands p h tss.flatten out) :
    ∃ ss : List (List (Sym n)), tss.map (trace p n) = ss.map some ∧
      out = (List.zipWith (fun w ts => finish rule w.toList ts)
        (windows (frame n h) (ss.map tailOf)) tss).flatten := by
  induction tss generalizing h out with
  | nil =>
    rw [List.flatten_nil,expands_nil] at run
    exact ⟨[],rfl,run⟩
  | cons ts tss ih =>
    rw [List.flatten_cons,← replay_iff,replay_append] at run
    obtain ⟨a,b,first,rest,rfl⟩ := run
    rw [replay_iff] at first rest
    obtain ⟨s,traced,_,eq⟩ := (expands_trace le).mp first
    obtain ⟨ss,runs,later⟩ := ih rest
    refine ⟨s::ss,by rw [List.map_cons,List.map_cons,traced,runs],?_⟩
    have front : frame n (h++a) = carry (tailOf s) (frame n h) := by rw [eq,frame_carry]
    rw [front] at later
    have step : windows (frame n h) ((s::ss).map tailOf) =
        frame n h :: windows (carry (tailOf s) (frame n h)) (ss.map tailOf) := rfl
    rw [step,List.zipWith_cons_cons,List.flatten_cons,← later,
      finish_exact careful (expands_frame le first)]

/-- The same with the windows of a balanced tree. -/
theorem finish_tree (careful : Careful rule) (le : p.window ≤ n)
    (run : Expands p h tss.flatten out) :
    ∃ ss : List (List (Sym n)), tss.map (trace p n) = ss.map some ∧
      out = (List.zipWith (fun w ts => finish rule w.toList ts)
        (treeScan (frame n h) (ss.map tailOf)) tss).flatten := by
  simp only [treeScan_windows]
  exact finish_maps careful le run

/-! ## The copies that some bytes depend on -/

/-- Split the waiting copies: those that the wanted bytes depend on, the others, and the
    bytes that are wanted in the end. The search goes from the last copy to the first. -/
def need (want : Nat → Bool) : List Patch → List Patch × List Patch × (Nat → Bool)
  | [] => ([],[],want)
  | c::cs =>
    let (keep,skip,want) := need want cs
    if (List.range c.length).any fun i => want (c.place+i) then
      (c::keep,skip,fun j => want j || (List.range c.length).any fun i =>
        c.place+i-c.distance == j)
    else (keep,c::skip,want)

theorem need_cons (want : Nat → Bool) (c : Patch) (cs : List Patch) :
    need want (c::cs) =
      if (List.range c.length).any fun i => (need want cs).2.2 (c.place+i) then
        (c::(need want cs).1,(need want cs).2.1,fun j => (need want cs).2.2 j ||
          (List.range c.length).any fun i => c.place+i-c.distance == j)
      else ((need want cs).1,c::(need want cs).2.1,(need want cs).2.2) := rfl

theorem need_more (want : Nat → Bool) (cs : List Patch) {j : Nat} (yes : want j = true) :
    (need want cs).2.2 j = true := by
  induction cs with
  | nil => exact yes
  | cons c cs ih =>
    rw [need_cons]
    split
    · simp only [ih,Bool.true_or]
    · exact ih

/-- The needed copies are ready in their order, and they cover every wanted byte that was
    not right before. -/
theorem need_ready {right : Nat → Prop} (want : Nat → Bool) (ordered : Ordered cs)
    (fits : ∀ c ∈ cs, c.Fits full)
    (start : ∀ j, (need want cs).2.2 j = true → (∀ c ∈ cs, ¬c.Covers j) → right j) :
    Ready right (need want cs).1 ∧
      ∀ j, (need want cs).2.2 j = true → right j ∨ ∃ c ∈ (need want cs).1, c.Covers j := by
  induction cs generalizing right with
  | nil => exact ⟨trivial,fun j yes => .inl (start j yes (by simp))⟩
  | cons c cs ih =>
    rw [Ordered,List.pairwise_cons] at ordered
    rw [List.forall_mem_cons] at fits
    have positive := fits.1.positive
    rw [need_cons] at start ⊢
    generalize need want cs = found at start ih ⊢
    obtain ⟨keep,skip,more⟩ := found
    dsimp only at start ih ⊢
    cases test : (List.range c.length).any fun i => more (c.place+i) with
    | true =>
      simp only [test,↓reduceIte] at start ⊢
      have source (i : Nat) (lt : i < c.length) (front : ¬c.place ≤ c.place+i-c.distance) :
          right (c.place+i-c.distance) := by
        refine start _ ?_ (List.forall_mem_cons.mpr ⟨fun x => front x.1,fun x mem y => ?_⟩)
        · rw [Bool.or_eq_true,List.any_eq_true]
          exact .inr ⟨i,List.mem_range.mpr lt,by simp⟩
        · have := ordered.1 x mem
          have := y.1
          omega
      obtain ⟨ready,cover⟩ := ih (right := fun j => right j ∨ c.Covers j) ordered.2 fits.2
        fun j yes free => by
          by_cases own : c.Covers j
          · exact .inr own
          · exact .inl (start j (by rw [yes,Bool.true_or]) (List.forall_mem_cons.mpr ⟨own,free⟩))
      refine ⟨⟨fun i lt => ?_,ready⟩,fun j yes => ?_⟩
      · by_cases own : c.place ≤ c.place+i-c.distance
        · exact .inr own
        · exact .inl (source i lt own)
      · rw [Bool.or_eq_true,List.any_eq_true] at yes
        rcases yes with yes | ⟨i,lt,eq⟩
        · rcases cover j yes with (old | own) | ⟨x,mem,at_⟩
          · exact .inl old
          · exact .inr ⟨c,List.mem_cons_self,own⟩
          · exact .inr ⟨x,List.mem_cons_of_mem _ mem,at_⟩
        · rw [List.mem_range] at lt
          have eq := (beq_iff_eq.mp eq).symm
          subst eq
          by_cases own : c.place ≤ c.place+i-c.distance
          · exact .inr ⟨c,List.mem_cons_self,own,by omega⟩
          · exact .inl (source i lt own)
    | false =>
      simp only [test,Bool.false_eq_true,↓reduceIte] at start ⊢
      refine ih ordered.2 fits.2 fun j yes free => start j yes
        (List.forall_mem_cons.mpr ⟨fun own => ?_,free⟩)
      rw [List.any_eq_false] at test
      refine test (j-c.place) (List.mem_range.mpr (by have := own.1;have := own.2;omega)) ?_
      rwa [show c.place+(j-c.place) = j by have := own.1;omega]

/-- The other copies are ready behind the needed ones. -/
theorem skip_ready {right : Nat → Prop} (want : Nat → Bool) (ordered : Ordered cs)
    (fits : ∀ c ∈ cs, c.Fits full)
    (start : ∀ j, j < full.length → (∀ c ∈ cs, ¬c.Covers j) → right j)
    (done : ∀ c ∈ (need want cs).1, ∀ j, c.Covers j → right j) :
    Ready right (need want cs).2.1 := by
  induction cs generalizing right with
  | nil => trivial
  | cons c cs ih =>
    rw [Ordered,List.pairwise_cons] at ordered
    rw [List.forall_mem_cons] at fits
    have positive := fits.1.positive
    have room := fits.1.room
    rw [need_cons] at done ⊢
    generalize need want cs = found at done ih ⊢
    obtain ⟨keep,skip,more⟩ := found
    dsimp only at done ih ⊢
    cases test : (List.range c.length).any fun i => more (c.place+i) with
    | true =>
      simp only [test,↓reduceIte] at done ⊢
      rw [List.forall_mem_cons] at done
      refine ih ordered.2 fits.2 (fun j small free => ?_) done.2
      by_cases own : c.Covers j
      · exact done.1 j own
      · exact start j small (List.forall_mem_cons.mpr ⟨own,free⟩)
    | false =>
      simp only [test,Bool.false_eq_true,↓reduceIte] at done ⊢
      refine ⟨fun i lt => ?_,ih ordered.2 fits.2 (fun j small free => ?_)
        fun x mem j at_ => .inl (done x mem j at_)⟩
      · by_cases own : c.place ≤ c.place+i-c.distance
        · exact .inr own
        · refine .inl (start _ (by omega)
            (List.forall_mem_cons.mpr ⟨fun x => own x.1,fun x mem y => ?_⟩))
          have := ordered.1 x mem
          have := y.1
          omega
      · by_cases own : c.Covers j
        · exact .inr own
        · exact .inl (start j small (List.forall_mem_cons.mpr ⟨own,free⟩))

theorem need_mem (want : Nat → Bool) (cs : List Patch) (x : Patch) :
    x ∈ cs ↔ x ∈ (need want cs).1 ∨ x ∈ (need want cs).2.1 := by
  induction cs with
  | nil => simp [need]
  | cons c cs ih =>
    rw [need_cons]
    split <;> simp only [List.mem_cons,ih] <;> grind

/-- **The needed copies are enough for the wanted bytes.** -/
theorem settle_need (want : Nat → Bool) (len : buf.length = full.length) (ordered : Ordered cs)
    (fits : ∀ c ∈ cs, c.Fits full)
    (start : ∀ j, j < full.length → (∀ c ∈ cs, ¬c.Covers j) → buf[j]? = full[j]?) {j : Nat}
    (yes : want j = true) : (settle buf (need want cs).1)[j]? = full[j]? := by
  have open_ (j : Nat) (free : ∀ c ∈ cs, ¬c.Covers j) : buf[j]? = full[j]? := by
    by_cases small : j < full.length
    · exact start j small free
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  obtain ⟨ready,cover⟩ := need_ready (right := fun j => ∀ c ∈ cs, ¬c.Covers j) want ordered fits
    fun _ _ free => free
  exact settle_right len (fun c mem => fits c ((need_mem want cs c).mpr (.inl mem))) ready open_
    (cover j (need_more want cs yes))

/-- **Each copy runs once.** The needed copies first and the others behind them give the
    finished output, like the whole list in order. -/
theorem settle_split (want : Nat → Bool) (len : buf.length = full.length) (ordered : Ordered cs)
    (fits : ∀ c ∈ cs, c.Fits full)
    (start : ∀ j, j < full.length → (∀ c ∈ cs, ¬c.Covers j) → buf[j]? = full[j]?) :
    settle (settle buf (need want cs).1) (need want cs).2.1 = full := by
  let right := fun j => j < full.length ∧ ∀ c ∈ cs, ¬c.Covers j
  have fits₁ : ∀ c ∈ (need want cs).1, c.Fits full := fun c mem =>
    fits c ((need_mem want cs c).mpr (.inl mem))
  have fits₂ : ∀ c ∈ (need want cs).2.1, c.Fits full := fun c mem =>
    fits c ((need_mem want cs c).mpr (.inr mem))
  have first : Ready (fun j => ∀ c ∈ cs, ¬c.Covers j) (need want cs).1 :=
    (need_ready want ordered fits fun _ _ free => free).1
  have open_ (j : Nat) (free : ∀ c ∈ cs, ¬c.Covers j) : buf[j]? = full[j]? := by
    by_cases small : j < full.length
    · exact start j small free
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have second := skip_ready (right := fun j => (∀ c ∈ cs, ¬c.Covers j) ∨
      ∃ c ∈ (need want cs).1, c.Covers j) want ordered fits (fun _ _ free => .inl free)
    fun c mem j at_ => .inr ⟨c,mem,at_⟩
  apply List.ext_getElem?
  intro j
  refine settle_right (by rw [settle_length,len]) fits₂ second
    (fun j at_ => settle_right len fits₁ first open_ at_) ?_
  by_cases free : ∀ c ∈ cs, ¬c.Covers j
  · exact .inl (.inl free)
  · simp only [Classical.not_forall,Classical.not_not] at free
    obtain ⟨c,mem,cover⟩ := free
    rcases (need_mem want cs c).mp mem with keep | skip
    · exact .inl (.inr ⟨c,keep,cover⟩)
    · exact .inr ⟨c,skip,cover⟩

/-! ## Only the last windows in order -/

/-- The window behind a segment from the window in front of it. Of the waiting copies only
    those run that the last n bytes depend on. -/
def nextWindow (rule : List Cell → Nat → Nat → Bool) (n : Nat) (w : Bytes) (ts : List Token) :
    Bytes :=
  let (cells,cs) := draft rule [] ts
  let buf := fresh w cells
  retain n (settle buf
    (need (fun j => decide (buf.length ≤ j+n)) (cs.map (Patch.shift w.length))).1)

theorem retain_same {x y : Bytes} (len : x.length = y.length)
    (same : ∀ j, x.length ≤ j+n → x[j]? = y[j]?) : retain n x = retain n y := by
  apply List.ext_getElem?
  intro i
  rw [retain,retain,List.getElem?_drop,List.getElem?_drop,← len]
  exact same _ (by omega)

theorem nextWindow_exact (careful : Careful rule) (run : Expands p h ts out) :
    nextWindow rule n h ts = retain n (h++out) := by
  obtain ⟨ordered,fits⟩ := draft_fits careful run
  have size : (fresh h (draft rule [] ts).1).length = (h++out).length := by
    simp [fresh,draft_length careful run]
  have start (j : Nat) (small : j < (h++out).length)
      (free : ∀ c ∈ (draft rule [] ts).2.map (Patch.shift h.length), ¬c.Covers j) :=
    draft_open careful run (buf := fresh h (draft rule [] ts).1)
      (fun i lt => by rw [fresh,List.getElem?_append_left lt])
      (fun i b cell => by
        rw [fresh,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
          List.getElem?_map,cell]
        rfl) small free
  unfold nextWindow
  dsimp only
  refine retain_same (by rw [settle_length,size]) fun j near => ?_
  rw [settle_length] at near
  exact settle_need _ size ordered fits start (decide_eq_true near)

/-- The last window of the bytes in front is enough for the next one. -/
theorem nextWindow_retain (careful : Careful rule) (le : p.window ≤ n)
    (run : Expands p h ts out) : nextWindow rule n (retain n h) ts = retain n (h++out) := by
  rw [nextWindow_exact careful (expands_retain le run),retain_append]

/-- The windows in front of all segments, one after another. -/
def fronts (rule : List Cell → Nat → Nat → Bool) (n : Nat) : Bytes → List (List Token) → List Bytes
  | _, [] => []
  | w, ts::tss => w :: fronts rule n (nextWindow rule n w ts) tss

/-- **Only the last windows in order.** The windows pass from segment to segment, and each
    step runs only the copies that the next window depends on. Then every segment finishes
    with the window in front of it, without any other segment. -/
theorem finish_fronts (careful : Careful rule) (le : p.window ≤ n)
    (run : Expands p h tss.flatten out) :
    out = (List.zipWith (finish rule) (fronts rule n (retain n h) tss) tss).flatten := by
  induction tss generalizing h out with
  | nil => rwa [List.flatten_nil,expands_nil] at run
  | cons ts tss ih =>
    rw [List.flatten_cons,← replay_iff,replay_append] at run
    obtain ⟨a,b,first,rest,rfl⟩ := run
    rw [replay_iff] at first rest
    rw [fronts,List.zipWith_cons_cons,List.flatten_cons,finish_retain careful le first,
      nextWindow_retain careful le first,← ih rest]

/-- Six copies of four bytes that repeat the bytes in front of the segment. The last four
    bytes depend on every copy, so all of them stay in the serial chain. -/
theorem need_everything : (need (fun j => decide (28 ≤ j+4))
    ((draft touches [] (List.replicate 6 (.copy 4 4))).2.map (Patch.shift 4))).2.1 = [] := by
  decide +kernel

end RCompress.LZ.Deferred
