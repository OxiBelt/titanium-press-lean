import RCompress.Algorithms.SymbolPlanes
import RCompress.Core.TreeScan

/-!
Chunks of one token stream as maps between windows.

The last n symbols of a symbolic chunk say where every byte of the next window
comes from. They form a map from the window in front of the chunk to the window
behind it. Two maps combine into one map of the same size before any window is
known. The windows in front of all chunks therefore follow from any prefix scan,
and every chunk is resolved on its own. The result is the serial expansion, and
it is rejected exactly when the serial expansion is.

A map without a reference is constant. The chain of windows can be cut there.
-/
namespace RCompress.LZ.Provenance
open TreeScan

variable {p : Limits} {n : Nat} {ts us : List Token} {tss : List (List Token)} {h out : Bytes}
  {s : List (Sym n)}

/-- Position i of the next window is a byte or a position of the previous window. -/
abbrev Tail (n : Nat) := Vector (Sym n) n

/-- Replace a reference by the symbol that an earlier tail holds there. -/
def through (a : Tail n) : Sym n → Sym n
  | .byte b => .byte b
  | .ref i => a[i]

/-- The combined map: `a` first, then `b`. -/
def compose (a b : Tail n) : Tail n := b.map (through a)

/-- The window behind a chunk from the window in front of it. -/
def carry (a : Tail n) (w : Vector UInt8 n) : Vector UInt8 n := a.map (resolve w)

/-- The last n symbols of the unknown window followed by the chunk. -/
def tailOf (s : List (Sym n)) : Tail n := slide (unknown n) s

/-! ## Laws -/

theorem resolve_through (a : Tail n) (w : Vector UInt8 n) (x : Sym n) :
    resolve w (through a x) = resolve (carry a w) x := by
  cases x <;> simp [through,resolve,carry]

theorem through_through (a b : Tail n) (x : Sym n) :
    through a (through b x) = through (compose a b) x := by
  cases x <;> simp [through,compose]

/-- Combined maps act like the two maps in turn. -/
theorem carry_compose (a b : Tail n) (w : Vector UInt8 n) :
    carry (compose a b) w = carry b (carry a w) := by
  simp only [carry,compose,Vector.map_map]
  apply Vector.map_congr_left
  intro x _
  exact resolve_through a w x

theorem compose_assoc (a b c : Tail n) :
    compose (compose a b) c = compose a (compose b c) := by
  simp only [compose,Vector.map_map]
  apply Vector.map_congr_left
  intro x _
  exact (through_through a b x).symm

theorem map_unknown (a : Tail n) : (unknown n).map (through a) = a := by
  ext i hi
  simp [unknown,through]

@[simp] theorem compose_unknown (a : Tail n) : compose a (unknown n) = a := map_unknown a

theorem through_unknown (x : Sym n) : through (unknown n) x = x := by
  cases x <;> simp [through,unknown]

@[simp] theorem unknown_compose (a : Tail n) : compose (unknown n) a = a := by
  ext i hi
  simp [compose,through_unknown]

@[simp] theorem carry_unknown (w : Vector UInt8 n) : carry (unknown n) w = w :=
  resolve_unknown w

/-! ## Token lists -/

/-- A chunk decoded alone and the same chunk decoded behind another one differ by
    the tail of the other one. -/
theorem trace_append (le : p.window ≤ n) {r : List (Sym n)} :
    trace p n (ts++us) = some r ↔ ∃ s t, trace p n ts = some s ∧ trace p n us = some t ∧
      r = s ++ t.map (through (tailOf s)) := by
  have behind (s : List (Sym n)) : replay p .byte ((unknown n).toList++s) us =
      (trace p n us).map (List.map (through (tailOf s))) := by
    rw [slide_split,replay_front _ _ (by simpa using le),trace]
    have same : (slide (unknown n) s).toList =
        (unknown n).toList.map (through (tailOf s)) := by
      rw [← Vector.toList_map,map_unknown,tailOf]
    rw [same]
    exact replay_map (lit := Sym.byte) (through (tailOf s)) _
  rw [trace,replay_append]
  simp only [behind,Option.map_eq_some_iff]
  constructor
  · rintro ⟨s,_,run,⟨t,rest,rfl⟩,rfl⟩
    exact ⟨s,t,run,rest,rfl⟩
  · rintro ⟨s,t,run,rest,rfl⟩
    exact ⟨s,_,run,⟨t,rest,rfl⟩,rfl⟩

/-- **The map of concatenated chunks is the composition of their maps.** -/
theorem tail_append (s t : List (Sym n)) :
    tailOf (s ++ t.map (through (tailOf s))) = compose (tailOf s) (tailOf t) := by
  rw [tailOf,slide_append]
  conv => lhs;arg 1;rw [← tailOf,← map_unknown (tailOf s)]
  rw [slide_map]
  rfl

/-- The map takes the true window in front of a chunk to the true window behind it. -/
theorem frame_carry (h : Bytes) (s : List (Sym n)) :
    frame n (h ++ s.map (resolve (frame n h))) = carry (tailOf s) (frame n h) := by
  rw [frame_append]
  conv => lhs;arg 1;rw [← resolve_unknown (frame n h)]
  rw [slide_map]
  rfl

/-! ## The same step on two byte planes -/

/-- The planes of a tail are the last n bytes of each plane, dummy window included. -/
theorem tail_planes (s : List (Sym n)) :
    (tailOf s).map Sym.low = slide (lowWindow n) (s.map Sym.low) ∧
      (tailOf s).map Sym.high = slide (highWindow n) (s.map Sym.high) := by
  rw [tailOf,← slide_map,← slide_map,low_unknown,high_unknown]
  exact ⟨rfl,rfl⟩

/-- The next window by table lookup. -/
theorem carry_planes (small : n ≤ 32768) (a : Tail n) (w : Vector UInt8 n) :
    carry a w = Vector.zipWith (look w) (a.map Sym.low) (a.map Sym.high) := by
  ext i hi
  simp [carry,look_resolve small]

/-! ## Constant maps -/

/-- No symbol of the tail refers to the unknown window. -/
def Clean (a : Tail n) : Prop := ∀ i : Fin n, ∃ b, a[i] = .byte b

/-- The map of a tail is constant exactly when the tail is clean. -/
theorem clean_iff {a : Tail n} : Clean a ↔ ∃ w, ∀ v, carry a v = w := by
  constructor
  · intro clean
    refine ⟨a.map Sym.low,fun v => ?_⟩
    ext i hi
    obtain ⟨b,eq⟩ := clean ⟨i,hi⟩
    simp only [Fin.getElem_fin] at eq
    simp [carry,eq,resolve,Sym.low]
  · rintro ⟨w,all⟩ i
    cases eq : a[i] with
    | byte b => exact ⟨b,rfl⟩
    | ref j =>
      have zero := congrArg (·[i]) ((all (Vector.replicate n 0)).trans
        (all (Vector.replicate n 1)).symm)
      simp only [Fin.getElem_fin] at eq
      simp [carry,eq,resolve] at zero

/-- The constant window is the low plane of a clean tail. -/
theorem clean_carry {a : Tail n} (clean : Clean a) (w : Vector UInt8 n) :
    carry a w = a.map Sym.low := by
  ext i hi
  obtain ⟨b,eq⟩ := clean ⟨i,hi⟩
  simp only [Fin.getElem_fin] at eq
  simp [carry,eq,resolve,Sym.low]

/-- A clean tail absorbs everything in front of it, and no other tail does. -/
theorem clean_absorbs {a : Tail n} : Clean a ↔ ∀ b : Tail n, compose b a = a := by
  constructor
  · intro clean b
    ext i hi
    obtain ⟨c,eq⟩ := clean ⟨i,hi⟩
    simp only [Fin.getElem_fin] at eq
    simp [compose,eq,through]
  · intro all i
    have eq := congrArg (·[i]) (all (Vector.replicate n (.byte 0)))
    cases at_ : a[i] with
    | byte b => exact ⟨b,rfl⟩
    | ref j =>
      simp only [Fin.getElem_fin] at at_
      simp [compose,at_,through] at eq

theorem clean_list {a : Tail n} : Clean a ↔ ∀ x ∈ a.toList, ∃ b, x = .byte b := by
  constructor
  · intro clean x mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [Vector.length_toList] at lt
    simpa using clean ⟨i,lt⟩
  · intro all i
    exact all _ (by simp)

/-- A tail is clean when the chunk has n symbols and its last n are bytes. -/
theorem clean_tail (s : List (Sym n)) :
    Clean (tailOf s) ↔ n ≤ s.length ∧ ∀ x ∈ s.drop (s.length-n), ∃ b, x = .byte b := by
  by_cases enough : n ≤ s.length
  · rw [clean_list,tailOf,slide_toList,List.drop_append,
      List.drop_eq_nil_of_le (by simpa using enough),Vector.length_toList,List.nil_append]
    simp [enough]
  · refine ⟨fun clean => ?_,fun ok => absurd ok.1 enough⟩
    obtain ⟨b,eq⟩ := clean ⟨0,by omega⟩
    have first : (tailOf s).toList[0]? = some (.ref ⟨s.length,by omega⟩) := by
      rw [tailOf,slide_toList,List.getElem?_drop,
        List.getElem?_append_left (by simp;omega),Vector.getElem?_toList]
      simp [unknown,show s.length < n by omega]
    rw [Vector.getElem?_toList,Vector.getElem?_eq_getElem (by omega)] at first
    simp only [Fin.getElem_fin] at eq
    rw [eq] at first
    cases Option.some.inj first

theorem frame_window (w : Vector UInt8 n) : frame n w.toList = w := by
  rw [← Vector.toList_inj,frame_long (by simp)]
  simp [retain]

/-- Behind a clean tail one plane is enough. The rest of the chunk is the output of
    the ordinary byte decoder that starts from the last n decoded bytes. -/
theorem trace_clean (le : p.window ≤ n) (run : trace p n ts = some s) (clean : Clean (tailOf s))
    {r : List (Sym n)} : trace p n (ts++us) = some r ↔
      ∃ a, decode p ((tailOf s).map Sym.low).toList us = some a ∧ r = s ++ a.map .byte := by
  have same (x : Sym n) :
      through (tailOf s) x = .byte (resolve ((tailOf s).map Sym.low) x) := by
    cases x with
    | byte b => rfl
    | ref i =>
      obtain ⟨b,eq⟩ := clean i
      simp only [Fin.getElem_fin] at eq
      simp [through,resolve,eq,Sym.low]
  have known (t : List (Sym n)) : (t.map (resolve ((tailOf s).map Sym.low))).map Sym.byte =
      t.map (through (tailOf s)) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => (same x).symm
  rw [trace_append le,decode_frame le (by simp),frame_window]
  simp only [run,Option.some.injEq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,t,rfl,rest,rfl⟩
    exact ⟨_,⟨t,rest,rfl⟩,by rw [known]⟩
  · rintro ⟨_,⟨t,rest,rfl⟩,rfl⟩
    exact ⟨s,t,rfl,rest,by rw [known]⟩

/-! ## Windows in front of all chunks -/

/-- The serial chain: every window follows from the window before it. -/
def windows (w : Vector UInt8 n) (as : List (Tail n)) : List (Vector UInt8 n) :=
  states carry w as

/-- **Any tree gives the serial windows.** -/
theorem tree_windows (t : Bracket (Tail n)) (w : Vector UInt8 n) :
    t.scan compose carry w = windows w t.leaves :=
  scan_states carry_compose t w

/-- **Any tree gives the map of the serial chain.** -/
theorem tree_fold (t : Bracket (Tail n)) :
    t.fold compose = t.leaves.foldl compose (unknown n) :=
  fold_leaves compose_assoc unknown_compose t

/-- Windows behind a clean chunk need nothing in front of it. -/
theorem windows_clean {a : Tail n} (clean : Clean a) (w : Vector UInt8 n)
    (as bs : List (Tail n)) :
    windows w (as++a::bs) = windows w (as++[a]) ++ windows (a.map Sym.low) bs := by
  rw [windows,show as++a::bs = (as++[a])++bs by simp,states_append]
  congr 2
  rw [final,List.foldl_append]
  exact clean_carry clean _

/-! ## Resolution -/

/-- No chunk refers to a position in front of the stream. `base` counts the output
    bytes in front of the first chunk. -/
def Admitted (n : Nat) : Nat → List (List (Sym n)) → Prop
  | _, [] => True
  | base, s::ss => Known (n-base) s ∧ Admitted n (base+s.length) ss

instance decideAdmitted : (base : Nat) → (ss : List (List (Sym n))) →
    Decidable (Admitted n base ss)
  | _, [] => .isTrue trivial
  | base, s::ss => by
    have := decideAdmitted (base+s.length) ss
    unfold Admitted
    infer_instance

/-- Resolve every chunk with its own window. No chunk reads another one. -/
def fill (ws : List (Vector UInt8 n)) (ss : List (List (Sym n))) : Bytes :=
  (List.zipWith (fun w s => s.map (resolve w)) ws ss).flatten

/-- **Parallel expansion is exact.** The chunks are decoded without history. The
    serial expansion of their concatenation exists exactly when every chunk
    decodes and none refers to a position in front of the stream. Its bytes are
    the chunks resolved with the chained windows. -/
theorem expands_chunks (le : p.window ≤ n) :
    Expands p h tss.flatten out ↔ ∃ ss, tss.map (trace p n) = ss.map some ∧
      Admitted n h.length ss ∧ out = fill (windows (frame n h) (ss.map tailOf)) ss := by
  induction tss generalizing h out with
  | nil =>
    simp only [List.flatten_nil,expands_nil,List.map_nil]
    constructor
    · rintro rfl
      exact ⟨[],rfl,trivial,rfl⟩
    · rintro ⟨ss,eq,_,rfl⟩
      rw [List.map_eq_nil_iff.mp eq.symm]
      rfl
  | cons ts tss ih =>
    have step (s : List (Sym n)) (ss : List (List (Sym n))) :
        fill (windows (frame n h) ((s::ss).map tailOf)) (s::ss) = s.map (resolve (frame n h)) ++
          fill (windows (frame n (h++s.map (resolve (frame n h)))) (ss.map tailOf)) ss := by
      rw [frame_carry]
      rfl
    rw [List.flatten_cons,← replay_iff,replay_append]
    simp only [replay_iff]
    constructor
    · rintro ⟨_,b,first,rest,rfl⟩
      obtain ⟨s,run,known,rfl⟩ := (expands_trace le).mp first
      obtain ⟨ss,runs,ok,rfl⟩ := ih.mp rest
      rw [List.length_append,List.length_map] at ok
      exact ⟨s::ss,by rw [List.map_cons,List.map_cons,run,runs],⟨known,ok⟩,(step s ss).symm⟩
    · rintro ⟨ss,runs,ok,rfl⟩
      cases ss with
      | nil => contradiction
      | cons s ss =>
        rw [List.map_cons,List.map_cons,List.cons.injEq] at runs
        refine ⟨_,_,(expands_trace le).mpr ⟨s,runs.1,ok.1,rfl⟩,ih.mpr ⟨ss,runs.2,?_,rfl⟩,
          step s ss⟩
        rw [List.length_append,List.length_map]
        exact ok.2

/-- The serial expansion exists exactly when the chunks pass their checks. -/
theorem exists_chunks (le : p.window ≤ n) :
    (∃ out, Expands p h tss.flatten out) ↔
      ∃ ss, tss.map (trace p n) = ss.map some ∧ Admitted n h.length ss := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨ss,runs,admitted,_⟩ := (expands_chunks le).mp ok
    exact ⟨ss,runs,admitted⟩
  · rintro ⟨ss,runs,admitted⟩
    exact ⟨_,(expands_chunks le).mpr ⟨ss,runs,admitted,rfl⟩⟩

/-! ## The decoder as one function -/

/-- Decode all chunks without history, check them, find their windows with `scan`
    and resolve them. -/
def assemble (scan : Vector UInt8 n → List (Tail n) → List (Vector UInt8 n)) (p : Limits)
    (h : Bytes) (tss : List (List Token)) : Option Bytes := do
  let ss ← tss.mapM (trace p n)
  if Admitted n h.length ss then
    return fill (scan (frame n h) (ss.map tailOf)) ss
  else none

/-- Windows from the balanced tree. -/
def treeScan (w : Vector UInt8 n) : List (Tail n) → List (Vector UInt8 n)
  | [] => []
  | a::as => (balance a as).scan compose carry w

theorem treeScan_windows (w : Vector UInt8 n) (as : List (Tail n)) :
    treeScan w as = windows w as := by
  cases as with
  | nil => rfl
  | cons a as => rw [treeScan,tree_windows,balance_leaves]

theorem mapM_some {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} :
    xs.mapM f = some ys ↔ xs.map f = ys.map some := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [List.mapM_cons]
      cases f x <;> cases xs.mapM f <;> simp
    | cons y ys =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,List.map_cons,List.cons.injEq,← ih]
      constructor
      · rintro ⟨_,first,_,rest,rfl,rfl⟩
        exact ⟨first,rest⟩
      · rintro ⟨first,rest⟩
        exact ⟨y,first,ys,rest,rfl,rfl⟩

/-- **The parallel decoder is the serial decoder.** This holds for every division
    into chunks, every history and every scan that yields the serial windows, and
    it includes the rejected inputs. -/
theorem assemble_decode {scan : Vector UInt8 n → List (Tail n) → List (Vector UInt8 n)}
    (exactly : ∀ w as, scan w as = windows w as) (le : p.window ≤ n) :
    assemble scan p h tss = decode p h tss.flatten := by
  apply Option.ext
  intro out
  rw [decode_iff,expands_chunks le,assemble]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,mapM_some,exactly]
  constructor
  · rintro ⟨ss,runs,result⟩
    split at result
    next ok => cases result;exact ⟨ss,runs,ok,rfl⟩
    next => contradiction
  · rintro ⟨ss,runs,ok,rfl⟩
    exact ⟨ss,runs,by rw [ite_eq_left ok];rfl⟩

end RCompress.LZ.Provenance
