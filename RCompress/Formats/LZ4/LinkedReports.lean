import RCompress.Formats.LZ4.BlockReports
import RCompress.Formats.LZ4.LinkedParts

/-!
Linked blocks that fail.

A serial decoder of linked blocks returns the bytes in front of an error. The
error can be one of the stored bytes, which a worker finds alone. It can also be
a copy that reaches in front of the stream, and this shows only when the history
is known. The first pair of the planes that names a missing position tells where
the serial decoder stops, because the first byte of such a copy already misses
its source.

So the report of a part follows from its planes and the window, for two planes
with a later start and for three planes without one. The fold over these reports
gives the bytes, the error and the limit of the serial decoder, as for
independent blocks.
-/
namespace RCompress.LZ4
open LZ LZ.Provenance

variable {E : Type} {p : Limits} {n k q limit : Nat} {far : E} {e : Option E} {h : Bytes}
  {ts us : List Token}

/-- The serial decoder on the tokens of a part. `e` is the error that ended the reading of
    the tokens. A copy that reaches in front of the stream ends the part with `far`. -/
def expand (p : Limits) (far : E) (e : Option E) (h : Bytes) : List Token → Report E
  | [] => ⟨[],e⟩
  | t::ts => match step? p h t with
    | none => ⟨[],some far⟩
    | some a => Report.append ⟨a,none⟩ (expand p far e (h++a) ts)

/-- Without an error the report is the decoded output. -/
theorem expand_decode {a : Bytes} :
    expand p far none h ts = ⟨a,none⟩ ↔ decode p h ts = some a := by
  induction ts generalizing h a with
  | nil => simp [expand,decode]
  | cons t ts ih =>
    rw [expand,decode]
    cases step? p h t with
    | none => simp
    | some b =>
      have next := @ih (h++b)
      dsimp only
      generalize expand p far none (h++b) ts = r at next ⊢
      obtain ⟨bytes,error⟩ := r
      simp only [Report.append,Report.mk.injEq,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at next ⊢
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨bytes,next.mp ⟨rfl,rfl⟩,rfl⟩
      · rintro ⟨c,run,rfl⟩
        obtain ⟨rfl,rfl⟩ := next.mpr run
        exact ⟨rfl,rfl⟩

/-- The report of two pieces of a part. The second one is behind the output of the first. -/
theorem expand_append : expand p far e h (ts++us) =
    (expand p far none h ts).append (expand p far e (h++(expand p far none h ts).bytes) us) := by
  induction ts generalizing h with
  | nil => simp [expand]
  | cons t ts ih =>
    rw [List.cons_append,expand,expand]
    cases step? p h t with
    | none => rfl
    | some a =>
      dsimp only
      rw [ih,append_assoc]
      simp [Report.append,List.append_assoc]

/-! ## The first missing position -/

/-- The symbol is known when all but the k oldest positions exist. -/
def here (k : Nat) : Sym n → Bool
  | .byte _ => true
  | .ref i => decide (k ≤ i)

/-- The symbolic replay has the report of the serial decoder. `own` are the known symbols and
    `pad` the missing ones in front of them. -/
theorem expand_symbols (w : Vector UInt8 n) {g : Bytes} {pad own s : List (Sym n)}
    (old : ∀ y ∈ pad, here k y = false) (new : ∀ y ∈ own, here k y = true)
    (one : pad = [] ∨ g = []) (run : replay p .byte (pad++own) ts = some s) :
    expand p far e (g++own.map (resolve w)) ts =
      ⟨(s.takeWhile (here k)).map (resolve w),if s.all (here k) then e else some far⟩ := by
  induction ts generalizing own s with
  | nil => cases run;rfl
  | cons t ts ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := replay_cons.mp run
    by_cases close : ∀ d l, t = .copy d l → d ≤ own.length
    · have own_ : emit p .byte own t = some a := by
        rw [← ha]
        cases t with
        | lit => rfl
        | copy d l =>
          have le := close d l rfl
          have le' : d ≤ (pad++own).length := by rw [List.length_append];omega
          simp only [emit,le,le',and_true,pull_front pad own l le]
      have clean : ∀ y ∈ a, here k y = true := by
        cases t with
        | lit c =>
          cases own_
          intro y mem
          rw [List.mem_singleton.mp mem]
          rfl
        | copy d l =>
          simp only [emit] at own_
          split at own_
          next => cases own_;exact fun y mem => new y (pull_mem mem)
          next => contradiction
      have real : step? p (g++own.map (resolve w)) t = some (a.map (resolve w)) := by
        have plain := emit_map (p := p) (lit := Sym.byte) (t := t) (resolve w) own
        rw [own_,show resolve w ∘ Sym.byte = (id : UInt8 → UInt8) from rfl,Option.map_some]
          at plain
        rw [← emit_step,← plain]
        cases t with
        | lit => rfl
        | copy d l =>
          have le : d ≤ (own.map (resolve w)).length := by
            rw [List.length_map]
            exact close d l rfl
          have le' : d ≤ (g++own.map (resolve w)).length := by rw [List.length_append];omega
          simp only [emit,le,le',and_true,pull_front g _ l le]
      have next := ih (own := own++a) (s := b)
        (fun y mem => (List.mem_append.mp mem).elim (new y) (clean y))
        (by rwa [List.append_assoc] at hb)
      rw [expand,real]
      dsimp only
      rw [List.append_assoc,← List.map_append,next,List.takeWhile_append_of_pos clean,
        List.all_append,List.all_eq_true.mpr clean]
      simp [Report.append]
    · simp only [Classical.not_forall,Nat.not_le] at close
      obtain ⟨d,l,rfl,far_⟩ := close
      simp only [emit] at ha
      split at ha
      next ok =>
        cases ha
        have len := ok.2.2
        rw [List.length_append] at len
        have none_ : g = [] := one.resolve_left fun nil => by
          rw [nil,List.length_nil] at len
          omega
        obtain ⟨m,rfl⟩ : ∃ m, l = m+1 := ⟨l-1,by have := ok.1.2.1;omega⟩
        have inside : pad.length+own.length-d < pad.length := by omega
        have at_ : (pad++own)[(pad++own).length-d]? = some pad[pad.length+own.length-d] := by
          rw [List.length_append,List.getElem?_append_left inside,
            List.getElem?_eq_getElem inside]
        have bad := old _ (List.getElem_mem inside)
        have real : step? p (g++own.map (resolve w)) (.copy d (m+1)) = none := by
          rw [none_,List.nil_append,step?]
          exact ite_eq_right fun fine => by
            have := fine.2.2
            rw [List.length_map] at this
            omega
        rw [expand,real,pull,at_]
        dsimp only
        simp [bad]
      next => contradiction

/-- **Where a linked part stops.** The worker sees legal tokens and the error behind them. Its
    symbolic replay always exists when the copies stay near. The first missing symbol is the
    first byte of the copy at which the serial decoder stops with `far`. -/
theorem symbol_report (near : Near n 0 ts) (legal : ∀ t ∈ ts, Legal p t) (far : E)
    (e : Option E) (h : Bytes) : ∃ s, trace p n ts = some s ∧ expand p far e h ts =
      ⟨(s.takeWhile (here (n-h.length))).map (resolve (frame n h)),
        if s.all (here (n-h.length)) then e else some far⟩ := by
  have size : (unknown n).toList.length = n := Vector.length_toList
  obtain ⟨s,run⟩ := Option.isSome_iff_exists.mp
    (near_replay (lit := Sym.byte) near legal (u := (unknown n).toList) (by omega))
  refine ⟨s,run,?_⟩
  let pad := (unknown n).toList.take (n-h.length)
  let own := (unknown n).toList.drop (n-h.length)
  have old : ∀ y ∈ pad, here (n-h.length) y = false := by
    intro y mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.length_take,size] at lt
    simp only [pad,unknown,List.getElem_take,Vector.getElem_toList,Vector.getElem_ofFn,here,
      decide_eq_false_iff_not]
    omega
  have new : ∀ y ∈ own, here (n-h.length) y = true := by
    intro y mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [own,unknown,List.getElem_drop,Vector.getElem_toList,Vector.getElem_ofFn,here,
      decide_eq_true_eq]
    omega
  have whole : (unknown n).toList = pad++own := (List.take_append_drop ..).symm
  rw [whole] at run
  -- The known symbols stand for the last n bytes of the history.
  have real : own.map (resolve (frame n h)) = h.drop (h.length-n) := by
    have all := congrArg (fun v => v.toList.drop (n-h.length)) (resolve_unknown (frame n h))
    simp only [Vector.toList_map,← List.map_drop] at all
    refine Eq.trans all ?_
    by_cases long : n ≤ h.length
    · rw [frame_long long,Nat.sub_eq_zero_of_le long,List.drop_zero,retain]
    · have short : h.length ≤ n := by omega
      rw [frame_short short,List.drop_append_of_le_length (by simp),List.drop_replicate,
        Nat.sub_self,List.replicate_zero,List.nil_append,Nat.sub_eq_zero_of_le short,
        List.drop_zero]
  have parts := expand_symbols (far := far) (e := e) (frame n h) (g := h.take (h.length-n))
    old new (by
      by_cases long : n ≤ h.length
      · exact .inl (by simp [pad,Nat.sub_eq_zero_of_le long])
      · exact .inr (by simp [show h.length-n = 0 by omega])) run
  rwa [real,List.take_append_drop] at parts

/-- A pair that does not name one of the k oldest positions. -/
def named (k : Nat) (x : UInt8 × UInt8) : Bool :=
  word x.1 x.2 < 256 || 256+k ≤ word x.1 x.2

/-- The report of a part from its planes. `w` is the window in front of the part, `k` counts
    its missing positions, and `e` is the error that the worker found. The pairs in front of
    the first one that names a missing position give the output. -/
def planesReport (w : Vector UInt8 n) (k : Nat) (far : E) (e : Option E) (c : Bytes × Bytes) :
    Report E :=
  ⟨((c.1.zip c.2).takeWhile (named k)).map fun x => find w x.1 x.2,
    if present k c then e else some far⟩

theorem planes_symbols (small : n ≤ 65280) (w : Vector UInt8 n) (k : Nat) (far : E)
    (e : Option E) (s : List (Sym n)) :
    planesReport w k far e (s.map Sym.low,s.map Sym.page) =
      ⟨(s.takeWhile (here k)).map (resolve w),if s.all (here k) then e else some far⟩ := by
  have same (x : Sym n) : named k (x.low,x.page) = here k x := by
    cases x with
    | byte b =>
      have := b.toNat_lt
      simp only [named,word_own,here,this,decide_true,Bool.true_or]
    | ref i =>
      simp only [named,word_page small,here]
      rw [decide_eq_false (by omega),Bool.false_or]
      exact decide_eq_decide.mpr (by omega)
  have pairs : (s.map Sym.low).zip (s.map Sym.page) = s.map fun x => (x.low,x.page) := by
    rw [List.zip_map']
  have all : present k (s.map Sym.low,s.map Sym.page) = s.all (here k) := by
    rw [present,zip_pages,List.all_map]
    exact List.all_congr rfl fun x => same x
  rw [planesReport,all,pairs,List.takeWhile_map,List.map_map]
  congr 1
  rw [show (named k ∘ fun x : Sym n => (x.low,x.page)) = here k from funext same]
  exact List.map_congr_left fun x _ => find_resolve small w x

/-- **The report from two planes.** With the window they give the bytes of the serial decoder, and
    `far` exactly when a pair names a missing position. -/
theorem part_report (small : n ≤ 65280) (near : Near n 0 ts) (legal : ∀ t ∈ ts, Legal p t)
    (far : E) (e : Option E) (h : Bytes) : ∃ c, pages p n ts = some c ∧
      expand p far e h ts = planesReport (frame n h) (n-h.length) far e c := by
  obtain ⟨s,run,same⟩ := symbol_report near legal far e h
  refine ⟨(s.map Sym.low,s.map Sym.page),?_,?_⟩
  · rw [pages,pages_follow,follow_nil,run,Option.map_some]
  · rw [planes_symbols small,same]

/-- The report of a part from the ranks in three planes. -/
def ranksReport (w : Vector UInt8 n) (k : Nat) (far : E) (e : Option E) (vs : List Nat) :
    Report E :=
  ⟨(vs.takeWhile (spare n k)).map (seek w),if vs.all (spare n k) then e else some far⟩

/-- **The report from three planes.** The window of the format has to fit, and no copy is too
    far. -/
theorem ranks_report (small : n ≤ 130816) (le : p.window ≤ n) (legal : ∀ t ∈ ts, Legal p t)
    (far : E) (e : Option E) (h : Bytes) : ∃ vs, ranks p n ts = some vs ∧
      expand p far e h ts = ranksReport (frame n h) (n-h.length) far e vs := by
  have near : Near n 0 ts := near_behind (by omega) legal
  obtain ⟨s,run,same⟩ := symbol_report near legal far e h
  refine ⟨s.map Sym.rank,by rw [ranks_trace small,run,Option.map_some],?_⟩
  have test (x : Sym n) : spare n (n-h.length) x.rank = here (n-h.length) x := by
    refine Bool.eq_iff_iff.mpr ((spare_rank _ x).trans ?_)
    cases x with
    | byte b => simp [here]
    | ref i => simp [here]
  rw [same,ranksReport,List.takeWhile_map,List.map_map,List.all_map,
    show (spare n (n-h.length) ∘ Sym.rank) = here (n-h.length) from funext test]
  congr 1
  exact List.map_congr_left fun x _ => (seek_rank _ x).symm

/-! ## Workers that stop at the limit -/

/-- A list of symbols of any kind. `good` tells that a symbol is not missing, and `f` gives its
    byte. Its first `limit + 1` symbols have the capped report of all of them. -/
theorem capped_codes {A : Type} (good : A → Bool) (f : A → UInt8) (far : E) (e : Option E)
    {xs : List A} (long : limit < xs.length) :
    (⟨((xs.take (limit+1)).takeWhile good).map f,
        if (xs.take (limit+1)).all good then none else some far⟩ : Report E) =
      Report.capped limit ⟨(xs.takeWhile good).map f,if xs.all good then e else some far⟩ := by
  have size : (xs.take (limit+1)).length = limit+1 := by rw [List.length_take];omega
  have split : xs = xs.take (limit+1)++xs.drop (limit+1) := (List.take_append_drop ..).symm
  generalize xs.take (limit+1) = front at size split ⊢
  generalize xs.drop (limit+1) = back at split
  subst split
  cases clean : front.all good with
  | true =>
    have all := List.all_eq_true.mp clean
    have own := List.takeWhile_append_of_pos (l₂ := []) all
    rw [List.append_nil,List.takeWhile_nil,List.append_nil] at own
    have over : limit < (front++back.takeWhile good).length := by rw [List.length_append];omega
    rw [own,List.takeWhile_append_of_pos all,ite_eq_left rfl,Report.capped]
    simp only [List.length_map,over,↓reduceIte,Report.mk.injEq,and_true]
    rw [List.map_append,← size,List.take_left' (List.length_map _)]
  | false =>
    have short : (front.takeWhile good).length ≠ front.length := fun eq => by
      have same := (List.takeWhile_prefix good).eq_of_length eq
      rw [← same,List.all_takeWhile] at clean
      contradiction
    have le := (List.takeWhile_prefix (l := front) good).length_le
    have under : ¬limit < (front.takeWhile good).length := by omega
    rw [List.takeWhile_append,ite_eq_right short,List.all_append,clean,Bool.false_and,
      Report.capped]
    simp only [List.length_map,under,↓reduceIte,Bool.false_eq_true]

/-- **The limit bounds the memory of a linked part.** A worker with three planes may stop behind
    `limit + 1` symbols. The report is the capped one, and by `settle_capped` it does the same
    work in a frame. -/
theorem ranks_capped (w : Vector UInt8 n) (k : Nat) (far : E) (e : Option E) {vs : List Nat}
    (long : limit < vs.length) : ranksReport w k far none (vs.take (limit+1)) =
      (ranksReport w k far e vs).capped limit :=
  capped_codes (spare n k) (seek w) far e long

theorem present_named (k : Nat) (c : Bytes × Bytes) :
    present k c = (c.1.zip c.2).all (named k) := by
  rw [present,← List.map_uncurry_zip_eq_zipWith,List.all_map]
  rfl

/-- The same for two planes. -/
theorem planes_capped (w : Vector UInt8 n) (k : Nat) (far : E) (e : Option E) {c : Bytes × Bytes}
    (long : limit < c.1.length) (same : c.2.length = c.1.length) :
    planesReport w k far none (c.1.take (limit+1),c.2.take (limit+1)) =
      (planesReport w k far e c).capped limit := by
  have run := capped_codes (named k) (fun x => find w x.1 x.2) far e (xs := c.1.zip c.2)
    (limit := limit) (by rw [List.length_zip];omega)
  rw [List.zip,List.take_zipWith] at run
  rw [planesReport,planesReport,present_named,present_named]
  exact run

/-! ## A frame of linked blocks -/

/-- A block as a list of tokens and the error behind them, if there is one. -/
abbrev BlockTokens (E : Type) := List Token × Option E

/-- What the serial decoder makes of one block. -/
def blockReport (p : Limits) (far : E) (h : Bytes) (b : BlockTokens E) : Report E :=
  expand p far b.2 h b.1

/-- A worker reads the tokens of its run up to the first error. -/
def gather : List (BlockTokens E) → BlockTokens E
  | [] => ([],none)
  | (ts,some e)::_ => (ts,some e)
  | (ts,none)::bs => (ts++(gather bs).1,(gather bs).2)

theorem expand_error (far x : E) (h : Bytes) :
    ∃ y, (expand p far (some x) h ts).error = some y := by
  induction ts generalizing h with
  | nil => exact ⟨x,rfl⟩
  | cons t ts ih =>
    rw [expand]
    cases step? p h t with
    | none => exact ⟨far,rfl⟩
    | some a => exact ih (h++a)

theorem gather_report (far : E) (h : Bytes) (run : List (BlockTokens E)) :
    blockReport p far h (gather run) = joined (reports (blockReport p far) h run) := by
  induction run generalizing h with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨ts,e⟩ := b
    have split : joined (reports (blockReport p far) h ((ts,e)::bs)) =
        (expand p far e h ts).append
          (joined (reports (blockReport p far) (h++(expand p far e h ts).bytes) bs)) := rfl
    rw [split]
    cases e with
    | none =>
      rw [← ih,gather,blockReport,expand_append]
      rfl
    | some e =>
      obtain ⟨x,eq⟩ := expand_error (p := p) (ts := ts) far e h
      simp [gather,blockReport,Report.append,eq]

/-- Bytes in front of the whole frame, such as a dictionary, are only a longer history. -/
theorem reports_behind {B : Type} (f : Bytes → B → Report E) (dict out : Bytes) (bs : List B) :
    reports (fun h => f (dict++h)) out bs = reports f (dict++out) bs := by
  induction bs generalizing out with
  | nil => rfl
  | cons b bs ih => rw [reports,reports,ih,List.append_assoc]

/-- The tokens of a run up to its first error are legal when those of its blocks are. -/
theorem gather_legal {run : List (BlockTokens E)} (legal : ∀ b ∈ run, ∀ t ∈ b.1, Legal p t) :
    ∀ t ∈ (gather run).1, Legal p t := by
  induction run with
  | nil => intro t mem;contradiction
  | cons b bs ih =>
    obtain ⟨ts,_ | e⟩ := b
    · intro t mem
      rcases List.mem_append.mp mem with here | later
      · exact legal _ List.mem_cons_self t here
      · exact ih (fun b mem => legal b (List.mem_cons_of_mem _ mem)) t later
    · exact legal _ List.mem_cons_self

/-- **Linked blocks with errors and a limit, for any method.** `f` makes the report of a run when
    the output in front of it is known, and it is right for legal tokens. The blocks are
    divided into runs in any way. The fold over the reports gives the bytes, the error and
    the limit of the serial decoder. `dict` are bytes in front of the frame that both sides
    know and that do not count as output. -/
theorem linked_reports (f : Bytes → BlockTokens E → Report E) (far : E)
    (exact_ : ∀ h b, (∀ t ∈ b.1, Legal p t) → f h b = blockReport p far h b) (limit : Nat)
    (dict : Bytes) (runs : List (List (BlockTokens E)))
    (legal : ∀ run ∈ runs, ∀ b ∈ run, ∀ t ∈ b.1, Legal p t) :
    settle limit (reports (fun h => f (dict++h)) [] (runs.map gather)) =
      serialFrom (fun h => blockReport p far (dict++h)) limit [] runs.flatten := by
  have same (h : Bytes) (runs : List (List (BlockTokens E)))
      (legal : ∀ run ∈ runs, ∀ b ∈ run, ∀ t ∈ b.1, Legal p t) :
      reports f h (runs.map gather) =
        reports (fun h run => joined (reports (blockReport p far) h run)) h runs := by
    induction runs generalizing h with
    | nil => rfl
    | cons run runs ih =>
      have one := exact_ h (gather run) (gather_legal (legal run List.mem_cons_self))
      rw [List.map_cons,reports,reports,one,gather_report,
        ih _ fun r mem => legal r (List.mem_cons_of_mem _ mem)]
  have front := reports_behind f dict [] (runs.map gather)
  have back := reports_behind
    (fun h run => joined (reports (blockReport p far) h run)) dict [] runs
  have inner (h : Bytes) (run : List (BlockTokens E)) :
      reports (fun h => blockReport p far (dict++h)) h run =
        reports (blockReport p far) (dict++h) run := reports_behind _ dict h run
  rw [front,same _ runs legal,← back,settle_reports,← serial_runs]
  congr 1
  funext h run
  rw [inner]

/-- The report of a run when the output `h` in front of it is known. The chain decodes the
    head. The planes of the body come from a worker that did not know `h`. -/
def runReport (p : Limits) (n : Nat) (far : E) (h : Bytes) (b : BlockTokens E) : Report E :=
  let x := expand p far none h (restart n b.1).1
  x.append (match pages p n (restart n b.1).2 with
    | some planes => planesReport (frame n (h++x.bytes)) (n-(h++x.bytes).length) far b.2 planes
    | none => ⟨[],some far⟩)

theorem run_report (small : n ≤ 65280) (far : E) (h : Bytes) (b : BlockTokens E)
    (legal : ∀ t ∈ b.1, Legal p t) : runReport p n far h b = blockReport p far h b := by
  obtain ⟨ts,e⟩ := b
  obtain ⟨whole,near,_⟩ := restart_first n ts
  have ok : ∀ t ∈ (restart n ts).2, Legal p t := fun t mem =>
    legal t (by rw [← whole];exact List.mem_append_right _ mem)
  obtain ⟨c,made,same⟩ := part_report small near ok far e
    (h++(expand p far none h (restart n ts).1).bytes)
  simp only [runReport,made,← same,blockReport]
  rw [← expand_append,whole]

/-- The report of a run from three planes. No token waits for the window. -/
def fullReport (p : Limits) (n : Nat) (far : E) (h : Bytes) (b : BlockTokens E) : Report E :=
  match ranks p n b.1 with
  | some vs => ranksReport (frame n h) (n-h.length) far b.2 vs
  | none => ⟨[],some far⟩

theorem full_report (small : n ≤ 130816) (le : p.window ≤ n) (far : E) (h : Bytes)
    (b : BlockTokens E) (legal : ∀ t ∈ b.1, Legal p t) :
    fullReport p n far h b = blockReport p far h b := by
  obtain ⟨vs,made,same⟩ := ranks_report small le legal far b.2 h
  rw [fullReport,made,blockReport,same]

/-- **Two planes with a later start.** Every worker reads its run up to the first error and
    starts behind the last copy that is too far. The chain turns the planes into reports. -/
theorem linked_two {size : Nat} (far : E) (limit : Nat) (dict : Bytes)
    (runs : List (List (BlockTokens E)))
    (legal : ∀ run ∈ runs, ∀ b ∈ run, ∀ t ∈ b.1, Legal (limits size) t) :
    settle limit
        (reports (fun h => runReport (limits size) positions far (dict++h)) [] (runs.map gather)) =
      serialFrom (fun h => blockReport (limits size) far (dict++h)) limit [] runs.flatten :=
  linked_reports _ far (run_report (Nat.le_refl _) far) limit dict runs legal

/-- **Three planes.** Every worker decodes its whole run, whatever the distances are, and no
    token waits for the window. The chain only resolves the last window of each run. -/
theorem linked_three {size : Nat} (far : E) (limit : Nat) (dict : Bytes)
    (runs : List (List (BlockTokens E)))
    (legal : ∀ run ∈ runs, ∀ b ∈ run, ∀ t ∈ b.1, Legal (limits size) t) :
    settle limit
        (reports (fun h => fullReport (limits size) 65535 far (dict++h)) [] (runs.map gather)) =
      serialFrom (fun h => blockReport (limits size) far (dict++h)) limit [] runs.flatten :=
  linked_reports _ far (full_report (n := 65535) (by decide) (Nat.le_refl _) far) limit dict runs
    legal

/-- The report of a run whose worker stops behind `limit + 1` symbols. It cannot tell the error
    of a longer run. -/
def shortReport (p : Limits) (n limit : Nat) (far : E) (h : Bytes) (b : BlockTokens E) :
    Report E :=
  match ranks p n b.1 with
  | some vs => ranksReport (frame n h) (n-h.length) far (if limit < vs.length then none else b.2)
      (vs.take (limit+1))
  | none => ⟨[],some far⟩

theorem short_report (p : Limits) (n limit : Nat) (far : E) (h : Bytes) (b : BlockTokens E) :
    shortReport p n limit far h b = (fullReport p n far h b).capped limit := by
  rw [shortReport,fullReport]
  cases ranks p n b.1 with
  | none => rfl
  | some vs =>
    dsimp only
    by_cases long : limit < vs.length
    · rw [ite_eq_left long,ranks_capped _ _ _ b.2 long]
    · have le := (List.takeWhile_prefix (l := vs) (spare n (n-h.length))).length_le
      rw [ite_eq_right long,List.take_of_length_le (by omega),Report.capped,ite_eq_right (by
        rw [ranksReport,List.length_map]
        omega)]

/-- **One frame of linked blocks in bounded memory.** The workers decode runs of blocks without
    their history and stop behind `limit + 1` symbols. A chain takes the runs in order, turns
    the symbols into bytes with the output in front of them and ends at the first error or
    at the limit. It returns the bytes and the stop of the serial decoder. -/
theorem linked_bounded {size : Nat} (far : E) (limit : Nat) (dict : Bytes)
    (runs : List (List (BlockTokens E)))
    (legal : ∀ run ∈ runs, ∀ b ∈ run, ∀ t ∈ b.1, Legal (limits size) t) :
    serialFrom (fun h => shortReport (limits size) 65535 limit far (dict++h)) limit []
        (runs.map gather) =
      serialFrom (fun h => blockReport (limits size) far (dict++h)) limit [] runs.flatten := by
  rw [← linked_three far limit dict runs legal,settle_reports,
    ← serial_capped (fun h => fullReport (limits size) 65535 far (dict++h)) (Nat.zero_le _)]
  congr 1
  funext h b
  exact short_report ..

end RCompress.LZ4
