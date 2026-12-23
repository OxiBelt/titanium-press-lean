import RCompress.Algorithms.PiecePlanes
import RCompress.Formats.Zstd.Parallel.Offsets
import RCompress.Formats.Zstd.Sequences

/-!
Groups of Zstandard blocks that are executed without the groups in front of them.

After entropy decoding a block is a pool of literals and a list of sequences. A worker
turns the blocks of its group into literal runs and copies whose distances are origins.
The group adds a constant amount of data to a scan: its effect on the three offsets and
its length. The scan gives every group its place. From its place alone a group resolves
its distances and checks them. Then it is executed against the shared output.

`assemble_perform` states that this is the serial execution for every division into
groups, every scan and every choice of frontiers. Rejected inputs are part of the
statement.
-/
namespace RCompress.Zstd.Parallel
open LZ LZ.Shared TreeScan

variable {c : Context} {r s t : Repeats} {h pool out : Bytes} {k : Nat} {qs : List Sequence}

/-- A block after entropy decoding. A raw or an RLE block has literals only. -/
structure Body where
  pool : Bytes
  seqs : List Sequence := []
  deriving Repr, DecidableEq

/-- What the format asks of a block without its position and its offsets. -/
def Body.Fits (limit : Nat) (b : Body) : Prop :=
  (∀ q ∈ b.seqs, sized q) ∧ (b.seqs.map Sequence.literals).sum ≤ b.pool.length ∧
    b.pool.length+(b.seqs.map Sequence.length).sum ≤ limit

instance (limit : Nat) (b : Body) : Decidable (b.Fits limit) := by
  unfold Body.Fits
  infer_instance

/-- Literal runs and copies of one block. A copy still carries its sequence. -/
def itemize (pool : Bytes) : List Sequence → List (Item Sequence)
  | [] => [.lits pool]
  | q::qs => .lits (pool.take q.literals)::.copy q q.length::itemize (pool.drop q.literals) qs

def Body.items (b : Body) : List (Item Sequence) := itemize b.pool b.seqs

/-! ## Offset values become distances -/

section Settle

variable {S δ ε : Type}

/-- Replace the offset values while a state runs along. -/
def settle (step : S → δ → Option (S × ε)) (s : S) :
    List (Item δ) → Option (List (Item ε) × S)
  | [] => some ([],s)
  | .lits xs::is => (settle step s is).map fun x => (.lits xs::x.1,x.2)
  | .copy d n::is => (step s d).bind fun y =>
      (settle step y.1 is).map fun x => (.copy y.2 n::x.1,x.2)

theorem settle_append (step : S → δ → Option (S × ε)) (s : S) (is js : List (Item δ)) :
    settle step s (is++js) = (settle step s is).bind fun x =>
      (settle step x.2 js).map fun y => (x.1++y.1,y.2) := by
  induction is generalizing s with
  | nil => simp [settle]
  | cons i is ih =>
    cases i with
    | lits xs =>
      simp only [List.cons_append,settle,ih]
      cases settle step s is with
      | none => rfl
      | some x =>
        simp only [Option.bind_some,Option.map_some]
        cases settle step x.2 js <;> rfl
    | copy d n =>
      simp only [List.cons_append,settle,ih]
      cases step s d with
      | none => rfl
      | some y =>
        simp only [Option.bind_some]
        cases settle step y.1 is with
        | none => rfl
        | some x =>
          simp only [Option.bind_some,Option.map_some]
          cases settle step x.2 js <;> rfl

theorem settle_span {step : S → δ → Option (S × ε)} {s u : S} {is : List (Item δ)}
    {js : List (Item ε)} (got : settle step s is = some (js,u)) : span js = span is := by
  induction is generalizing s js with
  | nil => cases got;rfl
  | cons i is ih =>
    cases i with
    | lits xs =>
      obtain ⟨x,later,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq
      rw [span_cons,span_cons,ih later]
      rfl
    | copy d n =>
      obtain ⟨y,_,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨x,later,eq⟩ := Option.map_eq_some_iff.mp more
      cases eq
      rw [span_cons,span_cons,ih later]
      rfl

end Settle

/-- The step of the serial decoder. -/
def actual (r : Repeats) (q : Sequence) : Option (Repeats × Nat) :=
  (resolve r q.literals q.offset).map fun s => (s,s.first)

/-- The step of a worker that does not know the offsets in front of its group. -/
def symbolic (e : Effect) (q : Sequence) : Option (Effect × Origin) :=
  (Fate.step e q.literals q.offset).map fun f => (f,f.first)

/-- Resolve all distances of a group. -/
def located (r : Repeats) (is : List (Item Origin)) : List (Item Nat) :=
  is.map (Item.map (Origin.value r))

theorem settle_from (e : Effect) (r : Repeats) (is : List (Item Sequence)) :
    ((e.apply r).bind fun s => settle actual s is) =
      (settle symbolic e is).bind fun x =>
        (x.2.apply r).map fun t => (located r x.1,t) := by
  have front (i : Item Origin) (o : Option (List (Item Origin) × Effect)) :
      ((o.map fun x => (i::x.1,x.2)).bind fun x =>
        (x.2.apply r).map fun t => (located r x.1,t)) =
      (o.bind fun x => (x.2.apply r).map fun t => (located r x.1,t)).map
        fun x => (i.map (Origin.value r)::x.1,x.2) := by
    cases o with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_some]
      cases x.2.apply r <;> rfl
  induction is generalizing e with
  | nil => simp only [settle,Option.bind_some,located,List.map_nil];cases e.apply r <;> rfl
  | cons i is ih =>
    cases i with
    | lits xs =>
      simp only [settle]
      rw [front,← ih e]
      cases e.apply r <;> rfl
    | copy q n =>
      have law := Fate.step_act e q.literals q.offset r
      simp only [settle,actual,symbolic]
      cases one : Fate.step e q.literals q.offset with
      | none =>
        rw [one] at law
        cases first : e.apply r with
        | none => rfl
        | some s =>
          rw [first] at law
          change none = resolve s q.literals q.offset at law
          simp [← law]
      | some f =>
        rw [one] at law
        change f.apply r = _ at law
        have rest := ih f
        simp only [Option.map_some,Option.bind_some]
        rw [front,← rest]
        cases first : e.apply r with
        | none =>
          rw [first] at law
          simp only [Option.bind_none] at law
          simp [law]
        | some s =>
          rw [first,Option.bind_some] at law
          simp only [Option.bind_some,← law]
          cases last : f.apply r with
          | none => rfl
          | some u =>
            obtain ⟨_,rfl⟩ := Effect.apply_iff.mp last
            rfl

/-- **Symbolic sequences resolve to the serial ones.** A worker reads the sequences of its
    group with unknown offsets. The true offsets turn the result into the serial distances
    and the serial offsets behind the group. One side fails exactly when the other does. -/
theorem settle_symbolic (r : Repeats) (is : List (Item Sequence)) :
    settle actual r is = (settle symbolic .unit is).bind fun x =>
      (x.2.apply r).map fun t => (located r x.1,t) := by
  have := settle_from .unit r is
  rwa [Effect.apply_unit,Option.bind_some] at this

/-! ## Checks that need the position only -/

/-- Every distance is allowed at its position and stays inside the output or the
    dictionary. `pos` counts the bytes of the frame in front of the first item. -/
def Reaches (c : Context) : Nat → List (Item Nat) → Prop
  | _, [] => True
  | pos, .lits xs::is => Reaches c (pos+xs.length) is
  | pos, .copy d n::is =>
    (c.allowed pos d ∧ 0 < d ∧ d ≤ c.dictionary.length+pos) ∧ Reaches c (pos+n) is

instance decideReaches (c : Context) : (pos : Nat) → (is : List (Item Nat)) →
    Decidable (Reaches c pos is)
  | _, [] => .isTrue trivial
  | pos, .lits xs::is => decideReaches c (pos+xs.length) is
  | pos, .copy d n::is => by
    have := decideReaches c (pos+n) is
    unfold Reaches
    infer_instance

theorem reaches_append (c : Context) (pos : Nat) (is js : List (Item Nat)) :
    Reaches c pos (is++js) ↔ Reaches c pos is ∧ Reaches c (pos+span is) js := by
  induction is generalizing pos with
  | nil => simp [Reaches]
  | cons i is ih =>
    cases i <;> simp only [List.cons_append,Reaches,ih,span_cons,Item.size,Nat.add_assoc,and_assoc]

theorem Reaches.within {pos : Nat} {is : List (Item Nat)} (ok : Reaches c pos is) :
    Within (c.dictionary.length+pos) is := by
  induction is generalizing pos with
  | nil => trivial
  | cons i is ih =>
    cases i with
    | lits xs => simpa only [Within,Nat.add_assoc] using ih ok
    | copy d n => exact ⟨ok.1.2,by simpa only [Nat.add_assoc] using ih ok.2⟩

/-! ## Serial execution of opened blocks -/

/-- Everything that decides about a list of items when offsets and position are known. -/
def finish (c : Context) (h : Bytes) (x : Option (List (Item Nat) × Repeats)) :
    Option (Bytes × Repeats) :=
  x.bind fun x => if Reaches c h.length x.1 then some (serial (c.dictionary++h) x.1,x.2) else none

theorem finish_join (c : Context) (h : Bytes) (is : List (Item Nat)) (ok : Reaches c h.length is)
    (rest : Option (List (Item Nat) × Repeats)) :
    finish c h (rest.map fun x => (is++x.1,x.2)) =
      (finish c (h++serial (c.dictionary++h) is) rest).map
        fun x => (serial (c.dictionary++h) is++x.1,x.2) := by
  cases rest with
  | none => rfl
  | some x =>
    have len : (serial (c.dictionary++h) is).length = span is :=
      serial_length (by simpa using ok.within)
    simp only [finish,Option.map_some,Option.bind_some,reaches_append,ok,true_and,
      List.length_append,len]
    split
    · rw [serial_append,Option.map_some,List.append_assoc]
    · rfl

/-- A copy of the serial decoder is a copy from the shared output. -/
theorem serial_copy (h front : Bytes) {d n : Nat} (pos : 0 < d) (le : d ≤ h.length+front.length) :
    serial h [.lits front,.copy d n] = front++periodic (h++front) d n := by
  have at_ : d ≤ (h++front).length := by rwa [List.length_append]
  simp only [serial,solo,List.nil_append,List.map_id,List.append_nil]
  rw [draw_pull h front n le,Provenance.pull_scalar _ n pos at_,periodic_eq_scalar pos at_]

/-- **One block.** The format rules split into three parts. The first needs the block
    alone, the second the offsets in front of it and the third its position. -/
theorem execute_finish (c : Context) (r : Repeats) (h pool : Bytes) (k : Nat)
    (qs : List Sequence) : execute c r h pool k qs =
      if Body.Fits k ⟨pool,qs⟩ then finish c h (settle actual r (itemize pool qs)) else none := by
  induction qs generalizing r h pool k with
  | nil =>
    simp [execute,Body.Fits,itemize,settle,finish,Reaches,serial,solo]
  | cons q qs ih =>
    rw [execute]
    simp only [itemize,settle,actual]
    cases next : resolve r q.literals q.offset with
    | none => simp [finish]
    | some s =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,Option.map_map]
      by_cases room : q.literals ≤ pool.length
      · have len : (pool.take q.literals).length = q.literals := by
          rw [List.length_take];omega
        by_cases reach : c.allowed (h.length+q.literals) s.first ∧ 0 < s.first ∧
            s.first ≤ c.dictionary.length+(h.length+q.literals)
        · have parts := finish_join c h [.lits (pool.take q.literals),.copy s.first q.length]
            (by simp only [Reaches,len,and_true];exact reach)
            (settle actual s (itemize (pool.drop q.literals) qs))
          have copy := serial_copy (c.dictionary++h) (pool.take q.literals) (n := q.length)
            reach.2.1 (by rw [List.length_append,len,Nat.add_assoc];exact reach.2.2)
          rw [copy] at parts
          have both : (settle actual s (itemize (pool.drop q.literals) qs)).map
              ((fun x => (Item.lits (pool.take q.literals)::x.1,x.2)) ∘
                fun x => (Item.copy s.first q.length::x.1,x.2)) =
              (settle actual s (itemize (pool.drop q.literals) qs)).map fun x =>
                ([.lits (pool.take q.literals),.copy s.first q.length]++x.1,x.2) := rfl
          rw [both,parts,ih]
          have total : (c.dictionary++h++pool.take q.literals).length =
              c.dictionary.length+(h.length+q.literals) := by
            simp only [List.length_append,len,Nat.add_assoc]
          rw [total]
          simp only [len,reach,true_and]
          simp only [List.append_assoc]
          by_cases one : sized q ∧ q.literals+q.length ≤ k
          · rw [ite_eq_left one]
            by_cases rest : Body.Fits (k-(q.literals+q.length)) ⟨pool.drop q.literals,qs⟩
            · have all : Body.Fits k ⟨pool,q::qs⟩ := by
                obtain ⟨a,b,d⟩ := rest
                simp only [List.length_drop] at b d
                refine ⟨by simpa using ⟨one.1,a⟩,?_,?_⟩ <;>
                  simp only [List.map_cons,List.sum_cons] <;> omega
              rw [ite_eq_left rest,ite_eq_left all]
              cases finish c (h++(pool.take q.literals++periodic (c.dictionary++
                (h++pool.take q.literals)) s.first q.length))
                (settle actual s (itemize (pool.drop q.literals) qs)) <;> simp
            · have no : ¬Body.Fits k ⟨pool,q::qs⟩ := by
                rintro ⟨a,b,d⟩
                simp only [List.map_cons,List.sum_cons,List.forall_mem_cons] at a b d
                refine rest ⟨a.2,?_,?_⟩ <;> simp only [List.length_drop] <;> omega
              rw [ite_eq_right rest,ite_eq_right no]
              rfl
          · have no : ¬Body.Fits k ⟨pool,q::qs⟩ := by
              rintro ⟨a,b,d⟩
              simp only [List.map_cons,List.sum_cons,List.forall_mem_cons] at a b d
              exact one ⟨a.1,by omega⟩
            rw [ite_eq_right one,ite_eq_right no]
        · have total : (c.dictionary++h++pool.take q.literals).length =
              c.dictionary.length+(h.length+q.literals) := by
            simp only [List.length_append,len,Nat.add_assoc]
          rw [ite_eq_right (by rw [total];exact fun x => reach ⟨x.2.2.1,x.2.2.2.1,x.2.2.2.2.1⟩)]
          split
          · cases settle actual s (itemize (pool.drop q.literals) qs) with
            | none => rfl
            | some x =>
              simp only [Option.map_some,Function.comp,finish,Option.bind_some,Reaches,len]
              rw [ite_eq_right fun x => reach x.1]
          · rfl
      · have short : ¬(pool.take q.literals).length = q.literals := by
          rw [List.length_take];omega
        have no : ¬Body.Fits k ⟨pool,q::qs⟩ := by
          rintro ⟨_,b,_⟩
          simp only [List.map_cons,List.sum_cons] at b
          omega
        rw [ite_eq_right no,ite_eq_right fun x => short x.2.1]

/-- Serial execution of opened blocks. -/
def perform (c : Context) (limit : Nat) (r : Repeats) (h : Bytes) :
    List Body → Option (Bytes × Repeats)
  | [] => some ([],r)
  | b::bs => (execute c r h b.pool limit b.seqs).bind fun x =>
      (perform c limit x.2 (h++x.1) bs).map fun y => (x.1++y.1,y.2)

theorem perform_append (c : Context) (limit : Nat) (r : Repeats) (h : Bytes)
    (as bs : List Body) : perform c limit r h (as++bs) = (perform c limit r h as).bind fun x =>
      (perform c limit x.2 (h++x.1) bs).map fun y => (x.1++y.1,y.2) := by
  induction as generalizing r h with
  | nil => simp [perform]
  | cons a as ih =>
    rw [List.cons_append,perform,perform]
    cases execute c r h a.pool limit a.seqs with
    | none => rfl
    | some x =>
      simp only [Option.bind_some,ih]
      cases perform c limit x.2 (h++x.1) as with
      | none => rfl
      | some y =>
        simp only [Option.bind_some,Option.map_some,List.append_assoc]
        cases perform c limit y.2 (h++(x.1++y.1)) bs <;> simp

/-- The same three parts for a list of blocks. -/
theorem perform_finish (c : Context) (limit : Nat) (r : Repeats) (h : Bytes) (bs : List Body) :
    perform c limit r h bs = if ∀ b ∈ bs, b.Fits limit then
      finish c h (settle actual r (bs.flatMap Body.items)) else none := by
  induction bs generalizing r h with
  | nil => simp [perform,settle,finish,Reaches]
  | cons b bs ih =>
    rw [perform,execute_finish,List.flatMap_cons,settle_append]
    by_cases one : b.Fits limit
    · rw [ite_eq_left (show Body.Fits limit ⟨b.pool,b.seqs⟩ from one)]
      change (finish c h (settle actual r b.items)).bind _ = _
      cases settle actual r b.items with
      | none => simp [finish]
      | some x =>
        by_cases reach : Reaches c h.length x.1
        · have parts := finish_join c h x.1 reach (settle actual x.2 (bs.flatMap Body.items))
          simp only [Option.bind_some]
          rw [parts]
          have now : finish c h (some x) = some (serial (c.dictionary++h) x.1,x.2) := by
            simp [finish,reach]
          rw [now,Option.bind_some,ih]
          by_cases rest : ∀ b ∈ bs, b.Fits limit
          · rw [ite_eq_left rest,ite_eq_left (List.forall_mem_cons.mpr ⟨one,rest⟩)]
          · rw [ite_eq_right rest,ite_eq_right fun all => rest (List.forall_mem_cons.mp all).2]
            rfl
        · have now : finish c h (some x) = none := by simp [finish,reach]
          rw [now]
          simp only [Option.bind_none,Option.bind_some]
          split
          · cases settle actual x.2 (bs.flatMap Body.items) with
            | none => rfl
            | some y =>
              simp only [finish,Option.map_some,Option.bind_some,reaches_append]
              rw [ite_eq_right fun ok => reach ok.1]
          · rfl
    · rw [ite_eq_right (show ¬Body.Fits limit ⟨b.pool,b.seqs⟩ from one),
        ite_eq_right fun all => one (List.forall_mem_cons.mp all).1]
      rfl

/-! ## A group on its own -/

/-- What a worker knows about its group before anything in front of it is known. -/
structure Draft where
  items : List (Item Origin)
  effect : Effect
  deriving Repr, DecidableEq

/-- The share of a group in the scan. Its size does not depend on the group. -/
structure Summary where
  effect : Effect
  length : Nat
  deriving Repr, DecidableEq

def Draft.summary (d : Draft) : Summary := ⟨d.effect,span d.items⟩

/-- A worker opens its group. The result depends on the group only. -/
def draft (limit : Nat) (bs : List Body) : Option Draft :=
  if ∀ b ∈ bs, b.Fits limit then
    (settle symbolic .unit (bs.flatMap Body.items)).map fun x => ⟨x.1,x.2⟩
  else none

/-- A block without sequences does not take part in the offsets. -/
theorem draft_plain {limit : Nat} {pool : Bytes} (le : pool.length ≤ limit) :
    draft limit [⟨pool,[]⟩] = some ⟨[.lits pool],.unit⟩ := by
  simp [draft,Body.Fits,Body.items,itemize,settle,le]

/-- The number of copies in a list of items. -/
def copies {δ : Type} (is : List (Item δ)) : Nat := is.countP fun i => i matches .copy ..

theorem settle_small {e f : Effect} {n : Nat} {is : List (Item Sequence)}
    {js : List (Item Origin)} (small : Fate.Small n e)
    (got : settle symbolic e is = some (js,f)) : Fate.Small (n+copies is) f := by
  induction is generalizing e js n with
  | nil => cases got;exact small
  | cons i is ih =>
    cases i with
    | lits xs =>
      obtain ⟨x,later,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq
      simpa [copies] using ih small later
    | copy q m =>
      obtain ⟨y,one,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨x,later,eq⟩ := Option.map_eq_some_iff.mp more
      cases eq
      obtain ⟨u,step,eq⟩ := Option.map_eq_some_iff.mp one
      cases eq
      have := ih (Fate.step_small small step) later
      rwa [show n+1+copies is = n+copies (.copy q m::is) by simp [copies];omega] at this

/-- The numbers in the effect of a group are at most the number of its sequences plus one. -/
theorem draft_small {limit : Nat} {bs : List Body} {d : Draft} (got : draft limit bs = some d) :
    Fate.Small (copies (bs.flatMap Body.items)) d.effect := by
  rw [draft] at got
  split at got
  · obtain ⟨x,run,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    simpa using settle_small Fate.small_unit run
  · contradiction

/-- **A group from its draft.** The offsets and the position in front of the group are all
    that it takes to accept or reject the group and to produce its bytes. -/
theorem perform_draft (c : Context) (limit : Nat) (r : Repeats) (h : Bytes) (bs : List Body) :
    perform c limit r h bs = (draft limit bs).bind fun d =>
      finish c h ((d.effect.apply r).map fun t => (located r d.items,t)) := by
  rw [perform_finish,draft]
  split
  · rw [settle_symbolic]
    cases settle symbolic .unit (bs.flatMap Body.items) <;> rfl
  · rfl

/-! ## Places of all groups -/

/-- The start of a group: the three offsets and the number of bytes in front of it. -/
structure Place where
  repeats : Repeats
  position : Nat
  deriving Repr, DecidableEq

namespace Summary

/-- The place behind a group. -/
def run (m : Option Summary) (x : Option Place) : Option Place :=
  m.bind fun a => x.bind fun p =>
    (a.effect.apply p.repeats).map fun r => ⟨r,p.position+a.length⟩

/-- Two neighbouring groups as one group. -/
def mul (a b : Option Summary) : Option Summary :=
  a.bind fun x => b.bind fun y =>
    (x.effect.compose y.effect).map fun e => ⟨e,x.length+y.length⟩

theorem run_mul (a b : Option Summary) (x : Option Place) :
    run (mul a b) x = run b (run a x) := by
  cases a with
  | none => cases b <;> rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      cases x with
      | none =>
        simp only [mul,run,Option.bind_some,Option.bind_none]
        cases a.effect.compose b.effect <;> rfl
      | some p =>
        have law := Effect.compose_apply a.effect b.effect p.repeats
        simp only [mul,run,Option.bind_some]
        cases one : a.effect.compose b.effect with
        | none =>
          rw [one] at law
          cases two : a.effect.apply p.repeats with
          | none => rfl
          | some r =>
            rw [two] at law
            change none = b.effect.apply r at law
            simp [← law]
        | some e =>
          rw [one] at law
          change e.apply p.repeats = _ at law
          simp only [Option.map_some,Option.bind_some,law]
          cases a.effect.apply p.repeats with
          | none => rfl
          | some r =>
            simp only [Option.bind_some,Option.map_some,Nat.add_assoc]

end Summary

/-- The places in front of all groups and behind the last one. -/
def places (x : Option Place) (ms : List (Option Summary)) : List (Option Place) × Option Place :=
  (states Summary.run x ms,final Summary.run x ms)

/-- Places from any tree over the groups. -/
def treePlaces (t : Bracket (Option Summary)) (x : Option Place) :
    List (Option Place) × Option Place :=
  (t.scan Summary.mul Summary.run x,Summary.run (t.fold Summary.mul) x)

/-- **Any scan gives the serial places:** a chain, a balanced tree or any other bracketing. -/
theorem tree_places (t : Bracket (Option Summary)) (x : Option Place) :
    treePlaces t x = places x t.leaves := by
  rw [treePlaces,places,scan_states Summary.run_mul,run_fold Summary.run_mul]

/-- Places from the balanced tree. -/
def balanced (x : Option Place) : List (Option Summary) → List (Option Place) × Option Place
  | [] => ([],x)
  | m::ms => treePlaces (balance m ms) x

theorem balanced_places (x : Option Place) (ms : List (Option Summary)) :
    balanced x ms = places x ms := by
  cases ms with
  | nil => rfl
  | cons m ms => rw [balanced,tree_places,balance_leaves]

/-! ## The decoder on opened blocks -/

/-- A group at its place: the distances, if they pass the checks. -/
def arrive (c : Context) (p : Option Place) (d : Draft) : Option (List (Item Nat)) :=
  p.bind fun p =>
    if Reaches c p.position (located p.repeats d.items) then some (located p.repeats d.items)
    else none

/-- All groups at their places. -/
def arriveAll (c : Context) : List (Option Place) → List Draft → Option (List (List (Item Nat)))
  | p::ps, d::ds => (arrive c p d).bind fun is => (arriveAll c ps ds).map (is::·)
  | _, _ => some []

/-- Draft every group on its own, scan the summaries, check every group at its place and
    execute the groups. Group i runs with the frontiers `f i`. The place behind the last
    group is part of the result, so the length is known before any byte is. -/
def assembleWith (exec : Bytes → List ((Nat → Nat) × List (Item Nat)) → Bytes)
    (scan : Option Place → List (Option Summary) → List (Option Place) × Option Place)
    (f : Nat → Nat → Nat) (c : Context) (limit : Nat) (r : Repeats) (h : Bytes)
    (groups : List (List Body)) : Option (Bytes × Place) := do
  let ds ← groups.mapM (draft limit)
  let found := scan (some ⟨r,h.length⟩) (ds.map fun d => some d.summary)
  let gs ← arriveAll c found.1 ds
  let last ← found.2
  return (exec (c.dictionary++h) (gs.zipIdx.map fun x => (f x.2,x.1)),last)

/-- Execution with bytes and absolute positions. -/
def assemble := assembleWith commit

theorem states_none (ms : List (Option Summary)) :
    ∀ p ∈ states Summary.run none ms, p = none := by
  induction ms with
  | nil => simp [states]
  | cons m ms ih =>
    have : Summary.run m none = none := by cases m <;> rfl
    rw [states,this]
    exact List.forall_mem_cons.mpr ⟨rfl,ih⟩

theorem final_none (ms : List (Option Summary)) : final Summary.run none ms = none := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have : Summary.run m none = none := by cases m <;> rfl
    rw [final,List.foldl_cons,this]
    exact ih

/-- The groups behind the scan, without frontiers. -/
def joined (c : Context) (x : Option Place) (h : Bytes) (ds : List Draft) :
    Option (Bytes × Place) :=
  (arriveAll c (states Summary.run x (ds.map fun d => some d.summary)) ds).bind fun gs =>
    (final Summary.run x (ds.map fun d => some d.summary)).map fun p =>
      (serial (c.dictionary++h) gs.flatten,p)

theorem joined_cons (c : Context) (r : Repeats) (h : Bytes) (d : Draft) (ds : List Draft) :
    joined c (some ⟨r,h.length⟩) h (d::ds) =
      (finish c h ((d.effect.apply r).map fun t => (located r d.items,t))).bind fun x =>
        (joined c (some ⟨x.2,(h++x.1).length⟩) (h++x.1) ds).map fun y => (x.1++y.1,y.2) := by
  have shape : joined c (some ⟨r,h.length⟩) h (d::ds) =
      ((arrive c (some ⟨r,h.length⟩) d).bind fun is =>
        (arriveAll c (states Summary.run (Summary.run (some d.summary) (some ⟨r,h.length⟩))
          (ds.map fun d => some d.summary)) ds).map (is::·)).bind fun gs =>
        (final Summary.run (Summary.run (some d.summary) (some ⟨r,h.length⟩))
          (ds.map fun d => some d.summary)).map fun p =>
            (serial (c.dictionary++h) gs.flatten,p) := rfl
  rw [shape]
  have after : Summary.run (some d.summary) (some ⟨r,h.length⟩) =
      (d.effect.apply r).map fun t => ⟨t,h.length+span d.items⟩ := rfl
  rw [after]
  cases d.effect.apply r with
  | none =>
    simp only [Option.map_none,final_none,finish,Option.bind_none,Option.map_none]
    cases (arrive c (some ⟨r,h.length⟩) d).bind fun is => (arriveAll c
      (states Summary.run none (ds.map fun d => some d.summary)) ds).map (is::·) <;> rfl
  | some t =>
    simp only [Option.map_some,finish,Option.bind_some,arrive]
    split
    next ok =>
      have len : (serial (c.dictionary++h) (located r d.items)).length = span d.items := by
        rw [serial_length (by simpa using ok.within),located,span_map]
      simp only [Option.bind_some,joined,List.length_append,len]
      cases arriveAll c (states Summary.run (some ⟨t,h.length+span d.items⟩)
        (ds.map fun d => some d.summary)) ds with
      | none => rfl
      | some gs =>
        simp only [Option.map_some,Option.bind_some]
        cases final Summary.run (some ⟨t,h.length+span d.items⟩)
          (ds.map fun d => some d.summary) with
        | none => rfl
        | some p =>
          simp only [Option.map_some,List.flatten_cons,serial_append,List.append_assoc]
    next => rfl

/-- The place behind an output. -/
def Place.behind (h : Bytes) (x : Bytes × Repeats) : Bytes × Place :=
  (x.1,⟨x.2,h.length+x.1.length⟩)

theorem joined_perform (c : Context) (limit : Nat) (r : Repeats) (h : Bytes)
    (groups : List (List Body)) :
    ((groups.mapM (draft limit)).bind fun ds => joined c (some ⟨r,h.length⟩) h ds) =
      (perform c limit r h groups.flatten).map (Place.behind h) := by
  induction groups generalizing r h with
  | nil => simp [joined,arriveAll,states,final,perform,Place.behind]
  | cons g gs ih =>
    rw [List.flatten_cons,perform_append,perform_draft,List.mapM_cons]
    cases draft limit g with
    | none => rfl
    | some d =>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
      cases first : finish c h ((d.effect.apply r).map fun t => (located r d.items,t)) with
      | none =>
        cases gs.mapM (draft limit) with
        | none => rfl
        | some ds => simp only [Option.bind_some,joined_cons,first,Option.bind_none,Option.map_none]
      | some x =>
        have next := ih x.2 (h++x.1)
        have same : ((gs.mapM (draft limit)).bind fun ds => some (d::ds)).bind
            (fun ds => joined c (some ⟨r,h.length⟩) h ds) =
            ((gs.mapM (draft limit)).bind fun ds =>
              joined c (some ⟨x.2,(h++x.1).length⟩) (h++x.1) ds).map
                fun y => (x.1++y.1,y.2) := by
          cases gs.mapM (draft limit) with
          | none => rfl
          | some ds => simp only [Option.bind_some,joined_cons,first]
        rw [same,next,Option.bind_some]
        cases perform c limit x.2 (h++x.1) gs.flatten with
        | none => rfl
        | some y => simp [Place.behind,Nat.add_assoc]

/-- **Decoding in groups is serial decoding.** This holds for every division into groups,
    every scan that yields the serial places and all frontiers. A group that fails, a
    distance that is not allowed at its position and an offset that became zero reject the
    blocks on both sides. The scan also knows the length of the output. -/
theorem assemble_perform
    {scan : Option Place → List (Option Summary) → List (Option Place) × Option Place}
    (exactly : ∀ x ms, scan x ms = places x ms) (f : Nat → Nat → Nat) (c : Context)
    (limit : Nat) (r : Repeats) (h : Bytes) (groups : List (List Body)) :
    assemble scan f c limit r h groups =
      (perform c limit r h groups.flatten).map (Place.behind h) := by
  rw [← joined_perform,assemble,assembleWith]
  simp only [exactly,places,Option.bind_eq_bind,Option.pure_def]
  congr 1
  funext ds
  rw [joined]
  congr 1
  funext gs
  have same : (gs.zipIdx.map fun x => (f x.2,x.1)).flatMap (·.2) = gs.flatten := by
    rw [List.flatMap_def,List.map_map]
    exact congrArg List.flatten (List.zipIdx_map_fst 0 gs)
  rw [commit_serial,same]
  cases final Summary.run (some ⟨r,h.length⟩) (ds.map fun d => some d.summary) <;> rfl

/-! ## The same decoder on two planes -/

/-- An allowed distance is at most the window, or it reaches into the dictionary. -/
theorem Reaches.near {pos d n : Nat} {is : List (Item Nat)} (ok : Reaches c pos is)
    (mem : Item.copy d n ∈ is) : d ≤ c.window+c.dictionary.length := by
  induction is generalizing pos with
  | nil => contradiction
  | cons i is ih =>
    cases i with
    | lits xs => exact ih ok (by simpa using mem)
    | copy e m =>
      rcases List.mem_cons.mp mem with eq | later
      · cases eq
        obtain ⟨rule,_,far⟩ := ok.1
        unfold Context.allowed at rule
        split at rule <;> split at rule <;> omega
      · exact ih ok.2 later

theorem arrive_near {ps : List (Option Place)} {ds : List Draft} {gs : List (List (Item Nat))}
    (got : arriveAll c ps ds = some gs) :
    ∀ g ∈ gs, ∀ d n, Item.copy d n ∈ g → d ≤ c.window+c.dictionary.length := by
  induction ps generalizing ds gs with
  | nil => cases ds <;> (cases got;simp)
  | cons p ps ih =>
    cases ds with
    | nil => cases got;simp
    | cons d ds =>
      obtain ⟨is,here,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨js,later,eq⟩ := Option.map_eq_some_iff.mp more
      cases eq
      obtain ⟨q,_,passed⟩ := Option.bind_eq_some_iff.mp here
      split at passed
      next ok =>
        cases passed
        exact List.forall_mem_cons.mpr ⟨fun d n mem => ok.near mem,ih later⟩
      next => contradiction

/-- **The decoder on bytes and 16-bit numbers.** Windows and dictionaries of up to 254
    pieces together need no condition on the frontiers. -/
theorem planes_assemble (small : c.window+c.dictionary.length ≤ 254*65536)
    (scan : Option Place → List (Option Summary) → List (Option Place) × Option Place)
    (f : Nat → Nat → Nat) (limit : Nat) (r : Repeats) (h : Bytes) (groups : List (List Body)) :
    assembleWith (commitPlanes (c.window+c.dictionary.length)) scan f c limit r h groups =
      assemble scan f c limit r h groups := by
  simp only [assemble,assembleWith,Option.bind_eq_bind,Option.pure_def]
  congr 1
  funext ds
  cases got : arriveAll c (scan (some ⟨r,h.length⟩) (ds.map fun d => some d.summary)).1 ds with
  | none => rfl
  | some gs =>
    have near := arrive_near got
    simp only [Option.bind_some]
    rw [commitPlanes_serial small _ _ (fun g mem => ?_),commit_serial]
    obtain ⟨x,inside,rfl⟩ := List.mem_map.mp mem
    exact near x.1 (List.fst_mem_of_mem_zipIdx inside)

end RCompress.Zstd.Parallel
