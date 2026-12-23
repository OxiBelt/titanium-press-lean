import RCompress.Algorithms.NearCopies
import RCompress.Core.TreeScan
import RCompress.Formats.Deflate.TokenJobs

/-!
One LZ4 block parsed in segments.

The input of a block is cut into segments. Every worker parses its own segment
and may copy from the window in front of it. A parse is a list of sequences, each
a run of literals with the copy behind it, and a tail of literals. The format has
no place for a tail inside a block. The join puts it in front of the literals of
the next sequence, and a segment without a copy only makes the tail longer.

The join is the concatenation of the token lists. It is associative, so any tree
of joins gives the sequences that one serial pass writes, and the block expands
to the input. The end rules of the format follow from the last segment when it is
long enough, and from all segments otherwise.

How a worker finds its copies is not modeled, and nothing is said about speed.
-/
namespace RCompress.LZ4
open LZ LZ.Provenance

/-- A run of literals and the copy behind it. -/
structure Sequence where
  literals : Bytes
  distance : Nat
  length : Nat
  deriving Repr, DecidableEq

/-- What a worker finds in its segment. The tail lies behind the last copy. -/
structure Parse where
  sequences : List Sequence
  tail : Bytes
  deriving Repr, DecidableEq

def Sequence.tokens (s : Sequence) : List Token :=
  s.literals.map .lit++[.copy s.distance s.length]

def Parse.tokens (a : Parse) : List Token :=
  a.sequences.flatMap Sequence.tokens++a.tail.map .lit

/-- More literals in front of a sequence. Its copy stays as it is. -/
def Sequence.grow (front : Bytes) (s : Sequence) : Sequence :=
  ⟨front++s.literals,s.distance,s.length⟩

/-- Two consecutive segments as one. Only the first sequence of the second one changes. -/
def Parse.join (a b : Parse) : Parse :=
  match b.sequences with
  | [] => ⟨a.sequences,a.tail++b.tail⟩
  | s::ss => ⟨a.sequences++s.grow a.tail::ss,b.tail⟩

/-- The parse of no input. -/
def Parse.empty : Parse := ⟨[],[]⟩

variable {a b c : Parse} {as : List Parse} {p : Limits} {h x : Bytes}

/-! ## The join is a concatenation -/

theorem grow_tokens (front : Bytes) (s : Sequence) :
    (s.grow front).tokens = front.map .lit++s.tokens := by
  simp [Sequence.tokens,Sequence.grow]

/-- **The join of two parses has the tokens of both, in order.** -/
theorem join_tokens (a b : Parse) : (a.join b).tokens = a.tokens++b.tokens := by
  obtain ⟨_ | ⟨s,ss⟩,tail⟩ := b
  · simp [Parse.join,Parse.tokens]
  · simp [Parse.join,Parse.tokens,grow_tokens]

/-- Group a token list into sequences. -/
def collect : List Token → Parse
  | [] => .empty
  | .copy d l::ts => ⟨⟨[],d,l⟩::(collect ts).sequences,(collect ts).tail⟩
  | .lit b::ts => (⟨[],[b]⟩ : Parse).join (collect ts)

/-- Sequences are only another way to write a token list. -/
theorem collect_tokens (ts : List Token) : (collect ts).tokens = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | lit b =>
      rw [collect,join_tokens,ih]
      rfl
    | copy d l =>
      conv => rhs;rw [← ih]
      rfl

theorem tokens_collect (a : Parse) : collect a.tokens = a := by
  have literals (front : Bytes) (ts : List Token) :
      collect (front.map .lit++ts) = (⟨[],front⟩ : Parse).join (collect ts) := by
    induction front with
    | nil =>
      rw [List.map_nil,List.nil_append]
      generalize collect ts = rest
      obtain ⟨_ | ⟨s,ss⟩,tail⟩ := rest <;> simp [Parse.join,Sequence.grow]
    | cons b bs ih =>
      rw [List.map_cons,List.cons_append,collect,ih]
      generalize collect ts = rest
      obtain ⟨_ | ⟨s,ss⟩,tail⟩ := rest <;> simp [Parse.join,Sequence.grow]
  obtain ⟨sequences,tail⟩ := a
  induction sequences with
  | nil =>
    have all := literals tail []
    simpa [Parse.tokens,collect,Parse.empty,Parse.join] using all
  | cons s ss ih =>
    have split : (⟨s::ss,tail⟩ : Parse).tokens =
        s.literals.map .lit++(.copy s.distance s.length::(⟨ss,tail⟩ : Parse).tokens) := by
      simp [Parse.tokens,Sequence.tokens]
    rw [split,literals,collect,ih]
    simp [Parse.join,Sequence.grow]

/-- **There is one way to join.** The joined parse is the grouping of the concatenated
    tokens, so a serial encoder with the same tokens writes the same block. -/
theorem join_collect (a b : Parse) : a.join b = collect (a.tokens++b.tokens) := by
  rw [← join_tokens,tokens_collect]

theorem join_assoc (a b c : Parse) : (a.join b).join c = a.join (b.join c) := by
  rw [join_collect (a.join b),join_tokens,join_collect a (b.join c),join_tokens,
    List.append_assoc]

@[simp] theorem empty_join (a : Parse) : Parse.empty.join a = a := by
  rw [join_collect]
  exact tokens_collect a

@[simp] theorem join_empty (a : Parse) : a.join .empty = a := by
  rw [join_collect,show Parse.empty.tokens = [] from rfl,List.append_nil,tokens_collect]

/-- The parses of all segments as one. -/
def joinAll (as : List Parse) : Parse := as.foldl Parse.join .empty

/-- **Any tree of joins gives the same block.** -/
theorem tree_join (t : TreeScan.Bracket Parse) : t.fold Parse.join = joinAll t.leaves :=
  TreeScan.fold_leaves join_assoc empty_join t

theorem joinAll_tokens (as : List Parse) :
    (joinAll as).tokens = (as.map Parse.tokens).flatten := by
  have from_ (a : Parse) (as : List Parse) :
      (as.foldl Parse.join a).tokens = a.tokens++(as.map Parse.tokens).flatten := by
    induction as generalizing a with
    | nil => simp
    | cons b bs ih => rw [List.foldl_cons,ih,join_tokens,List.map_cons,List.flatten_cons,
        List.append_assoc]
  exact from_ .empty as

theorem joinAll_cons (a : Parse) (as : List Parse) : joinAll (a::as) = a.join (joinAll as) := by
  rw [join_collect,joinAll_tokens,← List.flatten_cons,← List.map_cons,← joinAll_tokens,
    tokens_collect]

theorem joinAll_snoc (as : List Parse) (a : Parse) :
    joinAll (as++[a]) = (joinAll as).join a := by
  rw [joinAll,List.foldl_append]
  rfl

/-- **The joined block expands to the input.** `Tokens` says that every worker parsed its
    own segment and saw only the last window of the input in front of it. -/
theorem join_expands (jobs : Deflate.Splice.Tokens p h (as.map Parse.tokens) x) :
    Expands p h (joinAll as).tokens x := by
  rw [joinAll_tokens]
  exact jobs.flatten

/-! ## One serial pass -/

/-- One pass over the segments. The pending literals wait for the next copy. -/
def pass (pending : Bytes) : List Parse → Parse
  | [] => ⟨[],pending⟩
  | a::as => match a.sequences with
    | [] => pass (pending++a.tail) as
    | s::ss =>
      let rest := pass a.tail as
      ⟨s.grow pending::ss++rest.sequences,rest.tail⟩

theorem pass_tokens (pending : Bytes) (as : List Parse) :
    (pass pending as).tokens = pending.map .lit++(as.map Parse.tokens).flatten := by
  induction as generalizing pending with
  | nil => simp [pass,Parse.tokens]
  | cons a as ih =>
    obtain ⟨_ | ⟨s,ss⟩,tail⟩ := a
    · rw [pass]
      dsimp only
      rw [ih]
      simp [Parse.tokens]
    · have rest := ih tail
      rw [pass]
      dsimp only
      simp only [Parse.tokens,List.map_cons,List.flatten_cons,List.cons_append,
        List.flatMap_cons,List.flatMap_append,grow_tokens,List.append_assoc] at rest ⊢
      rw [rest]

/-- **The joins write what one serial pass writes.** -/
theorem pass_join (as : List Parse) : pass [] as = joinAll as := by
  rw [← tokens_collect (pass [] as),pass_tokens,List.map_nil,List.nil_append,← joinAll_tokens,
    tokens_collect]

/-! ## The end of a block -/

/-- The end rules of the format. Behind every copy there are at least 5 bytes, so the last 5
    bytes are literals, and every copy starts at least 12 bytes in front of the end. -/
def Ends (ts : List Token) : Prop :=
  ∀ front d l back, ts = front++.copy d l::back → 5 ≤ span back ∧ 12 ≤ l+span back

theorem ends_literals (bs : Bytes) : Ends (bs.map .lit) := by
  intro front d l back eq
  have mem : Token.copy d l ∈ bs.map .lit := by rw [eq];simp
  obtain ⟨_,_,no⟩ := List.mem_map.mp mem
  contradiction

theorem ends_append {ts us : List Token} (first : Ends ts ∨ 12 ≤ span us) (last : Ends us) :
    Ends (ts++us) := by
  intro front d l back eq
  rcases List.append_eq_append_iff.mp eq with ⟨mid,rfl,split⟩ | ⟨mid,rfl,split⟩
  · exact last mid d l back split
  · cases mid with
    | nil => exact last [] d l back split.symm
    | cons t mid =>
      rw [List.cons_append,List.cons.injEq] at split
      obtain ⟨rfl,rfl⟩ := split
      rw [span_append]
      rcases first with ok | long
      · have := ok front d l mid rfl
        omega
      · omega

/-- The rules in the numbers of a parse. Its last copy and its tail decide. -/
theorem ends_iff (a : Parse) : Ends a.tokens ↔ ∀ s ∈ a.sequences.getLast?,
    5 ≤ a.tail.length ∧ 12 ≤ s.length+a.tail.length := by
  have size (bs : Bytes) : span (bs.map .lit) = bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons,span_cons,ih,Token.size,List.length_cons];omega
  obtain ⟨sequences,tail⟩ := a
  rcases List.eq_nil_or_concat sequences with rfl | ⟨ss,s,rfl⟩
  · simpa [Parse.tokens] using ends_literals tail
  · have split : (⟨ss++[s],tail⟩ : Parse).tokens = ss.flatMap Sequence.tokens++
        (s.literals.map .lit++.copy s.distance s.length::tail.map .lit) := by
      simp [Parse.tokens,Sequence.tokens]
    simp only [List.concat_eq_append,List.getLast?_append,List.getLast?_singleton,
      Option.some_or,Option.mem_some_iff,forall_eq']
    rw [split]
    constructor
    · intro ok
      have := ok (ss.flatMap Sequence.tokens++s.literals.map .lit) s.distance s.length
        (tail.map .lit) (by simp)
      rwa [size] at this
    · intro ok
      have own : Ends (.copy s.distance s.length::tail.map .lit) := by
        intro front d l back eq
        cases front with
        | nil =>
          rw [List.nil_append,List.cons.injEq,Token.copy.injEq] at eq
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
          rwa [size]
        | cons t front =>
          rw [List.cons_append,List.cons.injEq] at eq
          exact ends_literals tail front d l back eq.2
      have long : 12 ≤ span (.copy s.distance s.length::tail.map .lit) := by
        rw [span_cons,size]
        exact ok.2
      refine ends_append (.inr ?_) (ends_append (.inr long) own)
      rw [span_append]
      omega

/-- **A long last segment is enough.** When it has at least 12 bytes and obeys the end rules,
    the block obeys them, whatever the other segments do. -/
theorem ends_last (long : 12 ≤ span b.tokens) (last : Ends b.tokens) :
    Ends (joinAll (as++[b])).tokens := by
  rw [joinAll_snoc,join_tokens]
  exact ends_append (.inr long) last

/-- **Otherwise all segments that can be the last must obey the rules.** Then the block does,
    for segments of any length. -/
theorem ends_all (all : ∀ a ∈ as, Ends a.tokens) : Ends (joinAll as).tokens := by
  induction as with
  | nil => exact ends_literals []
  | cons a as ih =>
    rw [joinAll_cons,join_tokens]
    exact ends_append (.inl (all a List.mem_cons_self))
      (ih fun b mem => all b (List.mem_cons_of_mem _ mem))

/-- **A short last segment is not enough.** It obeys the rules, but the copy in front of it
    ends 3 bytes in front of the end of the block. -/
theorem ends_short : ∃ a b : Parse, Ends b.tokens ∧ ¬Ends (a.join b).tokens := by
  refine ⟨⟨[⟨[1,2,3,4],4,8⟩],[]⟩,⟨[],[5,6,7]⟩,ends_literals [5,6,7],fun ok => ?_⟩
  have := (ends_iff _).mp ok ⟨[1,2,3,4],4,8⟩ (by simp [Parse.join])
  simp [Parse.join] at this

end RCompress.LZ4
