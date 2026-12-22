import RCompress.Cost.Greedy

/-!
Speculative parses that reproduce the serial parse.

A `Strategy` chooses the token at a position from the position alone.
The walk from any start is then a path of increasing positions in a
functional graph. Two walks that reach a common position emit the same
tokens from there on. Jobs may start at arbitrary positions. When the
walk of one job reaches a position that the next job also visited, the
tokens of the next job after that position are the serial ones. Each
job contributes a slice of its own token list and the join computes no
token. A job runs on to the meeting position of the next one, so the
bytes between a job start and its meeting position are parsed twice.

The choice must be a function of the position. Lazy evaluation state
carried between tokens, match finders that skip insertions, parameters
adapted per block and a bounded lookahead need a richer state. They
are outside these statements. No running time is modelled.
-/
namespace RCompress.LZ.Graph

variable {g g' : Graph} {st : Strategy g} {st' : Strategy g'}

theorem parse_live (st : Strategy g) {i : Nat} (live : i < g.input.size) :
    parse st i = st.next i :: parse st (i+(st.next i).size) := by
  have acc := walk_acc st (i+(st.next i).size) [] [st.next i]
  rw [List.nil_append,List.reverse_singleton,List.singleton_append] at acc
  unfold parse
  conv => lhs;rw [walk]
  rw [dite_eq_left live]
  exact acc

theorem parse_end (st : Strategy g) {i : Nat} (done : g.input.size ≤ i) : parse st i = [] := by
  unfold parse
  rw [walk,dite_eq_right (Nat.not_lt.mpr done)]
  rfl

/-- Tokens that the walk from i emits at positions before `stop`. -/
def front (st : Strategy g) (stop i : Nat) : List Token :=
  if _live : i < g.input.size ∧ i < stop then
    st.next i :: front st stop (i+(st.next i).size)
  else []
termination_by g.input.size-i
decreasing_by
  have := (st.valid i _live.1).1.move
  omega

/-- The first position at or after `stop` on the walk from i, or the
    position where that walk ends. -/
def land (st : Strategy g) (stop i : Nat) : Nat :=
  if _live : i < g.input.size ∧ i < stop then land st stop (i+(st.next i).size) else i
termination_by g.input.size-i
decreasing_by
  have := (st.valid i _live.1).1.move
  omega

theorem front_live (st : Strategy g) {stop i : Nat} (live : i < g.input.size) (lt : i < stop) :
    front st stop i = st.next i :: front st stop (i+(st.next i).size) := by
  rw [front,dite_eq_left ⟨live,lt⟩]

theorem front_done (st : Strategy g) {stop i : Nat} (done : g.input.size ≤ i ∨ stop ≤ i) :
    front st stop i = [] := by
  rw [front,dite_eq_right (by omega)]

theorem land_live (st : Strategy g) {stop i : Nat} (live : i < g.input.size) (lt : i < stop) :
    land st stop i = land st stop (i+(st.next i).size) := by
  rw [land,dite_eq_left ⟨live,lt⟩]

theorem land_done (st : Strategy g) {stop i : Nat} (done : g.input.size ≤ i ∨ stop ≤ i) :
    land st stop i = i := by
  rw [land,dite_eq_right (by omega)]

/-- Any stop divides a parse into the tokens before it and the parse
    from the landing position. -/
theorem parse_split (st : Strategy g) (stop i : Nat) :
    parse st i = front st stop i ++ parse st (land st stop i) := by
  by_cases live : i < g.input.size ∧ i < stop
  · have inside := live.1
    have move := (st.valid i inside).1.move
    rw [parse_live st inside,front_live st inside live.2,land_live st inside live.2,
      parse_split st stop (i+(st.next i).size),List.cons_append]
  · rw [front_done st (by omega),land_done st (by omega),List.nil_append]
termination_by g.input.size-i
decreasing_by omega

theorem land_ge (st : Strategy g) (stop i : Nat) : i ≤ land st stop i := by
  by_cases live : i < g.input.size ∧ i < stop
  · have inside := live.1
    have move := (st.valid i inside).1.move
    have ih := land_ge st stop (i+(st.next i).size)
    rw [land_live st inside live.2]
    omega
  · rw [land_done st (by omega)]
    exact Nat.le_refl _
termination_by g.input.size-i
decreasing_by omega

/-- A landing is at or after the stop unless the input ended first. -/
theorem land_reach (st : Strategy g) (stop i : Nat) :
    stop ≤ land st stop i ∨ g.input.size ≤ land st stop i := by
  by_cases live : i < g.input.size ∧ i < stop
  · have inside := live.1
    have move := (st.valid i inside).1.move
    rw [land_live st inside live.2]
    exact land_reach st stop (i+(st.next i).size)
  · rw [land_done st (by omega)]
    omega
termination_by g.input.size-i
decreasing_by omega

/-- The tokens before a landing cover exactly the bytes up to it. -/
theorem front_size (st : Strategy g) (stop i : Nat) :
    i + ((front st stop i).map Token.size).sum = land st stop i := by
  by_cases live : i < g.input.size ∧ i < stop
  · have inside := live.1
    have move := (st.valid i inside).1.move
    rw [front_live st inside live.2,land_live st inside live.2,List.map_cons,List.sum_cons,
      ← front_size st stop (i+(st.next i).size),Nat.add_assoc]
  · rw [front_done st (by omega),land_done st (by omega)]
    rfl
termination_by g.input.size-i
decreasing_by omega

/-- A walk visits its own landing. A scheduler that compares landings
    obtains the visit facts used below. -/
theorem land_fixed (st : Strategy g) (stop i : Nat) :
    land st (land st stop i) i = land st stop i := by
  by_cases live : i < g.input.size ∧ i < stop
  · have inside := live.1
    have move := (st.valid i inside).1.move
    have ih := land_fixed st stop (i+(st.next i).size)
    have far := land_ge st stop (i+(st.next i).size)
    rw [land_live st inside live.2,land_live st inside (by omega)]
    exact ih
  · rw [land_done st (stop := stop) (by omega)]
    exact land_done st (.inr (Nat.le_refl _))
termination_by g.input.size-i
decreasing_by omega

/-- After a visited position the walk is the walk from that position. -/
theorem land_pass {c m m' : Nat} (visit : land st m c = m) (le : m ≤ m') :
    land st m' c = land st m' m := by
  by_cases live : c < g.input.size ∧ c < m
  · have inside := live.1
    have move := (st.valid c inside).1.move
    rw [land_live st inside live.2] at visit
    rw [land_live st inside (by omega)]
    exact land_pass visit le
  · rw [land_done st (by omega)] at visit
    rw [visit]
termination_by g.input.size-c
decreasing_by omega

theorem front_pass {c m m' : Nat} (visit : land st m c = m) (le : m ≤ m') :
    front st m' c = front st m c ++ front st m' m := by
  by_cases live : c < g.input.size ∧ c < m
  · have inside := live.1
    have move := (st.valid c inside).1.move
    rw [land_live st inside live.2] at visit
    rw [front_live st inside (by omega),front_live st inside live.2,front_pass visit le,
      List.cons_append]
  · rw [land_done st (by omega)] at visit
    subst visit
    rw [front_done st (stop := c) (.inr (Nat.le_refl _)),List.nil_append]
termination_by g.input.size-c
decreasing_by omega

/-- Equal landings after one stop give a common visited position. -/
theorem meets {stop i j : Nat} (same : land st stop i = land st stop j) :
    land st (land st stop i) i = land st stop i ∧
      land st (land st stop i) j = land st stop i := by
  refine ⟨land_fixed st stop i,?_⟩
  rw [same]
  exact land_fixed st stop j

/-- Two walks that visit m emit the same tokens from m. The serial
    parse is its own tokens before m and the other job's after m. -/
theorem merge {i j m : Nat} (left : land st m i = m) (right : land st m j = m) :
    parse st i = front st m i ++ (parse st j).drop (front st m j).length := by
  have a := parse_split st m i
  have b := parse_split st m j
  rw [left] at a
  rw [right] at b
  rw [b,List.drop_left]
  exact a

/-- A job parses from `start`. Its tokens count from `meet`, a position
    that the walk of the preceding job also reaches. -/
structure Job where
  start : Nat
  meet : Nat
  deriving Repr, DecidableEq

/-- Each job contributes the part of its own token list between its
    meeting position and the next one. The last job runs to the end. -/
def slices (st : Strategy g) : Job → List Job → List Token
  | a, [] => (parse st a.start).drop (front st a.meet a.start).length
  | a, b::rest =>
    (front st b.meet a.start).drop (front st a.meet a.start).length ++ slices st b rest

/-- Facts that a scheduler observes. Every job reaches its own meeting
    position and that of the next job, in this order. -/
inductive Linked (st : Strategy g) : Job → List Job → Prop where
  | last {a} : land st a.meet a.start = a.meet → Linked st a []
  | next {a b rest} : land st a.meet a.start = a.meet → land st b.meet a.start = b.meet →
      a.meet ≤ b.meet → Linked st b rest → Linked st a (b::rest)

theorem stitched {a : Job} {rest : List Job} (ok : Linked st a rest) :
    slices st a rest = parse st a.meet := by
  induction ok with
  | @last a own =>
    have eq := parse_split st a.meet a.start
    rw [own] at eq
    rw [slices,eq,List.drop_left]
  | @next a b rest own reach le _ ih =>
    have eq := parse_split st b.meet a.meet
    rw [← land_pass own le,reach] at eq
    rw [slices,ih,front_pass own le,List.drop_left]
    exact eq.symm

/-- The first job starts at the serial origin. The slices of all jobs
    then spell the serial parse, for any number of jobs. -/
theorem serial {i : Nat} {rest : List Job} (ok : Linked st ⟨i,i⟩ rest) :
    slices st ⟨i,i⟩ rest = parse st i := stitched ok

theorem Linked.first {i : Nat} {b : Job} {rest : List Job} (reach : land st b.meet i = b.meet)
    (le : i ≤ b.meet) (more : Linked st b rest) : Linked st ⟨i,i⟩ (b::rest) :=
  .next (land_done st (.inr (Nat.le_refl _))) reach le more

/-- Two strategies agree after moving the origin by k, at every
    position from `lo` on. A job that holds only a suffix of the buffer
    supplies the second one. -/
structure Shifted (st : Strategy g) (st' : Strategy g') (k lo : Nat) : Prop where
  size : g.input.size = k+g'.input.size
  same : ∀ i, lo ≤ i → i < g'.input.size → st.next (k+i) = st'.next i

theorem Shifted.parse {k lo i : Nat} (s : Shifted st st' k lo) (le : lo ≤ i) :
    parse st (k+i) = parse st' i := by
  by_cases live : i < g'.input.size
  · have move := (st'.valid i live).1.move
    have size := s.size
    rw [parse_live st (by omega),parse_live st' live,s.same i le live,Nat.add_assoc,
      s.parse (i := i+(st'.next i).size) (by omega)]
  · have size := s.size
    rw [parse_end st (by omega),parse_end st' (by omega)]
termination_by g'.input.size-i
decreasing_by omega

theorem Shifted.front {k lo i : Nat} (s : Shifted st st' k lo) (le : lo ≤ i) (stop : Nat) :
    front st (k+stop) (k+i) = front st' stop i := by
  have size := s.size
  by_cases live : i < g'.input.size ∧ i < stop
  · have inside := live.1
    have move := (st'.valid i inside).1.move
    rw [front_live st (by omega) (by omega),front_live st' inside live.2,s.same i le inside,
      Nat.add_assoc,s.front (i := i+(st'.next i).size) (by omega) stop]
  · rw [front_done st (by omega),front_done st' (by omega)]
termination_by g'.input.size-i
decreasing_by omega

theorem Shifted.land {k lo i : Nat} (s : Shifted st st' k lo) (le : lo ≤ i) (stop : Nat) :
    land st (k+stop) (k+i) = k+land st' stop i := by
  have size := s.size
  by_cases live : i < g'.input.size ∧ i < stop
  · have inside := live.1
    have move := (st'.valid i inside).1.move
    rw [land_live st (by omega) (by omega),land_live st' inside live.2,s.same i le inside,
      Nat.add_assoc,s.land (i := i+(st'.next i).size) (by omega) stop]
  · rw [land_done st (by omega),land_done st' (by omega)]
termination_by g'.input.size-i
decreasing_by omega

end RCompress.LZ.Graph
