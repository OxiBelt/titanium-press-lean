import RCompress.Algorithms.UnitCuts
import RCompress.Cost.TreeWindows

/-!
Cost of a parallel LZMA encoder and decoder as a model of integer job costs.

The encoder searches matches in lanes. Every lane has its own trees, and its classes
are divided into groups that are searched at the same time. A segment is parsed when
the matches of its lane are there. The probabilities are carried from segment to
segment in a chain, every segment is encoded on its own, the lengths are added in a
second chain, and every segment is written to its place. The decoder walks over the
headers and decodes the units between dictionary resets on their own.

The costs are parameters. Nothing here is a measurement, and memory bandwidth and
caches are not part of the model. Upper bounds hold for every greedy schedule on p
workers, lower bounds for every valid one.
-/
namespace RCompress.Workers

/-- Jobs of a parallel encoder. -/
inductive Job where
  /-- Insert the positions of one group of classes of one lane and report their matches. -/
  | search (lane group : Nat)
  /-- Parse segment k and summarize what its tokens do to the probabilities. -/
  | parse (k : Nat)
  /-- Compute the probabilities behind segment k. -/
  | carry (k : Nat)
  /-- Encode segment k. -/
  | code (k : Nat)
  /-- Compute the offset behind segment k. -/
  | offset (k : Nat)
  /-- Write the bytes of segment k. -/
  | place (k : Nat)
  deriving DecidableEq, Repr

/-- The lane of every segment. -/
structure Shape where
  lanes : Nat
  groups : Nat
  segments : Nat
  lane : Nat → Nat
  inside : ∀ k < segments, lane k < lanes

structure Costs where
  search : Nat → Nat → Nat
  parse : Nat → Nat
  carry : Nat → Nat
  code : Nat → Nat
  offset : Nat → Nat
  place : Nat → Nat

variable {p : Nat} {S : Shape} {c : Costs} {s : Job → Nat}

/-- The job for the segment in front of segment k. -/
def prev (f : Nat → Job) : Nat → List Job
  | 0 => []
  | k+1 => [f k]

theorem mem_prev {f : Nat → Job} {k : Nat} {j : Job} :
    j ∈ prev f k ↔ ∃ i, k = i+1 ∧ j = f i := by
  cases k <;> simp [prev]

namespace Shape

/-- One kind of job for every segment. -/
def each (S : Shape) (f : Nat → Job) : List Job := (List.range S.segments).map f

def jobs (S : Shape) : List Job :=
  (List.range S.lanes).flatMap (fun l => (List.range S.groups).map (.search l)) ++
    (S.each .parse ++ (S.each .carry ++ (S.each .code ++ (S.each .offset ++ S.each .place))))

theorem mem_jobs {j : Job} : j ∈ S.jobs ↔
    (∃ l < S.lanes, ∃ g < S.groups, j = .search l g) ∨ ∃ k < S.segments,
      j = .parse k ∨ j = .carry k ∨ j = .code k ∨ j = .offset k ∨ j = .place k := by
  simp only [jobs,each,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,
    eq_comm (a := j)]
  constructor
  · rintro (h | ⟨k,lt,h⟩ | ⟨k,lt,h⟩ | ⟨k,lt,h⟩ | ⟨k,lt,h⟩ | ⟨k,lt,h⟩)
    · exact .inl h
    all_goals exact .inr ⟨k,lt,by simp [h]⟩
  · rintro (h | ⟨k,lt,h | h | h | h | h⟩)
    · exact .inl h
    all_goals subst h;simp [lt]

theorem jobs_once (S : Shape) : S.jobs.Nodup := by
  have single (f : Nat → Job) (inj : ∀ a b, f a = f b → a = b) : (S.each f).Nodup :=
    map_once inj List.nodup_range
  have grid : ((List.range S.lanes).flatMap fun l =>
      (List.range S.groups).map (Job.search l)).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun l _ => map_once (by simp) List.nodup_range,?_⟩
    refine List.nodup_range.imp fun {l m} ne x left y right eq => ?_
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp right
    cases eq
    exact ne rfl
  unfold jobs
  refine List.nodup_append.mpr ⟨grid,List.nodup_append.mpr ⟨single _ (by simp),
    List.nodup_append.mpr ⟨single _ (by simp),List.nodup_append.mpr ⟨single _ (by simp),
      List.nodup_append.mpr ⟨single _ (by simp),single _ (by simp),?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  all_goals
    intro x left y right eq
    subst eq
    simp only [each,List.mem_append,List.mem_flatMap,List.mem_map] at left right
    grind

end Shape

/-- The plan of the encoder. -/
def encodePlan (S : Shape) (c : Costs) : Plan Job where
  jobs := S.jobs
  cost
    | .search l g => c.search l g
    | .parse k => c.parse k
    | .carry k => c.carry k
    | .code k => c.code k
    | .offset k => c.offset k
    | .place k => c.place k
  needs
    | .search _ _ => []
    | .parse k => (List.range S.groups).map (.search (S.lane k))
    | .carry k | .code k => .parse k :: prev .carry k
    | .offset k | .place k => .code k :: prev .offset k
  rank
    | .search _ _ => 0
    | .parse _ => 1
    | .carry k | .code k => k+2
    | .offset k | .place k => k+3
  closed j mem i need := by
    rw [Shape.mem_jobs] at mem ⊢
    rcases mem with ⟨l,ll,g,lg,rfl⟩ | ⟨k,lt,rfl | rfl | rfl | rfl | rfl⟩
    · contradiction
    · obtain ⟨g,lg,rfl⟩ := List.mem_map.mp need
      exact ⟨.inl ⟨_,S.inside k lt,g,List.mem_range.mp lg,rfl⟩,by simp⟩
    all_goals
      rcases List.mem_cons.mp need with rfl | before
      · exact ⟨.inr ⟨k,lt,by simp⟩,by simp⟩
      · obtain ⟨m,rfl,rfl⟩ := mem_prev.mp before
        exact ⟨.inr ⟨m,by omega,by simp⟩,by simp⟩

theorem encode_mem {j : Job} : j ∈ (encodePlan S c).jobs ↔
    (∃ l < S.lanes, ∃ g < S.groups, j = .search l g) ∨ ∃ k < S.segments,
      j = .parse k ∨ j = .carry k ∨ j = .code k ∨ j = .offset k ∨ j = .place k :=
  Shape.mem_jobs

/-- The plan has a valid greedy schedule on any number of workers. -/
theorem encode_greedy (pos : 0 < p) (S : Shape) (c : Costs) :
    ∃ s, (encodePlan S c).Valid p s ∧ (encodePlan S c).Greedy p s :=
  (encodePlan S c).exists_greedy pos S.jobs_once

/-- Work of all searches. -/
def Costs.searches (c : Costs) (S : Shape) : Nat :=
  total (fun l => total (c.search l) S.groups) S.lanes

theorem encode_work : (encodePlan S c).work = c.searches S+(total c.parse S.segments+
    (total c.carry S.segments+(total c.code S.segments+
      (total c.offset S.segments+total c.place S.segments)))) := by
  simp only [Plan.work,encodePlan,Shape.jobs,Shape.each,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,total,Costs.searches,List.map_flatMap]
  congr 1
  induction List.range S.lanes with
  | nil => rfl
  | cons l ls ih => rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]

/-! ## Upper bound -/

/-- Bounds on the longest single jobs. -/
structure Longest where
  search : Nat
  parse : Nat
  code : Nat
  place : Nat

/-- No job is longer than its bound. -/
structure Longest.Bound (m : Longest) (S : Shape) (c : Costs) : Prop where
  search : ∀ l < S.lanes, ∀ g < S.groups, c.search l g ≤ m.search
  parse : ∀ k < S.segments, c.parse k ≤ m.parse
  code : ∀ k < S.segments, c.code k ≤ m.code
  place : ∀ k < S.segments, c.place k ≤ m.place

/-- The longest chain: one search, one parse, all carries, one code, all offsets, one
    placement. -/
def longestChain (m : Longest) (S : Shape) (c : Costs) : Nat :=
  m.search+m.parse+total c.carry S.segments+m.code+total c.offset S.segments+m.place

/-- **Time of the encoder.** At most the work divided among the workers plus the longest
    chain. The chain holds one group of one lane, and not the search of the whole input. -/
theorem encode_time {m : Longest} (pos : 0 < p) (greedy : (encodePlan S c).Greedy p s)
    (bound : m.Bound S c) :
    p*(encodePlan S c).makespan s ≤ (encodePlan S c).work+(p-1)*longestChain m S c := by
  let level : Job → Nat
    | .search _ _ => m.search
    | .parse _ => m.search+m.parse
    | .carry k => m.search+m.parse+total c.carry (k+1)
    | .code k => m.search+m.parse+total c.carry k+m.code
    | .offset k => m.search+m.parse+total c.carry k+m.code+total c.offset (k+1)
    | .place k => m.search+m.parse+total c.carry k+m.code+total c.offset k+m.place
  have lev : (encodePlan S c).Level s 0 level := by
    intro j mem _
    rcases encode_mem.mp mem with ⟨l,ll,g,lg,rfl⟩ | ⟨k,lt,rfl | rfl | rfl | rfl | rfl⟩
    · exact ⟨bound.search l ll g lg,fun i none => absurd none List.not_mem_nil⟩
    · have own := bound.parse k lt
      refine ⟨by simp only [encodePlan,level];omega,fun i need _ => ?_⟩
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp need
      simp only [encodePlan,level]
      omega
    · have grow := total_succ c.carry k
      refine ⟨by simp only [encodePlan,level];omega,fun i need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | before
      · simp only [encodePlan,level];omega
      · obtain ⟨m,rfl,rfl⟩ := mem_prev.mp before
        simp only [encodePlan,level];omega
    · have own := bound.code k lt
      refine ⟨by simp only [encodePlan,level];omega,fun i need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | before
      · simp only [encodePlan,level];omega
      · obtain ⟨m,rfl,rfl⟩ := mem_prev.mp before
        simp only [encodePlan,level];omega
    · have grow := total_succ c.offset k
      refine ⟨by simp only [encodePlan,level];omega,fun i need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | before
      · simp only [encodePlan,level];omega
      · obtain ⟨m,rfl,rfl⟩ := mem_prev.mp before
        have := total_succ c.carry m
        simp only [encodePlan,level];omega
    · have own := bound.place k lt
      refine ⟨by simp only [encodePlan,level];omega,fun i need _ => ?_⟩
      rcases List.mem_cons.mp need with rfl | before
      · simp only [encodePlan,level];omega
      · obtain ⟨m,rfl,rfl⟩ := mem_prev.mp before
        have := total_succ c.carry m
        simp only [encodePlan,level];omega
  have most : ∀ j ∈ (encodePlan S c).jobs, level j ≤ longestChain m S c := by
    intro j mem
    unfold longestChain
    rcases encode_mem.mp mem with ⟨l,ll,g,lg,rfl⟩ | ⟨k,lt,rfl | rfl | rfl | rfl | rfl⟩
    · simp only [level];omega
    · simp only [level];omega
    all_goals
      have carry := total_mono c.carry (show k+1 ≤ S.segments by omega)
      have offset := total_mono c.offset (show k+1 ≤ S.segments by omega)
      have := total_succ c.carry k
      have := total_succ c.offset k
      simp only [level]
      omega
  have time := (encodePlan S c).greedy_makespan pos greedy lev most
  have all := (encodePlan S c).left_work (s := s) 0
  rw [Nat.sub_zero] at time
  omega

/-- Two different jobs count at most once each. -/
theorem pair_sum {J : Type} [DecidableEq J] {js : List J} (once : js.Nodup) (a b : J)
    (x y : Nat) : (js.map fun j => if j = a then x else if j = b then y else 0).sum ≤
      (if a ∈ js then x else 0)+(if b ∈ js then y else 0) := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    obtain ⟨new,once⟩ := List.nodup_cons.mp once
    have before := ih once
    rw [List.map_cons,List.sum_cons]
    grind

/-- **Latency behind the last segment.** Once everything else is finished, only the offset
    and the placement of the last segment are left. -/
theorem encode_latency {t k : Nat} (pos : 0 < p) (greedy : (encodePlan S c).Greedy p s)
    (rest : ∀ j ∈ (encodePlan S c).jobs, j ≠ .offset k → j ≠ .place k →
      (encodePlan S c).finish s j ≤ t) :
    (encodePlan S c).makespan s ≤ t+(c.offset k+c.place k) := by
  let level : Job → Nat
    | .offset _ => c.offset k
    | _ => c.offset k+c.place k
  have open_ {j : Job} (mem : j ∈ (encodePlan S c).jobs) (late : t < (encodePlan S c).finish s j) :
      j = .offset k ∨ j = .place k := by
    by_cases one : j = .offset k
    · exact .inl one
    · by_cases two : j = .place k
      · exact .inr two
      · exact absurd (rest j mem one two) (Nat.not_le_of_lt late)
  have lev : (encodePlan S c).Level s t level := by
    intro j mem late
    rcases open_ mem late with rfl | rfl
    · refine ⟨Nat.le_refl _,fun i need late => ?_⟩
      have inside := ((encodePlan S c).closed _ mem i need).1
      rcases List.mem_cons.mp need with rfl | before
      · rcases open_ inside late with eq | eq <;> cases eq
      · obtain ⟨m,eq,rfl⟩ := mem_prev.mp before
        rcases open_ inside late with same | same
        · cases same;omega
        · cases same
    · refine ⟨by simp only [encodePlan,level];omega,fun i need late => ?_⟩
      have inside := ((encodePlan S c).closed _ mem i need).1
      rcases List.mem_cons.mp need with rfl | before
      · rcases open_ inside late with eq | eq <;> cases eq
      · obtain ⟨m,eq,rfl⟩ := mem_prev.mp before
        exact Nat.le_refl _
  have most : ∀ j ∈ (encodePlan S c).jobs, level j ≤ c.offset k+c.place k := by
    intro j _
    cases j <;> simp [level]
  have time := (encodePlan S c).greedy_makespan pos greedy lev most
  have left : (encodePlan S c).left s t ≤ c.offset k+c.place k := by
    have le : (encodePlan S c).left s t ≤ (S.jobs.map fun j =>
        if j = .offset k then c.offset k else if j = .place k then c.place k else 0).sum := by
      refine Plan.sum_le fun j mem => ?_
      by_cases one : j = .offset k
      · subst one
        rw [ite_eq_left rfl]
        exact Nat.min_le_left ..
      · by_cases two : j = .place k
        · subst two
          rw [ite_eq_right one,ite_eq_left rfl]
          exact Nat.min_le_left ..
        · have := rest j mem one two
          omega
    refine Nat.le_trans (Nat.le_trans le (pair_sum S.jobs_once ..)) ?_
    split <;> split <;> omega
  refine Nat.sub_le_iff_le_add'.mp (Nat.le_of_mul_le_mul_left ?_ pos)
  obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
  rw [Nat.add_sub_cancel] at time
  rw [Nat.succ_mul u (c.offset k+c.place k)]
  omega

/-! ## Ceilings of the encoder -/

/-- **One pass has a ceiling.** The positions of a group of classes are inserted one after
    another. A group that costs u / v per byte of the input caps the speedup at a v / u for
    every number of workers. The largest class is such a group. -/
theorem search_ceiling {a N u v l g : Nat} (ok : (encodePlan S c).Valid p s) (paid : 0 < u)
    (ll : l < S.lanes) (lg : g < S.groups) (share : u*N ≤ v*c.search l g) :
    speedup (a*N) ((encodePlan S c).makespan s) ≤ ((a*v : Nat) : Rat)/(u : Rat) := by
  refine serial_ceiling (path := [.search l g]) ok (fun j mem => ?_) trivial paid ?_
  · cases List.mem_singleton.mp mem
    exact encode_mem.mpr (.inl ⟨l,ll,g,lg,rfl⟩)
  · simpa [encodePlan] using share

/-- The same for classes. One lane inserts all N positions, and `group` says which group has
    a class. If the class x has u of every v positions and a position costs f, the speedup is
    at most a v / (f u). For an input of equal bytes this is the speed of one worker. -/
theorem pass_ceiling {C : Type} [DecidableEq C] {a f N u v : Nat} {kind : Nat → C}
    {group : C → Nat} (x : C) (ok : (encodePlan S c).Valid p s) (paid : 0 < f*u)
    (some_ : 0 < S.lanes) (inside : group x < S.groups)
    (cost : ∀ g < S.groups, f*(List.range N).countP (fun i => decide (group (kind i) = g)) ≤
      c.search 0 g)
    (share : u*N ≤ v*(List.range N).countP fun i => decide (kind i = x)) :
    speedup (a*N) ((encodePlan S c).makespan s) ≤ ((a*v : Nat) : Rat)/((f*u : Nat) : Rat) := by
  refine search_ceiling ok paid some_ inside ?_
  have whole : (List.range N).countP (fun i => decide (kind i = x)) ≤
      (List.range N).countP fun i => decide (group (kind i) = group x) :=
    List.countP_mono_left fun i _ eq => by
      simp only [decide_eq_true_eq] at eq ⊢
      rw [eq]
  have := Nat.mul_le_mul_left f share
  have := Nat.mul_le_mul_left (v*f) whole
  have := Nat.mul_le_mul_left v (cost _ inside)
  grind

/-- The probabilities are carried one segment after another in every valid schedule. -/
theorem carry_floor (ok : (encodePlan S c).Valid p s) :
    total c.carry S.segments ≤ (encodePlan S c).makespan s := by
  cases count : S.segments with
  | zero => exact Nat.zero_le _
  | succ K =>
    let low : Job → Nat
      | .carry k => total c.carry (k+1)
      | _ => 0
    have mem : Job.carry K ∈ (encodePlan S c).jobs :=
      encode_mem.mpr (.inr ⟨K,by omega,by simp⟩)
    have law := (encodePlan S c).span_law (low := low) ok (fun j mem => ?_) _ mem
    · exact Nat.le_trans law (((encodePlan S c).makespan_le).mp (Nat.le_refl _) _ mem)
    · cases j with
      | carry k =>
        cases k with
        | zero => exact .inl (by simp [low,encodePlan])
        | succ k =>
          exact .inr ⟨.carry k,by simp [encodePlan,prev],by simp [low,encodePlan]⟩
      | search | parse | code | offset | place => exact .inl (Nat.zero_le _)

/-- **A serial chain of carries has a ceiling.** With at most B bytes per segment and at
    least tau per step the speedup is at most a B / tau. -/
theorem carry_ceiling {a B tau : Nat} {size : Nat → Nat} (ok : (encodePlan S c).Valid p s)
    (paid : 0 < tau) (small : ∀ k < S.segments, size k ≤ B)
    (step : ∀ k < S.segments, tau ≤ c.carry k) :
    speedup (a*total size S.segments) ((encodePlan S c).makespan s) ≤
      ((a*B : Nat) : Rat)/(tau : Rat) := by
  refine speedup_most paid ?_
  have floor := Nat.le_trans (total_le step) (carry_floor ok)
  rw [total_const] at floor
  have bytes : total size S.segments ≤ S.segments*B := by simpa using total_le small
  have := Nat.mul_le_mul_left (a*B) floor
  have := Nat.mul_le_mul_left (a*tau) bytes
  grind

/-! ## Lanes -/

/-- Positions that the finder of lane l inserts: its own ones and up to D in front of them. -/
def laneWork (D : Nat) (own : Nat → Nat) (l : Nat) : Nat := own l+min D (total own l)

theorem lane_work (D : Nat) (own : Nat → Nat) (L : Nat) :
    total (laneWork D own) L ≤ total own L+L*D := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [total_succ,total_succ,Nat.succ_mul,laneWork]
    omega

/-- **Price of the lanes.** Lanes of at least B positions insert at most 1 + D / B times the
    positions of one pass. -/
theorem lane_price {D B L : Nat} {own : Nat → Nat} (least : ∀ l < L, B ≤ own l) :
    B*total (laneWork D own) L ≤ (B+D)*total own L := by
  have all := lane_work D own L
  have wide : L*B ≤ total own L := by simpa using total_le least
  have one := Nat.mul_le_mul_left B all
  have two := Nat.mul_le_mul_right D wide
  grind

/-! ## Costs per byte -/

/-- Costs per byte and per segment. -/
structure Rates where
  search : Nat
  parse : Nat
  code : Nat
  place : Nat
  /-- Positions that a lane inserts in front of its own ones. -/
  window : Nat
  /-- One step of both chains. -/
  step : Nat

namespace Rates

/-- Cost of one byte in all phases, without the positions in front of a lane. -/
def sum (r : Rates) : Nat := r.search+r.parse+r.code+r.place

/-- Lane l has `own l` positions and segment k has `size k` bytes. The classes of a lane are
    divided into groups in any way, so only the sum over the groups is bounded. -/
structure Fit (r : Rates) (S : Shape) (c : Costs) (own size : Nat → Nat) : Prop where
  least : ∀ l < S.lanes, r.search*own l ≤ total (c.search l) S.groups
  search : ∀ l < S.lanes, total (c.search l) S.groups ≤ r.search*(own l+r.window)
  parse : ∀ k < S.segments, c.parse k = r.parse*size k
  code : ∀ k < S.segments, c.code k = r.code*size k
  place : ∀ k < S.segments, c.place k = r.place*size k
  step : ∀ k < S.segments, c.carry k+c.offset k ≤ r.step

end Rates

variable {r : Rates} {own size : Nat → Nat}

theorem total_eq {f g : Nat → Nat} {K : Nat} (eq : ∀ k < K, f k = g k) : total f K = total g K :=
  Nat.le_antisymm (total_le fun k lt => Nat.le_of_eq (eq k lt))
    (total_le fun k lt => Nat.le_of_eq (eq k lt).symm)

theorem total_add (f g : Nat → Nat) (K : Nat) :
    total (fun k => f k+g k) K = total f K+total g K := by
  induction K with
  | zero => rfl
  | succ K ih => rw [total_succ,total_succ,total_succ,ih];omega

theorem total_one {f : Nat → Nat} {k K : Nat} (lt : k < K) : f k ≤ total f K := by
  have := total_mono f (show k+1 ≤ K from lt)
  rw [total_succ] at this
  omega

/-- The work lies between the cost of one pass and that cost plus the price of the lanes and
    the steps of the chains. -/
theorem fit_work (fit : r.Fit S c own size) (same : total own S.lanes = total size S.segments) :
    r.sum*total size S.segments ≤ (encodePlan S c).work ∧ (encodePlan S c).work ≤
      r.sum*total size S.segments+S.lanes*(r.search*r.window)+S.segments*r.step := by
  have low : r.search*total own S.lanes ≤ c.searches S := by
    rw [← total_mul]
    exact total_le fit.least
  have high : c.searches S ≤ r.search*total own S.lanes+S.lanes*(r.search*r.window) := by
    refine Nat.le_trans (total_le fit.search) ?_
    simp only [Nat.mul_add]
    rw [total_add,total_mul,total_const]
    exact Nat.le_refl _
  have steps : total c.carry S.segments+total c.offset S.segments ≤ S.segments*r.step := by
    rw [← total_add]
    simpa using total_le fit.step
  rw [encode_work,total_eq fit.parse,total_eq fit.code,total_eq fit.place,total_mul,total_mul,
    total_mul,Rates.sum]
  rw [same] at low high
  constructor <;> grind

/-- **Time of the encoder in bytes.** N bytes, L lanes of at most B positions, K segments of at
    most U bytes. -/
theorem encode_bytes {B U : Nat} (pos : 0 < p) (greedy : (encodePlan S c).Greedy p s)
    (fit : r.Fit S c own size) (same : total own S.lanes = total size S.segments)
    (lanes : ∀ l < S.lanes, own l ≤ B) (small : ∀ k < S.segments, size k ≤ U) :
    p*(encodePlan S c).makespan s ≤
      r.sum*total size S.segments+S.lanes*(r.search*r.window)+S.segments*r.step+
        (p-1)*(r.search*(B+r.window)+(r.parse+r.code+r.place)*U+S.segments*r.step) := by
  have bound : (Longest.mk (r.search*(B+r.window)) (r.parse*U) (r.code*U) (r.place*U)).Bound
      S c := by
    refine ⟨fun l ll g lg => ?_,fun k lt => ?_,fun k lt => ?_,fun k lt => ?_⟩
    · refine Nat.le_trans (total_one lg) (Nat.le_trans (fit.search l ll) ?_)
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (lanes l ll) _)
    · rw [fit.parse k lt]
      exact Nat.mul_le_mul_left _ (small k lt)
    · rw [fit.code k lt]
      exact Nat.mul_le_mul_left _ (small k lt)
    · rw [fit.place k lt]
      exact Nat.mul_le_mul_left _ (small k lt)
  have time := encode_time pos greedy bound
  have work := (fit_work fit same).2
  have steps : total c.carry S.segments+total c.offset S.segments ≤ S.segments*r.step := by
    rw [← total_add]
    simpa using total_le fit.step
  have chain : longestChain ⟨r.search*(B+r.window),r.parse*U,r.code*U,r.place*U⟩ S c ≤
      r.search*(B+r.window)+(r.parse+r.code+r.place)*U+S.segments*r.step := by
    unfold longestChain
    dsimp only
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have := Nat.mul_le_mul_left (p-1) chain
  omega

/-! ## No ceiling -/

/-- An input that is long for its number K of blocks loses at most one part in m+1. -/
theorem long_time {m K N T u tau : Nat} (cost : 0 < u) (chunks : K = 2*m*p)
    (long : 2*m*(p*(u+K*tau)) ≤ N)
    (time : p*T ≤ u*N+K*tau+(p-1)*(u*(N/K+1)+K*tau)) : m*p*T ≤ (m+1)*u*N := by
  have share : K*(N/K) ≤ N := Nat.mul_div_le N K
  generalize N/K = q at *
  have one : p*T ≤ u*N+p*(u*q)+p*(u+K*tau) := by
    cases p with
    | zero => simp
    | succ p =>
      have split : K*tau+(p+1-1)*(u*(q+1)+K*tau) ≤ (p+1)*(u*(q+1)+K*tau) := by
        rw [Nat.add_sub_cancel,Nat.succ_mul]
        omega
      have : (p+1)*(u*(q+1)+K*tau) = (p+1)*(u*q)+(p+1)*(u+K*tau) := by grind
      omega
  have two : 2*m*(p*(u*q)) ≤ u*N := by
    have := Nat.mul_le_mul_left u share
    rw [chunks] at this
    grind
  have three : 2*m*(p*(u+K*tau)) ≤ u*N :=
    Nat.le_trans long (Nat.le_mul_of_pos_left N cost)
  have four := Nat.mul_le_mul_left (2*m) one
  rw [Nat.mul_add,Nat.mul_add] at four
  have five : 2*(m*p*T) ≤ 2*((m+1)*u*N) := by grind
  omega

/-- K blocks of consecutive segments. Every block has its own lane. -/
def blocks (K G : Nat) : Shape := ⟨K,G,K,id,fun _ lt => lt⟩

/-- **The encoder scales linearly.** For every number of workers and every ε there are a
    number of blocks and an input length from which some schedule reaches the speedup
    (1 - ε) p a / u, and every greedy schedule does. No schedule is faster than p a / u.
    Here a is the cost per byte of one worker without lanes and u the sum of the rates. The
    window in front of a lane, the steps of the chains and the division of the classes do
    not matter. -/
theorem encode_scales {a : Nat} (r : Rates) (pos : 0 < p) (cost : 0 < r.sum) {ε : Rat}
    (gap : 0 < ε) : ∃ K N, 0 < K ∧ ∀ (G : Nat) (c : Costs) (size : Nat → Nat),
      r.Fit (blocks K G) c size size → N ≤ total size K →
      (∀ k < K, size k ≤ total size K/K+1) →
      (∃ s, (encodePlan (blocks K G) c).Valid p s ∧ (encodePlan (blocks K G) c).Greedy p s) ∧
      (∀ s, (encodePlan (blocks K G) c).Greedy p s →
        (1-ε)*((p*a : Nat) : Rat)/(r.sum : Rat) ≤
          speedup (a*total size K) ((encodePlan (blocks K G) c).makespan s)) ∧
      ∀ s, (encodePlan (blocks K G) c).Valid p s →
        speedup (a*total size K) ((encodePlan (blocks K G) c).makespan s) ≤
          ((p*a : Nat) : Rat)/(r.sum : Rat) := by
  have count : 0 < ε.den := ε.den_pos
  refine ⟨2*ε.den*p,2*ε.den*(p*(r.sum+2*ε.den*p*(r.search*r.window+r.step))),
    Nat.mul_pos (by omega) pos,
    fun G c size fit long even => ⟨encode_greedy pos _ c,fun s greedy => ?_,fun s ok => ?_⟩⟩
  · have bytes : 0 < total size (2*ε.den*p) := by
      refine Nat.lt_of_lt_of_le ?_ long
      exact Nat.mul_pos (by omega) (Nat.mul_pos pos (by omega))
    have work := (fit_work fit rfl).1
    have live : 0 < (encodePlan (blocks (2*ε.den*p) G) c).makespan s := by
      apply Plan.makespan_pos
      exact Nat.lt_of_lt_of_le (Nat.mul_pos cost bytes) work
    refine speedup_near gap cost live ?_
    have time := encode_bytes pos greedy fit rfl even even
    change p*_ ≤ r.sum*total size (2*ε.den*p)+2*ε.den*p*(r.search*r.window)+
      2*ε.den*p*r.step+(p-1)*(r.search*(total size (2*ε.den*p)/(2*ε.den*p)+1+r.window)+
        (r.parse+r.code+r.place)*(total size (2*ε.den*p)/(2*ε.den*p)+1)+2*ε.den*p*r.step)
      at time
    have some_ : 0 < 2*ε.den*p := Nat.mul_pos (by omega) pos
    have near := long_time (tau := r.search*r.window+r.step) (u := r.sum) cost rfl long
      (Nat.le_trans time ?_)
    · have := Nat.mul_le_mul_left a near
      grind
    · generalize 2*ε.den*p = K at *
      generalize total size K/K+1 = q
      have one : r.search*r.window ≤ K*(r.search*r.window) := Nat.le_mul_of_pos_left _ some_
      have chain : r.search*(q+r.window)+(r.parse+r.code+r.place)*q+K*r.step ≤
          r.sum*q+K*(r.search*r.window+r.step) := by
        unfold Rates.sum
        grind
      have := Nat.mul_le_mul_left (p-1) chain
      grind
  · refine speedup_most cost ?_
    have work := (fit_work fit rfl).1
    have law := Plan.work_law _ ok
    have := Nat.mul_le_mul_left a (Nat.le_trans work law)
    change r.sum*(a*total size (2*ε.den*p)) ≤ _
    change a*(r.sum*total size (2*ε.den*p)) ≤ _ at this
    grind

/-- The scaling theorem applies to some costs for every choice of rates. All blocks have q
    bytes, the search has one group of classes and its work is the largest that fits. -/
theorem encode_attained {a : Nat} (r : Rates) (pos : 0 < p) (cost : 0 < r.sum) {ε : Rat}
    (gap : 0 < ε) : ∃ (K q : Nat) (c : Costs) (s : Job → Nat),
      r.Fit (blocks K 1) c (fun _ => q) (fun _ => q) ∧ (encodePlan (blocks K 1) c).Valid p s ∧
      (1-ε)*((p*a : Nat) : Rat)/(r.sum : Rat) ≤
        speedup (a*(K*q)) ((encodePlan (blocks K 1) c).makespan s) := by
  obtain ⟨K,N,some_,fast⟩ := encode_scales (a := a) r pos cost gap
  let c : Costs := ⟨fun _ _ => r.search*(N+r.window),fun _ => r.parse*N,fun _ => r.step,
    fun _ => r.code*N,fun _ => 0,fun _ => r.place*N⟩
  have fit : r.Fit (blocks K 1) c (fun _ => N) (fun _ => N) := by
    refine ⟨fun l _ => ?_,fun l _ => ?_,fun k _ => rfl,fun k _ => rfl,fun k _ => rfl,
      fun k _ => Nat.le_refl _⟩
    · simpa [c,blocks,total] using Nat.mul_le_mul_left r.search (Nat.le_add_right N r.window)
    · simp [c,blocks,total]
  have all : total (fun _ => N) K = K*N := total_const ..
  obtain ⟨⟨s,ok,greedy⟩,rate,_⟩ := fast 1 c (fun _ => N) fit
    (by rw [all];exact Nat.le_mul_of_pos_left N some_)
    (fun k _ => by rw [all,Nat.mul_div_cancel_left N some_];omega)
  exact ⟨K,N,c,s,fit,ok,by rw [← all];exact rate s greedy⟩

/-! ## The decoder -/

/-- The decoder walks over the headers of unit k at cost `tau` and then decodes the unit at
    cost `x` per byte. -/
def decodePlan (K tau x : Nat) (size : Nat → Nat) : Plan Step := bytePlan K tau 0 x size

/-- **Time of the decoder** with units of at most U bytes. -/
theorem decode_time {K tau x U : Nat} {s : Step → Nat} (pos : 0 < p)
    (greedy : (decodePlan K tau x size).Greedy p s) (most : ∀ k < K, size k ≤ U) :
    p*(decodePlan K tau x size).makespan s ≤
      x*total size K+K*tau+(p-1)*(x*U+K*tau) := by
  have := byte_time pos greedy most
  rwa [Nat.zero_add] at this

/-- **A long unit has a ceiling.** Its bytes are decoded one after another. -/
theorem unit_ceiling {a K tau x k u v : Nat} {s : Step → Nat}
    (ok : (decodePlan K tau x size).Valid p s) (lt : k < K) (paid : 0 < u)
    (share : u*total size K ≤ v*(x*size k)) :
    speedup (a*total size K) ((decodePlan K tau x size).makespan s) ≤
      ((a*v : Nat) : Rat)/(u : Rat) := by
  refine serial_ceiling (path := [.resolve k]) ok (fun j mem => ?_) trivial paid ?_
  · cases List.mem_singleton.mp mem
    exact chain_mem.mpr ⟨k,lt,by simp⟩
  · simpa [decodePlan,bytePlan,chainPlan] using share

/-- The walk over the headers is a chain. Units of at most U bytes cap the speedup at
    a U / tau. -/
theorem walk_ceiling {a K tau x U : Nat} {s : Step → Nat}
    (ok : (decodePlan K tau x size).Valid p s) (small : ∀ k < K, size k ≤ U) (paid : 0 < tau) :
    speedup (a*total size K) ((decodePlan K tau x size).makespan s) ≤
      ((a*U : Nat) : Rat)/(tau : Rat) :=
  window_ceiling ok small paid

/-- **The decoder scales with the input.** The length of a unit is between b and U bytes. If
    the walk over a header is short compared with the decoding of b bytes, a long input loses
    at most one part in m+1. -/
theorem decode_near {m K tau x b U : Nat} {s : Step → Nat} (pos : 0 < p)
    (greedy : (decodePlan K tau x size).Greedy p s) (least : ∀ k < K, b ≤ size k)
    (most : ∀ k < K, size k ≤ U) (walk : 2*m*(p*tau) ≤ x*b) (long : 2*m*(p*U) ≤ total size K) :
    m*p*(decodePlan K tau x size).makespan s ≤ (m+1)*x*total size K := by
  have time := decode_time pos greedy most
  have wide : K*b ≤ total size K := by simpa using total_le least
  generalize (decodePlan K tau x size).makespan s = T at *
  generalize total size K = N at *
  have one : p*T ≤ x*N+p*(x*U)+p*(K*tau) := by
    obtain ⟨u,rfl⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
    rw [Nat.add_sub_cancel] at time
    grind
  have two : 2*m*(p*(x*U)) ≤ x*N := by
    have := Nat.mul_le_mul_left x long
    grind
  have three : 2*m*(p*(K*tau)) ≤ x*N := by
    have := Nat.mul_le_mul_left K walk
    have := Nat.mul_le_mul_left x wide
    grind
  have four := Nat.mul_le_mul_left (2*m) one
  have five : 2*(m*p*T) ≤ 2*((m+1)*x*N) := by grind
  omega

/-- The unit sizes that follow from the budget rule. -/
def cutSizes (num den : Nat) (segs : List (Nat × Nat)) (k : Nat) : Nat :=
  ((UnitCuts.chunks num den segs).map UnitCuts.bytes)[k]?.getD 0

theorem total_get (costs : List Nat) :
    total (fun k => costs[k]?.getD 0) costs.length = costs.sum := by
  have := loose_work costs
  simpa [Plan.work,loose,total] using this

/-- **Cuts within a loss budget are enough for the decoder.** Segments have a up to S bytes
    and a cut costs at most L bytes. The rule cuts within the share num / den. From the
    input length 2 m p (g+1) S on, where g a num ≥ den L, every greedy schedule of the unit
    decoders on p workers loses at most one part in m+1. -/
theorem cuts_scale {m num den a L S g tau x : Nat} {segs : List (Nat × Nat)} {s : Step → Nat}
    (pos : 0 < p) (least : ∀ s ∈ segs, a ≤ s.1) (wide : ∀ s ∈ segs, s.1 ≤ S)
    (most : ∀ s ∈ segs, s.2 ≤ L) (enough : den*L ≤ num*(g*a)) (walk : 2*m*(p*tau) ≤ x*a)
    (long : 2*m*(p*((g+1)*S)) ≤ (segs.map Prod.fst).sum)
    (greedy : (decodePlan (UnitCuts.chunks num den segs).length tau x
      (cutSizes num den segs)).Greedy p s) :
    m*p*(decodePlan (UnitCuts.chunks num den segs).length tau x
      (cutSizes num den segs)).makespan s ≤ (m+1)*x*(segs.map Prod.fst).sum := by
  obtain ⟨each,sum⟩ := UnitCuts.chunks_size least wide most enough
  have all : total (cutSizes num den segs) (UnitCuts.chunks num den segs).length =
      (segs.map Prod.fst).sum := by
    have list := total_get ((UnitCuts.chunks num den segs).map UnitCuts.bytes)
    rw [List.length_map] at list
    rw [← sum]
    exact list
  have one {k : Nat} (lt : k < (UnitCuts.chunks num den segs).length) :
      a ≤ cutSizes num den segs k ∧ cutSizes num den segs k ≤ (g+1)*S := by
    rw [cutSizes,List.getElem?_map,List.getElem?_eq_getElem lt]
    exact each _ (List.getElem_mem lt)
  have near := decode_near pos greedy (fun k lt => (one lt).1) (fun k lt => (one lt).2) walk
    (by rw [all];exact long)
  rwa [all] at near

end RCompress.Workers
