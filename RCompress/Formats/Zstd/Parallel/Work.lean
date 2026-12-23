import RCompress.Cost.ParallelScan
import RCompress.Formats.Zstd.Parallel.Starts

/-!
Work of the parallel decoder on any input.

A group is a run of real blocks, so every block is opened by one worker. This module
counts what the scheme does more than the serial decoder. Workers may read headers behind
wrong hints. A group writes two planes and fills them once. A group that fails may be
decoded again. Groups behind a failure are in flight and their work is lost.

The first two parts count headers and symbols. The third part is a cost model.
-/
namespace RCompress.Zstd.Parallel
open Wire LZ LZ.Shared Workers

/-! ## Headers behind hints -/

/-- The headers that a worker reads from `pos` until it reaches or passes the next hint. -/
def headers (size : Nat) (src : BlockWalk.Source Block) (stop pos : Nat) : Nat :=
  match src pos with
  | none => 1
  | some b =>
    if _ok : pos < b.next ∧ b.next ≤ size then
      if b.last || stop ≤ b.next then 1 else headers size src stop b.next+1
    else 1
termination_by size-pos

theorem headers_few {w stop pos : Nat} {raw : Bytes} (lt : pos < stop) :
    3*headers raw.length (blockAt w raw) stop pos ≤ stop-pos+2 := by
  induction pos using headers.induct (size := raw.length) (src := blockAt w raw)
    (stop := stop) with
  | case1 pos none => rw [headers,none];simp only;omega
  | case2 pos b found ok closed =>
    rw [headers,found]
    simp only [ok,and_self,↓reduceDIte,closed,↓reduceIte]
    omega
  | case3 pos b found ok more ih =>
    have step := (blockAt_step found).1
    have before : b.next < stop := by simp only [Bool.or_eq_true,decide_eq_true_eq] at more;omega
    have := ih before
    rw [headers,found]
    simp only [ok,and_self,↓reduceDIte,more,Bool.false_eq_true,↓reduceIte]
    omega
  | case4 pos b found bad =>
    rw [headers,found]
    simp only [bad,↓reduceDIte]
    omega

/-- **Wrong hints cost little.** The workers start at the hints t 0, t 1 and so on, and each
    one gives up when it passes the next hint. All of them together read at most one header
    per three bytes and one more header per worker, whatever the hints and the bytes are. -/
theorem headers_total {w m : Nat} {raw : Bytes} {t : Nat → Nat}
    (rising : ∀ i < m, t i < t (i+1)) :
    3*total (fun i => headers raw.length (blockAt w raw) (t (i+1)) (t i)) m ≤
      t m-t 0+2*m := by
  have up (n : Nat) (le : n ≤ m) : t 0 ≤ t n ∧
      3*total (fun i => headers raw.length (blockAt w raw) (t (i+1)) (t i)) n ≤
        t n-t 0+2*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have before := ih (by omega)
      have lt := rising n (by omega)
      have := headers_few (w := w) (raw := raw) lt
      rw [total_succ]
      omega
  exact (up m (Nat.le_refl m)).2

/-! ## Symbols -/

/-- **Three symbols per byte.** The two planes and the fill of a group have the length of its
    output each. -/
theorem planes_work {h : Bytes} {is : List (Item Nat)} (ok : Within h.length is)
    (f : Nat → Nat) (base : Nat) :
    (lowPlane (byteAt h) f base h.length is).length+(highPlane f base h.length is).length+
      (serial h is).length = 3*span is := by
  have front : Within (h.length+([] : List UInt8).length) is := by simpa using ok
  have back : Within (h.length+([] : List UInt16).length) is := by simpa using ok
  rw [lowPlane,highPlane,solo_length front,solo_length back,serial_length ok]
  omega

theorem itemize_span {pool : Bytes} {qs : List Sequence}
    (le : (qs.map Sequence.literals).sum ≤ pool.length) :
    span (itemize pool qs) = pool.length+(qs.map Sequence.length).sum := by
  induction qs generalizing pool with
  | nil => simp [itemize,Item.size]
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons] at le ⊢
    rw [itemize,span_cons,span_cons,ih (by rw [List.length_drop];omega)]
    simp only [Item.size,List.length_take,List.length_drop]
    omega

/-- **What a group can claim.** Before its place is known, a group that passes the checks of
    its blocks asks for at most `limit` bytes per block. For a frame the limit is 131072 bytes
    or less. -/
theorem draft_span {limit : Nat} {bs : List Body} {d : Draft} (got : draft limit bs = some d) :
    span d.items ≤ limit*bs.length := by
  rw [draft] at got
  split at got
  next fits =>
    obtain ⟨x,run,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    rw [settle_span run]
    clear run got
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have here := fits b List.mem_cons_self
      have rest := ih fun b mem => fits b (List.mem_cons_of_mem _ mem)
      rw [List.flatMap_cons,span_append,List.length_cons,Nat.mul_succ,Body.items,
        itemize_span here.2.1]
      have := here.2.2
      omega
  next => contradiction

/-! ## Cost of hostile input -/

/-- What a group holds: blocks, entropy-coded symbols and output bytes. -/
structure Load where
  blocks : Nat
  symbols : Nat
  bytes : Nat

variable {u v w σ : Nat}

/-- The serial decoder pays u per block, v per symbol and w per byte. -/
def Load.serial (u v w : Nat) (l : Load) : Nat := u*l.blocks+v*l.symbols+w*l.bytes

/-- A worker pays the same for blocks and symbols. It moves every byte three times, and the
    group costs σ for its scan step and its commit. -/
def Load.ahead (u v w σ : Nat) (l : Load) : Nat := u*l.blocks+v*l.symbols+3*(w*l.bytes)+σ

/-- **A constant factor for every group,** whatever it holds. -/
theorem Load.factor (l : Load) (some : 0 < l.blocks) (paid : 0 < u) :
    l.ahead u v w σ ≤ (3+σ)*l.serial u v w := by
  have least : 1 ≤ l.serial u v w := by
    have := Nat.mul_pos paid some
    unfold Load.serial
    omega
  have := Nat.mul_le_mul_left σ least
  rw [Nat.add_mul]
  unfold Load.ahead Load.serial at *
  omega

/-- The work of the scheme when the serial decoder accepts `good` groups. A group starts only
    when the group R places in front of it is final, so at most `good+R` groups start. Those
    that `again` marks are decoded a second time by the serial decoder. -/
def schemeWork (u v w σ R K good : Nat) (load : Nat → Load) (again : Nat → Bool) : Nat :=
  total (fun k => (load k).ahead u v w σ+if again k then (load k).serial u v w else 0)
    (min K (good+R))

/-- The work of the serial decoder on the groups that it accepts. It also spends some time
    on the group that it rejects, which only helps the bound. -/
def serialWork (u v w K good : Nat) (load : Nat → Load) : Nat :=
  total (fun k => (load k).serial u v w) (min K good)

/-- **Work on hostile input.** No group costs more than W in the serial decoder. For every
    input the scheme does at most 4 + σ times the serial work and the work of the R groups
    in flight. Groups that fail are decoded again at most once. -/
theorem hostile_work {R K good W : Nat} {load : Nat → Load} (again : Nat → Bool)
    (some : ∀ k < K, 0 < (load k).blocks) (paid : 0 < u)
    (most : ∀ k < K, (load k).serial u v w ≤ W) :
    schemeWork u v w σ R K good load again ≤
      (4+σ)*(serialWork u v w K good load+R*W) := by
  have each : schemeWork u v w σ R K good load again ≤
      (4+σ)*total (fun k => (load k).serial u v w) (min K (good+R)) := by
    rw [← total_mul]
    refine total_le fun k lt => ?_
    have := (load k).factor (σ := σ) (v := v) (w := w) (some k (by omega)) paid
    have split : (4+σ)*(load k).serial u v w =
        (3+σ)*(load k).serial u v w+(load k).serial u v w := by
      rw [show 4+σ = 3+σ+1 by omega,Nat.succ_mul]
    split <;> omega
  refine Nat.le_trans each (Nat.mul_le_mul_left _ ?_)
  have grow (n : Nat) (le : n ≤ R) : total (fun k => (load k).serial u v w) (min K (good+n)) ≤
      serialWork u v w K good load+n*W := by
    induction n with
    | zero => simp [serialWork]
    | succ n ih =>
      have before := ih (by omega)
      by_cases inside : good+n < K
      · have a : min K (good+(n+1)) = min K (good+n)+1 := by omega
        have b : min K (good+n) = good+n := by omega
        have one := most (good+n) inside
        rw [a,total_succ,b,Nat.succ_mul]
        rw [b] at before
        omega
      · have a : min K (good+(n+1)) = min K (good+n) := by omega
        rw [a,Nat.succ_mul]
        omega
  exact grow R (Nat.le_refl R)

/-- On an accepted input nothing is lost. The factor alone bounds the work. -/
theorem accepted_work {R K : Nat} {load : Nat → Load} (again : Nat → Bool)
    (some : ∀ k < K, 0 < (load k).blocks) (paid : 0 < u) :
    schemeWork u v w σ R K K load again ≤ (4+σ)*serialWork u v w K K load := by
  rw [schemeWork,serialWork,← total_mul,Nat.min_self,Nat.min_eq_left (Nat.le_add_right K R)]
  refine total_le fun k lt => ?_
  have := (load k).factor (σ := σ) (v := v) (w := w) (some k lt) paid
  have split : (4+σ)*(load k).serial u v w =
      (3+σ)*(load k).serial u v w+(load k).serial u v w := by
    rw [show 4+σ = 3+σ+1 by omega,Nat.succ_mul]
  split <;> omega

end RCompress.Zstd.Parallel
