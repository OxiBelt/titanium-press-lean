import RCompress.Core.PlaceBytes
import RCompress.Cost.ParallelScan
import RCompress.Formats.Zstd.Decoder

/-!
Frames that stand alone.

No frame of a Zstandard stream needs another one. An encoder that starts a new frame after
every so many bytes gives a decoder places where it can start. This module proves that
frames that are decoded apart give the output of the serial decoder and fail when it
fails. A worker has to know two things about the frames in front of its own: where they
end in the stream, and how long their outputs are. A frame that states the size of its
content tells the second one before it is decoded.

The cost model is that of independent jobs. It has no ceiling when the number of frames
grows with the stream. For one stream the number of frames is a ceiling.
-/
namespace RCompress

/-! ## Items that are decoded apart -/

variable {α : Type} {decode : Nat → α → Option Bytes} {spec : α → Bytes → Prop}
  {share : α → Nat} {xs ys : List α} {outs : List Bytes} {out : Bytes} {k : Nat}

/-- Every item is decoded on its own. Its limit is its own share and not what the items in
    front of it have left. -/
def apart (decode : Nat → α → Option Bytes) (share : α → Nat) :
    List α → Option (List Bytes)
  | [] => some []
  | x :: xs => do
    let a ← decode (share x) x
    let as ← apart decode share xs
    return a :: as

/-- A share is large enough if every output of the item fits into it. -/
def Enough (spec : α → Bytes → Prop) (share : α → Nat) (xs : List α) : Prop :=
  ∀ x ∈ xs, ∀ a, spec x a → a.length ≤ share x

theorem joined_apart (valid : Bounded decode spec) (enough : Enough spec share xs) :
    Joined spec xs out ↔ ∃ outs, apart decode share xs = some outs ∧ out = outs.flatten := by
  induction xs generalizing out with
  | nil =>
    constructor
    · intro run
      cases run
      exact ⟨[],rfl,rfl⟩
    · rintro ⟨outs,run,rfl⟩
      cases run
      exact .nil
  | cons x xs ih =>
    have rest {b : Bytes} := ih (out := b) fun y mem => enough y (List.mem_cons_of_mem _ mem)
    constructor
    · intro run
      cases run with
      | @cons _ _ a b one more =>
        obtain ⟨outs,run,rfl⟩ := rest.mp more
        have first := (valid ..).mpr ⟨one,enough x (by simp) a one⟩
        exact ⟨a::outs,by simp [apart,first,run],by simp⟩
    · rintro ⟨outs,run,rfl⟩
      obtain ⟨a,first,run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨as,more,eq⟩ := Option.bind_eq_some_iff.mp run
      cases eq
      rw [List.flatten_cons]
      exact .cons ((valid ..).mp first).1 (rest.mpr ⟨as,more,rfl⟩)

/-- **Items can be decoded apart.** The serial decoder returns the outputs in order if all of
    them are there and fit into its limit together. It fails in every other case. -/
theorem apart_serial (valid : Bounded decode spec) (enough : Enough spec share xs) (k : Nat) :
    concatenate decode k xs = (apart decode share xs).bind fun outs =>
      if outs.flatten.length ≤ k then some outs.flatten else none := by
  apply Option.ext
  intro out
  rw [concatenate_exact valid,joined_apart valid enough,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨outs,run,rfl⟩,le⟩
    exact ⟨outs,run,ite_eq_left le⟩
  · rintro ⟨outs,run,eq⟩
    split at eq
    next le => cases eq;exact ⟨⟨outs,run,rfl⟩,le⟩
    next => contradiction

theorem concatenate_append (decode : Nat → α → Option Bytes) (k : Nat) (xs ys : List α) :
    concatenate decode k (xs++ys) = (concatenate decode k xs).bind fun a =>
      (concatenate decode (k-a.length) ys).map (a++·) := by
  induction xs generalizing k with
  | nil => simp [concatenate]
  | cons x xs ih =>
    simp only [List.cons_append,concatenate,ih,Option.bind_eq_bind,Option.pure_def]
    cases decode k x with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      cases concatenate decode (k-a.length) xs with
      | none => rfl
      | some b =>
        simp only [Option.bind_some,List.length_append,Nat.sub_sub]
        cases concatenate decode (k-(a.length+b.length)) ys <;> simp

/-- **Some items may be decoded ahead.** The serial decoder goes on behind them. It does not
    matter why there are no more of them: one that failed, or one without a known share. -/
theorem apart_front (valid : Bounded decode spec) (enough : Enough spec share xs)
    (done : apart decode share xs = some outs) (room : outs.flatten.length ≤ k)
    (ys : List α) : concatenate decode k (xs++ys) =
      (concatenate decode (k-outs.flatten.length) ys).map (outs.flatten++·) := by
  rw [concatenate_append,apart_serial valid enough,done,Option.bind_some,ite_eq_left room,
    Option.bind_some]

end RCompress

/-! ## Frames that state their sizes -/

namespace RCompress.Zstd
open Wire

variable {p : Policy} {f : Frame} {fs gs : List Frame} {xs ys out : Bytes} {outs : List Bytes}
  {n k : Nat}

/-- The size of the content as the frame states it. A skippable frame has no content. -/
def Frame.stated : Frame → Option Nat
  | .skip .. => some 0
  | .standard h .. => h.content

/-- The output that a worker makes room for. -/
def Frame.share (f : Frame) : Nat := f.stated.getD 0

theorem stated_exact (says : f.stated = some n) (ok : FrameOutput p f out) : out.length = n := by
  cases ok with
  | skip => cases says;rfl
  | standard _ _ _ len _ =>
    rcases len with none | same
    · rw [Frame.stated,none] at says
      contradiction
    · rw [Frame.stated,same] at says
      exact Option.some.inj says

/-- All frames state their sizes. -/
def Stated (fs : List Frame) : Prop := ∀ f ∈ fs, f.stated ≠ none

theorem Stated.length (says : Stated fs) (mem : f ∈ fs) (ok : FrameOutput p f out) :
    out.length = f.share := by
  obtain ⟨n,eq⟩ := Option.ne_none_iff_exists'.mp (says f mem)
  rw [stated_exact eq ok,Frame.share,eq]
  rfl

theorem Stated.enough (says : Stated fs) : Enough (FrameOutput p) Frame.share fs :=
  fun _ mem _ ok => Nat.le_of_eq (says.length mem ok)

/-- The outputs have the stated sizes. -/
theorem apart_sizes (says : Stated fs)
    (done : apart (decodeFrame p) Frame.share fs = some outs) :
    outs.map List.length = fs.map Frame.share := by
  induction fs generalizing outs with
  | nil => cases done;rfl
  | cons f fs ih =>
    obtain ⟨a,first,run⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨as,more,eq⟩ := Option.bind_eq_some_iff.mp run
    cases eq
    rw [List.map_cons,List.map_cons,ih (fun g mem => says g (List.mem_cons_of_mem _ mem)) more,
      says.length (by simp) ((frame_exact p ..).mp first).1]

/-- **Frames that state their sizes are decoded apart.** The workers and the serial decoder
    agree about every list of frames and every limit. Whether the output fits into the limit
    is known before any frame is decoded. -/
theorem frames_apart (p : Policy) (says : Stated fs) (k : Nat) :
    concatenate (decodeFrame p) k fs = if (fs.map Frame.share).sum ≤ k then
      (apart (decodeFrame p) Frame.share fs).map List.flatten else none := by
  rw [apart_serial (frame_exact p) says.enough]
  cases done : apart (decodeFrame p) Frame.share fs with
  | none => simp
  | some outs =>
    simp only [Option.bind_some,Option.map_some,List.length_flatten,apart_sizes says done]

/-- **Any number of frames may be decoded ahead.** -/
theorem frames_front (says : Stated fs) (done : apart (decodeFrame p) Frame.share fs = some outs)
    (room : (fs.map Frame.share).sum ≤ k) (gs : List Frame) :
    concatenate (decodeFrame p) k (fs++gs) =
      (concatenate (decodeFrame p) (k-(fs.map Frame.share).sum) gs).map (outs.flatten++·) := by
  have size : outs.flatten.length = (fs.map Frame.share).sum := by
    rw [List.length_flatten,apart_sizes says done]
  rw [apart_front (frame_exact p) says.enough done (by omega),size]

/-- Prefix sums of a list of sizes. -/
def sumsFrom : Nat → List Nat → List Nat
  | _, [] => []
  | o, n::ns => o::sumsFrom (o+n) ns

theorem starts_sums (o : Nat) (outs : List Bytes) :
    (starts o outs).map Prod.fst = sumsFrom o (outs.map List.length) := by
  induction outs generalizing o with
  | nil => rfl
  | cons a as ih => simp only [starts,List.map_cons,sumsFrom,ih]

/-- **The workers may write in any order.** The place of an output follows from the stated
    sizes, and a buffer of the stated size ends as the output of the serial decoder. -/
theorem frames_placed (says : Stated fs) (done : apart (decodeFrame p) Frame.share fs = some outs)
    {writes : List (Nat × Bytes)} (perm : writes.Perm (starts 0 outs)) {buf : Bytes}
    (room : buf.length = (fs.map Frame.share).sum) :
    (starts 0 outs).map Prod.fst = sumsFrom 0 (fs.map Frame.share) ∧
      placeAll buf writes = outs.flatten := by
  have sizes := apart_sizes says done
  exact ⟨by rw [starts_sums,sizes],
    place_exact perm (by rw [room,List.length_flatten,sizes])⟩

/-! ## An encoder that starts new frames -/

/-- **Parts that are compressed on their own are one stream of the whole input.** Each part
    may be compressed by another worker. -/
theorem parts_stream {enc : Bytes → Bytes} (sound : ∀ x, Stream p (enc x) x) :
    ∀ parts : List Bytes, parts ≠ [] → Stream p (parts.map enc).flatten parts.flatten
  | [], some_ => absurd rfl some_
  | [x], _ => by simpa using sound x
  | x::y::rest, _ => by
    rw [List.map_cons,List.flatten_cons,List.flatten_cons]
    exact stream_join (sound x) (parts_stream sound (y::rest) (by simp))

/-- What is behind the frames of one reading of the input is read as frames, too. -/
theorem series_rest (front : Series fs xs) (whole : Series gs (xs++ys)) :
    ∃ hs, Series hs ys := by
  induction front generalizing gs with
  | empty => exact ⟨gs,whole⟩
  | @cons f fs x xs one more ih =>
    rw [List.append_assoc] at whole
    generalize eq : x++(xs++ys) = z at whole
    cases whole with
    | empty =>
      have := one.progress
      have := congrArg List.length eq
      rw [List.length_append,List.length_nil] at this
      omega
    | @cons g gs y zs first rest =>
      have here := one.read (xs++ys)
      rw [eq,first.read zs] at here
      cases here
      exact ih rest

/-- **A stream without its last byte is not a stream.** So an encoder that keeps the last byte
    of a frame back until it writes more never leaves an output that looks complete. The same
    holds for up to seven bytes, since no frame is shorter than eight. -/
theorem cut_stream (whole : Stream p (xs++ys) out) (cut : ys ≠ []) (few : ys.length < 8)
    (other : Bytes) : ¬Stream p xs other := by
  rintro ⟨_,fs,front,_⟩
  obtain ⟨_,gs,all,_⟩ := whole
  obtain ⟨hs,rest⟩ := series_rest front all
  cases rest with
  | empty => exact cut rfl
  | cons one _ =>
    have := one.progress
    rw [List.length_append] at few
    omega

end RCompress.Zstd

/-! ## Time -/

namespace RCompress.Workers

variable {p m longest c : Nat} {costs : List Nat} {s : Nat → Nat}

/-- **Frames as jobs.** Every worker takes the next frame when it has none. If all frames
    together cost at least as much as m of the longest one, p workers are at least
    p m / (m + p - 1) times as fast as one. -/
theorem frames_speedup (pos : 0 < p) (greedy : (loose costs).Greedy p s)
    (most : ∀ c ∈ costs, c ≤ longest) (many : m*longest ≤ costs.sum) (count : 0 < m)
    (busy : 0 < costs.sum) : ((p*m : Nat) : Rat)/((m+p-1 : Nat) : Rat) ≤
      speedup costs.sum ((loose costs).makespan s) := by
  have time := Nat.mul_le_mul_left m (list_scheduling pos greedy most)
  have rest := Nat.mul_le_mul_left (p-1) many
  have live := (loose costs).makespan_pos (s := s) (by rwa [loose_work])
  refine speedup_least (by omega) live ?_
  have split : (m+p-1)*costs.sum = m*costs.sum+(p-1)*costs.sum := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [split]
  grind

/-- **No ceiling.** For every number of workers and every loss there is a length of the stream
    from which on the loss is smaller, with frames of a fixed size. -/
theorem frames_scaling {ε : Rat} (gap : 0 < ε) (pos : 0 < p) (greedy : (loose costs).Greedy p s)
    (most : ∀ c ∈ costs, c ≤ longest) (many : ε.den*((p-1)*longest) ≤ costs.sum)
    (busy : 0 < costs.sum) :
    (1-ε)*(p : Rat) ≤ speedup costs.sum ((loose costs).makespan s) := by
  have time := Nat.mul_le_mul_left ε.den (list_scheduling pos greedy most)
  have live := (loose costs).makespan_pos (s := s) (by rwa [loose_work])
  have near := speedup_near (x := p) (y := 1) (n := costs.sum) gap (by decide) live (by
    rw [Nat.mul_add] at time
    rw [Nat.mul_one,Nat.succ_mul,Nat.mul_assoc]
    omega)
  have one : (1-ε)*(p : Rat)/((1 : Nat) : Rat) = (1-ε)*(p : Rat) := by
    rw [show ((1 : Nat) : Rat) = 1 from rfl,Rat.div_def]
    grind
  rwa [one] at near

/-- **The number of frames is a ceiling** as long as a frame is decoded by one worker. If the
    whole stream costs at most as much as m frames like one of its own, no number of workers is
    more than m times as fast as one. -/
theorem frames_ceiling (ok : (loose costs).Valid p s) (mem : c ∈ costs)
    (few : costs.sum ≤ m*c) : speedup costs.sum ((loose costs).makespan s) ≤ (m : Rat) := by
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have law := (loose costs).chain_law ok (path := [i])
    (fun j here => by cases List.mem_singleton.mp here;exact List.mem_range.mpr lt) trivial
  have cost : ([i].map (loose costs).cost).sum = costs[i] := by simp [loose,lt]
  rw [cost] at law
  have bound := speedup_most (x := m) (y := 1) (n := costs.sum)
    (t := (loose costs).makespan s) (by decide)
    (by rw [Nat.one_mul];exact Nat.le_trans few (Nat.mul_le_mul_left m law))
  have one : ((m : Nat) : Rat)/((1 : Nat) : Rat) = (m : Rat) := by
    rw [show ((1 : Nat) : Rat) = 1 from rfl,Rat.div_def]
    grind
  rwa [one] at bound

end RCompress.Workers
