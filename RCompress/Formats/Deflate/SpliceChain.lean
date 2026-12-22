import RCompress.Formats.Deflate.SpliceJoin

/-!
Bit-level join of complete payloads whose right operand may copy from the left
output, as when each job of one run compresses its chunk with the preceding
window as a preset dictionary. The result has no filler block between jobs.
The right payload must have been produced against the true preceding bytes; the
join checks distances against the amount of history, not against its contents.
Checksums and containers are not modelled, and nothing is claimed about speed.
-/
namespace RCompress.Deflate.Splice
open Wire LZ

/-- Payloads of consecutive jobs: each is a complete stream for its own input given
    everything before it. -/
inductive Jobs (r : Dynamic.Rule) (w : Nat) : Bytes → List Bytes → Bytes → Prop
  | one {h x a} : Stream r w h x a → Jobs r w h [a] x
  | more {h x y a rest} : Stream r w h x a → Jobs r w (h++x) rest y →
      Jobs r w h (a::rest) (x++y)

variable {r : Dynamic.Rule} {w k : Nat} {a b out h x y raw : Bytes}
    {ps qs : List Piece} {s t : Credit.Span} {payloads : List Bytes}

/-- The right operand may copy from the left output and from the earlier history. -/
theorem Emits.chain (left : Emits r w h x ps) (right : Emits r w (h++x) y qs) :
    Emits r w h (x++y) (ps++qs) := by
  obtain ⟨_,path,ok⟩ := left
  obtain ⟨_,rest,next⟩ := right
  exact ⟨_,path.append rest,expands_append.mpr ⟨_,_,ok,next,rfl⟩⟩

/-- A payload is a stream against a history exactly when it is one against the last
    window of it. -/
theorem stream_trim : Stream r w (truncate w h) x a ↔ Stream r w h x a := by
  simp only [Stream,Live.equivalent,truncate,expands_trim]

/-- Join in which the right payload was compressed after the left one. -/
def chain (r : Dynamic.Rule) (w base k : Nat) (a b : Bytes) : Option Bytes := do
  let (as,s) ← rawRead r w base k a
  let (bs,_) ← rawRead r w (base+s.size) (k-s.size) b
  return output (as++bs)

theorem Accept.follow (left : Accept r w h a ps s x) :
    rawRead r w (h.length+s.size) k b = rawRead r w (h++x).length k b := by
  rw [List.length_append,left.actual.2.2.2]

theorem chain_merged (left : Accept r w h a ps s x) (right : Accept r w (h++x) b qs t y) :
    Stream r w h (x++y) (output (ps++qs)) := by
  rw [written]
  exact (left.actual.2.1.chain right.actual.2.1).stream (by simp [left.actual.2.2.1])

theorem chain_size (left : Accept r w h a ps s x) (right : Accept r w (h++x) b qs t y) :
    (output (ps++qs)).length + result ps qs = a.length+b.length := by
  rw [written,left.length,right.length]
  exact joined ps qs

/-- An accepted pair is one stream, and the joint saves at most one byte. -/
theorem chain_sound (ok : chain r w h.length k a b = some out) :
    ∃ x y, Stream r w h x a ∧ Stream r w (h++x) y b ∧ (x++y).length ≤ k ∧
      Stream r w h (x++y) out ∧
      (out.length = a.length+b.length ∨ out.length+1 = a.length+b.length) := by
  obtain ⟨⟨as,s⟩,l,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨bs,t⟩,g,done⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨x,left,le⟩ := recognized.mp l
  obtain ⟨y,right,lim⟩ := recognized.mp (left.follow.symm.trans g)
  cases done
  refine ⟨x,y,left.actual.1,right.actual.1,?_,chain_merged left right,?_⟩
  · have := left.actual.2.2.2;rw [List.length_append];omega
  · have price := chain_size left right
    unfold result at price
    split at price <;> omega

/-- Every pair of consecutive payloads within the limit is joined. -/
theorem chain_complete (left : Stream r w h x a) (right : Stream r w (h++x) y b)
    (le : (x++y).length ≤ k) :
    ∃ out, chain r w h.length k a b = some out ∧ Stream r w h (x++y) out := by
  rw [List.length_append] at le
  obtain ⟨as,s,read,ok⟩ := runs left (k := k) (by omega)
  have len := ok.actual.2.2.2
  obtain ⟨bs,t,read2,next⟩ := runs right (k := k-s.size) (by omega)
  exact ⟨_,by simp only [chain,read,Option.bind_eq_bind,Option.bind_some,
    ok.follow.trans read2,Option.pure_def],chain_merged ok next⟩

theorem chain_possible : (∃ out, chain r w h.length k a b = some out) ↔
    ∃ x y, Stream r w h x a ∧ Stream r w (h++x) y b ∧ (x++y).length ≤ k := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨_,_,a,b,le,_⟩ := chain_sound ok
    exact ⟨_,_,a,b,le⟩
  · rintro ⟨_,_,a,b,le⟩
    obtain ⟨_,hit,_⟩ := chain_complete a b le
    exact ⟨_,hit⟩

/-- The dictionary form: the right job saw only the last window before its input. -/
theorem chain_window (left : Stream r w h x a) (right : Stream r w (truncate w (h++x)) y b)
    (le : (x++y).length ≤ k) :
    ∃ out, chain r w h.length k a b = some out ∧ Stream r w h (x++y) out :=
  chain_complete left (stream_trim.mp right) le

theorem Accept.prepend (ok : Accept r w h raw ps s x) (g : Bytes) :
    Accept r w (g++h) raw ps s x := by
  obtain ⟨⟨_,_,layout,short,valid,eq⟩⟩ := ok
  exact ⟨_,_,layout,short,Splice.prepend valid g,eq⟩

/-- `chain` accepts everything `join` accepts, with the same bytes. -/
theorem join_chain (ok : join r w h.length k a b = some out) :
    chain r w h.length k a b = some out := by
  obtain ⟨⟨as,s⟩,l,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨bs,t⟩,g,done⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨x,left,_⟩ := recognized.mp l
  obtain ⟨y,right,lim⟩ := (recognized (h := [])).mp g
  have later := right.prepend (h++x)
  rw [List.append_nil] at later
  have read := left.follow.trans (recognized.mpr ⟨_,later,lim⟩)
  exact Option.bind_eq_some_iff.mpr ⟨_,l,Option.bind_eq_some_iff.mpr ⟨_,read,done⟩⟩

/-- Pieces of all payloads in order, each read after the output of the earlier ones. -/
def gather (r : Dynamic.Rule) (w : Nat) : Nat → Nat → List Bytes → Option (List Piece)
  | _, _, [] => some []
  | base, k, a::rest => do
    let (ps,s) ← rawRead r w base k a
    let qs ← gather r w (base+s.size) (k-s.size) rest
    return ps++qs

/-- Join of all payloads of one run by a single writer. -/
def chainAll (r : Dynamic.Rule) (w base k : Nat) (payloads : List Bytes) : Option Bytes :=
  if payloads = [] then none else (gather r w base k payloads).map output

/-- Every joint saves zero or one byte against the byte-padded payloads. -/
theorem gather_complete (jobs : Jobs r w h payloads x) (le : x.length ≤ k) :
    ∃ ps, gather r w h.length k payloads = some ps ∧ ps ≠ [] ∧ Emits r w h x ps ∧
      price ps ≤ (payloads.map List.length).sum ∧
      (payloads.map List.length).sum < price ps + payloads.length := by
  induction jobs generalizing k with
  | one ok =>
    obtain ⟨ps,s,read,full⟩ := runs ok le
    refine ⟨ps,by simp [gather,read],full.actual.2.2.1,full.actual.2.1,?_⟩
    simp [full.length]
  | @more h x y a rest ok _ ih =>
    rw [List.length_append] at le
    obtain ⟨ps,s,read,full⟩ := runs ok (k := k) (by omega)
    have len := full.actual.2.2.2
    obtain ⟨qs,more,_,emits,low,high⟩ := ih (k := k-s.size) (by omega)
    rw [List.length_append,← len] at more
    refine ⟨ps++qs,by simp [gather,read,more],by simp [full.actual.2.2.1],
      full.actual.2.1.chain emits,?_⟩
    have eq := joined ps qs
    have size := full.length
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    split at eq <;> omega

theorem gather_sound (ne : payloads ≠ []) (ok : gather r w h.length k payloads = some ps) :
    ∃ x, Jobs r w h payloads x ∧ x.length ≤ k := by
  induction payloads generalizing h k ps with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨⟨as,s⟩,l,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨qs,g,_⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨x,left,le⟩ := recognized.mp l
    have len := left.actual.2.2.2
    by_cases nil : rest = []
    · subst nil
      exact ⟨x,.one left.actual.1,le⟩
    · rw [len,← List.length_append] at g
      obtain ⟨y,jobs,lim⟩ := ih nil g
      exact ⟨x++y,.more left.actual.1 jobs,by rw [List.length_append];omega⟩

/-- The payloads of all jobs of a run are joined into one stream for the whole input. -/
theorem chainAll_complete (jobs : Jobs r w h payloads x) (le : x.length ≤ k) :
    ∃ out, chainAll r w h.length k payloads = some out ∧ Stream r w h x out ∧
      out.length ≤ (payloads.map List.length).sum ∧
      (payloads.map List.length).sum < out.length + payloads.length := by
  obtain ⟨ps,read,ne,emits,size⟩ := gather_complete jobs le
  have full : payloads ≠ [] := by cases jobs <;> simp
  refine ⟨output ps,by simp [chainAll,full,read],?_⟩
  rw [written]
  exact ⟨emits.stream ne,size⟩

/-- Whatever is accepted is a sequence of consecutive jobs, and the output is their stream. -/
theorem chainAll_sound (ok : chainAll r w h.length k payloads = some out) :
    ∃ x, Jobs r w h payloads x ∧ x.length ≤ k ∧ Stream r w h x out := by
  have run := ok
  unfold chainAll at run
  split at run
  next => contradiction
  next ne =>
    obtain ⟨_,read,_⟩ := Option.map_eq_some_iff.mp run
    obtain ⟨x,jobs,le⟩ := gather_sound ne read
    obtain ⟨_,hit,stream,_⟩ := chainAll_complete jobs le
    cases ok.symm.trans hit
    exact ⟨x,jobs,le,stream⟩

/-- The dictionary form of a job: it saw only the last window before its input. -/
theorem Jobs.window (one : Stream r w (truncate w h) x a) (rest : Jobs r w (h++x) payloads y) :
    Jobs r w h (a::payloads) (x++y) :=
  .more (stream_trim.mp one) rest

end RCompress.Deflate.Splice
