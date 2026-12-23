import RCompress.Algorithms.NewestIndex
import RCompress.Core.PlaceBytes

/-!
Segments of one input that are encoded by several jobs.

An encoder maps the bytes in front of a segment and the segment to a piece of output,
which is a list of tokens, bits or bytes. It is local when the last W bytes in front of
the segment are enough. Nothing else passes from one segment to the next.

A job gets some consecutive segments and the last W input bytes in front of them. It
does not wait for any other job. For every division of the segments into jobs the joined
pieces are the output of the serial encoder. The number of jobs leaves no trace.

The pieces are lists. How long a job takes is not modelled here.
-/
namespace RCompress.Segments
open LZ LZ.Newest Wire

variable {S α : Type} {W : Nat} {bytes : S → Bytes} {enc : Bytes → S → List α} {h : Bytes}

/-- The last W bytes in front of a segment decide what the encoder writes for it. -/
def Local (W : Nat) (enc : Bytes → S → List α) : Prop := ∀ h s, enc (retain W h) s = enc h s

theorem local_iff : Local W enc ↔ ∃ f : Bytes → S → List α, ∀ h s, enc h s = f (retain W h) s := by
  constructor
  · intro near
    exact ⟨enc,fun h s => (near h s).symm⟩
  · rintro ⟨f,eq⟩ h s
    have twice : retain W (retain W h) = retain W h := by simpa using retain_append W h []
    rw [eq,eq,twice]

/-- Encode segments one after the other. Every segment sees all bytes in front of it. -/
def serial (bytes : S → Bytes) (enc : Bytes → S → List α) (h : Bytes) : List S → List α
  | [] => []
  | s::ss => enc h s ++ serial bytes enc (h++bytes s) ss

/-- The input bytes of some segments. -/
def input (bytes : S → Bytes) (ss : List S) : Bytes := (ss.map bytes).flatten

theorem serial_append (bytes : S → Bytes) (enc : Bytes → S → List α) (h : Bytes)
    (ss ts : List S) : serial bytes enc h (ss++ts) =
      serial bytes enc h ss ++ serial bytes enc (h++input bytes ss) ts := by
  induction ss generalizing h with
  | nil => simp [serial,input]
  | cons s ss ih => simp [serial,ih,input]

/-- A job that starts with the last W bytes writes what the serial encoder writes. -/
theorem serial_retain (near : Local W enc) (h : Bytes) (ss : List S) :
    serial bytes enc (retain W h) ss = serial bytes enc h ss := by
  induction ss generalizing h with
  | nil => rfl
  | cons s ss ih => rw [serial,serial,near,← ih,retain_append,ih]

/-- The pieces of all jobs. A job is a list of consecutive segments. It gets the last W
    bytes of the input in front of its first segment. -/
def jobs (W : Nat) (bytes : S → Bytes) (enc : Bytes → S → List α) (h : Bytes) :
    List (List S) → List (List α)
  | [] => []
  | g::gs => serial bytes enc (retain W h) g :: jobs W bytes enc (h++input bytes g) gs

/-- A job is a function of the input. No output of another job is needed. -/
theorem jobs_get (W : Nat) (bytes : S → Bytes) (enc : Bytes → S → List α) (h : Bytes)
    (gs : List (List S)) (k : Nat) : (jobs W bytes enc h gs)[k]? =
      gs[k]?.map (serial bytes enc (retain W (h++input bytes (gs.take k).flatten))) := by
  induction gs generalizing h k with
  | nil => rfl
  | cons g gs ih =>
    cases k with
    | zero => simp [jobs,input]
    | succ k =>
      rw [jobs,List.getElem?_cons_succ,ih,List.getElem?_cons_succ,List.take_succ_cons,
        List.flatten_cons]
      simp only [input,List.map_append,List.flatten_append,List.append_assoc]

/-- **Joined segments are the serial stream**, for every division of the segments into
    jobs. -/
theorem jobs_serial (near : Local W enc) (h : Bytes) (gs : List (List S)) :
    (jobs W bytes enc h gs).flatten = serial bytes enc h gs.flatten := by
  induction gs generalizing h with
  | nil => rfl
  | cons g gs ih =>
    rw [jobs,List.flatten_cons,ih,serial_retain near,List.flatten_cons,serial_append]

/-- Two divisions of the same segments give the same output. One job is one of them. -/
theorem jobs_count (near : Local W enc) (h : Bytes) {gs gs' : List (List S)}
    (same : gs.flatten = gs'.flatten) :
    (jobs W bytes enc h gs).flatten = (jobs W bytes enc h gs').flatten := by
  rw [jobs_serial near,jobs_serial near,same]

/-! ## Bits and bytes in one buffer -/

/-- **Any completion order gives the serial bytes.** The pieces are bits. Every job writes
    its piece at the sum of the bit lengths in front of it into a zero buffer, and the
    buffers are combined by OR. `front` is what the stream begins with. -/
theorem jobs_pack {enc : Bytes → S → Bits} (near : Local W enc) (front : Bits) (h : Bytes)
    (gs : List (List S)) {done : List (Nat × Bits)}
    (perm : done.Perm (offsets 0 (front::jobs W bytes enc h gs))) :
    (done.map fun x => embed x.1 x.2).foldl orBytes [] =
      pack (front++serial bytes enc h gs.flatten) := by
  rw [pack_jobs perm,List.flatten_cons,jobs_serial near]

/-- Pieces of whole bytes are written into one buffer in any order. -/
theorem jobs_place {enc : Bytes → S → Bytes} (near : Local W enc) (h : Bytes)
    (gs : List (List S)) {done : List (Nat × Bytes)}
    (perm : done.Perm (starts 0 (jobs W bytes enc h gs))) {buf : Bytes}
    (room : buf.length = (serial bytes enc h gs.flatten).length) :
    placeAll buf done = serial bytes enc h gs.flatten := by
  rw [← jobs_serial near h gs] at room ⊢
  exact place_exact perm room

/-! ## Pieces that depend on their bit position -/

/-- Uncompressed bytes begin at a byte boundary. Their piece has fill bits in front that
    depend on the position where the piece is written. -/
def serialAt (bytes : S → Bytes) (enc : Bytes → S → Nat → Bits) (h : Bytes) (pos : Nat) :
    List S → Bits
  | [] => []
  | s::ss => enc h s pos ++ serialAt bytes enc (h++bytes s) (pos+(enc h s pos).length) ss

/-- A job returns its piece as a function of the position. -/
def jobsAt (W : Nat) (bytes : S → Bytes) (enc : Bytes → S → Nat → Bits) (h : Bytes) :
    List (List S) → List (Nat → Bits)
  | [] => []
  | g::gs => (fun pos => serialAt bytes enc (retain W h) pos g) ::
      jobsAt W bytes enc (h++input bytes g) gs

/-- Positions are sums of piece lengths. A piece is fixed once the pieces in front of it
    have their lengths. -/
def joinAt : Nat → List (Nat → Bits) → Bits
  | _, [] => []
  | pos, f::fs => f pos ++ joinAt (pos+(f pos).length) fs

theorem serialAt_append (bytes : S → Bytes) (enc : Bytes → S → Nat → Bits) (h : Bytes)
    (pos : Nat) (ss ts : List S) : serialAt bytes enc h pos (ss++ts) =
      serialAt bytes enc h pos ss ++ serialAt bytes enc (h++input bytes ss)
        (pos+(serialAt bytes enc h pos ss).length) ts := by
  induction ss generalizing h pos with
  | nil => simp [serialAt,input]
  | cons s ss ih => simp [serialAt,ih,input,Nat.add_assoc]

theorem serialAt_retain {enc : Bytes → S → Nat → Bits}
    (near : ∀ h s, enc (retain W h) s = enc h s) (h : Bytes) (pos : Nat) (ss : List S) :
    serialAt bytes enc (retain W h) pos ss = serialAt bytes enc h pos ss := by
  induction ss generalizing h pos with
  | nil => rfl
  | cons s ss ih => rw [serialAt,serialAt,near,← ih,retain_append,ih]

/-- **The join with fill bits is the serial stream** as well. -/
theorem jobsAt_serial {enc : Bytes → S → Nat → Bits}
    (near : ∀ h s, enc (retain W h) s = enc h s) (h : Bytes) (pos : Nat) (gs : List (List S)) :
    joinAt pos (jobsAt W bytes enc h gs) = serialAt bytes enc h pos gs.flatten := by
  induction gs generalizing h pos with
  | nil => rfl
  | cons g gs ih =>
    rw [jobsAt,joinAt,ih,serialAt_retain near,List.flatten_cons,serialAt_append]

/-! ## Encoders on the canonical finder -/

/-- An encoder whose tables hold the newest positions of the whole input so far. `write` is
    any function of the segment and of what the finder offers at its bytes. -/
def onFinder (K W : Nat) (hash : Bytes → Nat) (bytes : S → Bytes)
    (write : S → (Nat → Sight) → List α) (h : Bytes) (s : S) : List α :=
  write s (sight K W hash h (bytes s))

theorem onFinder_local (K W : Nat) (hash : Bytes → Nat) (bytes : S → Bytes)
    (write : S → (Nat → Sight) → List α) : Local W (onFinder K W hash bytes write) :=
  fun h s => by rw [onFinder,onFinder,sight_window]

/-- **Parallel encoding is serial encoding.** The serial encoder fills its table with all
    input bytes so far, a job with the last W bytes in front of it. The parse and the
    writer are arbitrary. -/
theorem finder_jobs (K W : Nat) (hash : Bytes → Nat) (bytes : S → Bytes)
    (write : S → (Nat → Sight) → List α) (h : Bytes) (gs : List (List S)) :
    (jobs W bytes (onFinder K W hash bytes write) h gs).flatten =
      serial bytes (onFinder K W hash bytes write) h gs.flatten :=
  jobs_serial (onFinder_local K W hash bytes write) h gs

end RCompress.Segments
