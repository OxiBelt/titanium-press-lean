import RCompress.Core.PlaceBytes
import RCompress.Core.TreeScan

/-!
Blocks decoded by workers that know nothing about each other.

A block decoder returns the bytes that it produced and the error that ended it,
if there was one. It may fail after it has produced bytes. The serial decoder
takes the blocks in order and tests the output limit before every byte. It ends
at the first error or at the first byte that does not fit, whichever comes first
in the stream.

Workers do not know the limit that is left. The lengths and the errors of their
reports decide how long the output is and why it ends there. This holds for every
list of reports in which each one is exact for the output in front of its block.
A report of an independent block does not depend on that output. Then the
division of the blocks into runs, the order of the work and the order of the
writes have no influence.

A block header that cannot be read counts as a block that fails without bytes.
The statements are about lists of bytes. They make no claim about speed.
-/
namespace RCompress.LZ4
open Wire

variable {B E : Type} {limit used : Nat}

/-- What a worker returns. The error, if any, lies behind the bytes. -/
structure Report (E : Type) where
  bytes : Bytes
  error : Option E
  deriving Repr, DecidableEq

/-- Why the output ends before the last block does. -/
inductive Stop (E : Type) where
  | error (e : E)
  | limit
  deriving Repr, DecidableEq

/-- What the decoder of a frame returns. The bytes in front of the stop belong to it. -/
structure Result (E : Type) where
  bytes : Bytes
  stop : Option (Stop E)
  deriving Repr, DecidableEq

/-! ## The serial decoder -/

/-- Write bytes behind `out` one at a time. The flag tells that a byte did not fit. -/
def write (limit : Nat) (out : Bytes) : Bytes → Bytes × Bool
  | [] => (out,false)
  | b::bs => if out.length < limit then write limit (out++[b]) bs else (out,true)

/-- One block after another, with `out` as the output so far. A block may refer to it. -/
def serialFrom (f : Bytes → B → Report E) (limit : Nat) (out : Bytes) : List B → Result E
  | [] => ⟨out,none⟩
  | b::bs => match write limit out (f out b).bytes, (f out b).error with
    | (more,true), _ => ⟨more,some .limit⟩
    | (more,false), some e => ⟨more,some (.error e)⟩
    | (more,false), none => serialFrom f limit more bs

/-- The serial decoder of independent blocks. -/
def serial (f : B → Report E) (limit : Nat) (blocks : List B) : Result E :=
  serialFrom (fun _ => f) limit [] blocks

/-! ## Reports without a limit -/

/-- Two consecutive reports as one. Nothing counts behind an error. -/
def Report.append (a b : Report E) : Report E :=
  match a.error with
  | some _ => a
  | none => ⟨a.bytes++b.bytes,b.error⟩

/-- The report of consecutive blocks. -/
def joined (rs : List (Report E)) : Report E := rs.foldr Report.append ⟨[],none⟩

/-- A worker decodes a run of blocks up to its first error. It knows no limit. -/
def work (f : B → Report E) (run : List B) : Report E := joined (run.map f)

/-- The reports of all blocks, each one for the output of the blocks in front of it. -/
def reports (f : Bytes → B → Report E) (out : Bytes) : List B → List (Report E)
  | [] => []
  | b::bs => f out b::reports f (out++(f out b).bytes) bs

/-- The limit is applied to a finished report. -/
def Report.cut (limit : Nat) (r : Report E) : Result E :=
  if limit < r.bytes.length then ⟨r.bytes.take limit,some .limit⟩
  else ⟨r.bytes,r.error.map .error⟩

@[simp] theorem empty_append (a : Report E) : Report.append ⟨[],none⟩ a = a := rfl

@[simp] theorem append_empty (a : Report E) : a.append ⟨[],none⟩ = a := by
  obtain ⟨_,_ | _⟩ := a <;> simp [Report.append]

theorem append_assoc (a b c : Report E) : (a.append b).append c = a.append (b.append c) := by
  obtain ⟨_,_ | _⟩ := a <;> obtain ⟨_,_ | _⟩ := b <;> simp [Report.append]

theorem joined_append (rs ts : List (Report E)) :
    joined (rs++ts) = (joined rs).append (joined ts) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change r.append (joined (rs++ts)) = (r.append (joined rs)).append (joined ts)
    rw [ih,append_assoc]

/-- Runs of runs are runs. -/
theorem joined_runs (rss : List (List (Report E))) :
    joined (rss.map joined) = joined rss.flatten := by
  induction rss with
  | nil => rfl
  | cons rs rss ih =>
    rw [List.flatten_cons,joined_append,← ih]
    rfl

/-- **Reports combine in any tree.** A node may be combined as soon as its two parts are. -/
theorem tree_joined (t : TreeScan.Bracket (Report E)) :
    t.fold Report.append = joined t.leaves := by
  induction t with
  | leaf r => exact (append_empty r).symm
  | node l r lh rh => rw [TreeScan.Bracket.fold,lh,rh,TreeScan.Bracket.leaves,joined_append]

theorem write_eq {out : Bytes} (fits : out.length ≤ limit) (bs : Bytes) :
    write limit out bs = if limit < out.length+bs.length then ((out++bs).take limit,true)
      else (out++bs,false) := by
  induction bs generalizing out with
  | nil => simp [write,Nat.not_lt.mpr fits]
  | cons b bs ih =>
    rw [write,List.length_cons]
    by_cases room : out.length < limit
    · rw [ite_eq_left room,ih (by rw [List.length_append,List.length_singleton];omega),
        List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,
        show out.length+1+bs.length = out.length+(bs.length+1) by omega]
    · have full : out.length = limit := by omega
      rw [ite_eq_right room,ite_eq_left (by omega),← full,List.take_left]

theorem serial_from (f : Bytes → B → Report E) {out : Bytes} (fits : out.length ≤ limit)
    (blocks : List B) : serialFrom f limit out blocks =
      Report.cut limit (Report.append ⟨out,none⟩ (joined (reports f out blocks))) := by
  induction blocks generalizing out with
  | nil => simp [serialFrom,reports,joined,Report.append,Report.cut,Nat.not_lt.mpr fits]
  | cons b bs ih =>
    have split : joined (reports f out (b::bs)) =
        (f out b).append (joined (reports f (out++(f out b).bytes) bs)) := rfl
    rw [serialFrom,write_eq fits,split]
    generalize all : joined (reports f (out++(f out b).bytes) bs) = rest
    by_cases over : limit < out.length+(f out b).bytes.length
    · rw [ite_eq_left over]
      cases e : (f out b).error with
      | some x => simp [Report.append,e,Report.cut,over]
      | none =>
        have longer : limit < out.length+((f out b).bytes.length+rest.bytes.length) := by omega
        simp only [Report.append,e,Report.cut,List.length_append,longer,↓reduceIte]
        rw [← List.append_assoc,List.take_append_of_le_length
          (l₁ := out++(f out b).bytes) (by rw [List.length_append];omega)]
    · rw [ite_eq_right over]
      cases e : (f out b).error with
      | some x => simp [Report.append,e,Report.cut,over]
      | none =>
        dsimp only
        rw [ih (by rw [List.length_append];omega),all]
        simp [Report.append,e]

/-- The report of two pieces of a frame. The second one is behind the bytes of the first. -/
theorem joined_split (f : Bytes → B → Report E) (out : Bytes) (bs cs : List B) :
    joined (reports f out (bs++cs)) = (joined (reports f out bs)).append
      (joined (reports f (out++(joined (reports f out bs)).bytes) cs)) := by
  induction bs generalizing out with
  | nil => simp [reports,joined]
  | cons b bs ih =>
    have one (xs : List B) : joined (reports f out (b::xs)) =
        (f out b).append (joined (reports f (out++(f out b).bytes) xs)) := rfl
    rw [List.cons_append,one,one,ih,append_assoc]
    cases e : (f out b).error with
    | some x => simp [Report.append,e]
    | none => simp [Report.append,e,List.append_assoc]

/-- **A run of blocks is one larger block**, also when blocks refer to earlier output. -/
theorem serial_runs (f : Bytes → B → Report E) (limit : Nat) (runs : List (List B)) :
    serialFrom (fun out run => joined (reports f out run)) limit [] runs =
      serialFrom f limit [] runs.flatten := by
  have same (out : Bytes) (runs : List (List B)) :
      joined (reports (fun out run => joined (reports f out run)) out runs) =
        joined (reports f out runs.flatten) := by
    induction runs generalizing out with
    | nil => rfl
    | cons run runs ih =>
      rw [List.flatten_cons,joined_split,← ih]
      rfl
  rw [serial_from _ (Nat.zero_le _),serial_from _ (Nat.zero_le _),same]

/-- Independent blocks have the same reports behind every output. -/
theorem reports_alone (f : B → Report E) (out : Bytes) (blocks : List B) :
    reports (fun _ => f) out blocks = blocks.map f := by
  induction blocks generalizing out with
  | nil => rfl
  | cons b bs ih => rw [reports,ih,List.map_cons]

/-- **The limit can be applied at the end.** The serial decoder returns the joint report of
    all blocks, cut at the limit. -/
theorem serial_work (f : B → Report E) (limit : Nat) (blocks : List B) :
    serial f limit blocks = (work f blocks).cut limit := by
  rw [serial,serial_from _ (Nat.zero_le _),empty_append,reports_alone,work]

/-! ## Lengths and errors decide -/

/-- What the fold over the reports reads. -/
def Report.brief (r : Report E) : Nat × Option E := (r.bytes.length,r.error)

/-- Output length and stop of a frame, from lengths and errors alone. -/
def verdict (limit used : Nat) : List (Nat × Option E) → Nat × Option (Stop E)
  | [] => (used,none)
  | (size,error)::rest =>
    if limit < used+size then (limit,some .limit)
    else match error with
      | some e => (used+size,some (.error e))
      | none => verdict limit (used+size) rest

theorem verdict_over {size : Nat} (over : limit < used+size) (error : Option E)
    (rest : List (Nat × Option E)) :
    verdict limit used ((size,error)::rest) = (limit,some .limit) := by
  cases error <;> rw [verdict,ite_eq_left over]

theorem verdict_error {size : Nat} (fits : ¬limit < used+size) (e : E)
    (rest : List (Nat × Option E)) :
    verdict limit used ((size,some e)::rest) = (used+size,some (.error e)) := by
  rw [verdict,ite_eq_right fits]

theorem verdict_next {size : Nat} (fits : ¬limit < used+size)
    (rest : List (Nat × Option E)) :
    verdict limit used ((size,none)::rest) = verdict limit (used+size) rest := by
  rw [verdict,ite_eq_right fits]

/-- The bytes of all reports, also of those behind an error. -/
def output (rs : List (Report E)) : Bytes := (rs.map Report.bytes).flatten

/-- The result of a frame from finished reports. The fold decides how many of the
    concatenated bytes count. -/
def settle (limit : Nat) (rs : List (Report E)) : Result E :=
  let v := verdict limit 0 (rs.map Report.brief)
  ⟨(output rs).take v.1,v.2⟩

theorem verdict_joined (fits : used ≤ limit) (rs : List (Report E)) :
    verdict limit used (rs.map Report.brief) =
      if limit < used+(joined rs).bytes.length then (limit,some .limit)
      else (used+(joined rs).bytes.length,(joined rs).error.map .error) := by
  induction rs generalizing used with
  | nil => simp [verdict,joined,Nat.not_lt.mpr fits]
  | cons r rs ih =>
    have split : joined (r::rs) = r.append (joined rs) := rfl
    rw [List.map_cons,Report.brief,split]
    by_cases over : limit < used+r.bytes.length
    · rw [verdict_over over]
      cases e : r.error with
      | some x => simp [Report.append,e,over]
      | none =>
        have longer : limit < used+(r.bytes.length+(joined rs).bytes.length) := by omega
        simp only [Report.append,e,List.length_append,longer,↓reduceIte]
    · cases e : r.error with
      | some x => simp [Report.append,e,over,verdict_error over]
      | none =>
        rw [verdict_next over,ih (by omega)]
        simp only [Report.append,e,List.length_append,Nat.add_assoc]

/-- The bytes that count are the first ones of the concatenation. -/
theorem joined_prefix (rs : List (Report E)) : ∃ rest, output rs = (joined rs).bytes++rest := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    obtain ⟨rest,eq⟩ := ih
    have split : joined (r::rs) = r.append (joined rs) := rfl
    have all : output (r::rs) = r.bytes++output rs := rfl
    rw [split,all]
    cases e : r.error with
    | some x => exact ⟨output rs,by simp [Report.append,e]⟩
    | none => exact ⟨rest,by simp [Report.append,e,eq]⟩

theorem settle_joined (limit : Nat) (rs : List (Report E)) :
    settle limit rs = (joined rs).cut limit := by
  obtain ⟨rest,eq⟩ := joined_prefix rs
  rw [settle,verdict_joined (Nat.zero_le _),Nat.zero_add,eq,Report.cut]
  split
  next over => rw [List.take_append_of_le_length (by omega)]
  next => rw [List.take_left]

/-- **The fold over the reports gives the serial result.** Its bytes, its error and its
    limit are the same, for every list of blocks and every limit. The reports may depend on
    the output in front of their blocks. -/
theorem settle_reports (f : Bytes → B → Report E) (limit : Nat) (blocks : List B) :
    settle limit (reports f [] blocks) = serialFrom f limit [] blocks := by
  rw [settle_joined,serial_from f (Nat.zero_le _),empty_append]

/-- **Independent blocks.** Every worker decodes its block alone. -/
theorem settle_serial (f : B → Report E) (limit : Nat) (blocks : List B) :
    settle limit (blocks.map f) = serial f limit blocks := by
  rw [settle_joined,serial_work,work]

/-- **Runs of blocks.** Any division of the blocks among the workers gives the serial
    result. -/
theorem runs_serial (f : B → Report E) (limit : Nat) (runs : List (List B)) :
    settle limit (runs.map (work f)) = serial f limit runs.flatten := by
  have eq : runs.map (work f) = (runs.map (List.map f)).map joined := by
    rw [List.map_map]
    rfl
  rw [settle_joined,serial_work,eq,joined_runs,work,List.map_flatten]

/-! ## Reports that are not needed -/

/-- Reports behind the stop have no influence. Their workers may be cancelled. -/
theorem verdict_enough {xs : List (Nat × Option E)} {n : Nat} {s : Stop E}
    (stop : verdict limit used xs = (n,some s)) (more : List (Nat × Option E)) :
    verdict limit used (xs++more) = (n,some s) := by
  induction xs generalizing used with
  | nil => cases stop
  | cons x xs ih =>
    obtain ⟨size,error⟩ := x
    rw [List.cons_append]
    by_cases over : limit < used+size
    · rw [verdict_over over] at stop ⊢
      exact stop
    · cases error with
      | some e =>
        rw [verdict_error over] at stop ⊢
        exact stop
      | none =>
        rw [verdict_next over] at stop ⊢
        exact ih stop

/-- **The first stop ends the work.** Whatever the later reports are, the result stays the same. -/
theorem settle_enough {rs : List (Report E)} {s : Stop E}
    (stop : (settle limit rs).stop = some s) (more : List (Report E)) :
    settle limit (rs++more) = settle limit rs := by
  rw [settle_joined] at stop ⊢
  rw [settle_joined,joined_append]
  generalize joined rs = r at stop ⊢
  obtain ⟨bytes,error⟩ := r
  cases error with
  | some e => rfl
  | none =>
    by_cases over : limit < bytes.length
    · have longer : limit < bytes.length+(joined more).bytes.length := by omega
      simp only [Report.append,Report.cut,List.length_append,over,longer,↓reduceIte]
      rw [List.take_append_of_le_length (by omega)]
    · simp [Report.cut,over] at stop

/-- A worker may stop behind the first byte that exceeds the limit of the whole frame. -/
def Report.capped (limit : Nat) (r : Report E) : Report E :=
  if limit < r.bytes.length then ⟨r.bytes.take (limit+1),none⟩ else r

theorem capped_brief (r : Report E) (used : Nat) (rest : List (Nat × Option E)) :
    verdict limit used ((r.capped limit).brief::rest) =
      verdict limit used (r.brief::rest) := by
  unfold Report.capped
  split
  next over =>
    rw [Report.brief,Report.brief,verdict_over (by rw [List.length_take];omega),
      verdict_over (by omega)]
  next => rfl

/-- **Capped workers change nothing**, although a capped report does not say how long its
    run is or whether it fails. -/
theorem settle_capped (limit : Nat) (rs : List (Report E)) :
    settle limit (rs.map (Report.capped limit)) = settle limit rs := by
  have near (a x : Bytes) (le : limit ≤ a.length) : (a++x).take limit = a.take limit :=
    List.take_append_of_le_length le
  have same (front : Bytes) (rs : List (Report E)) :
      let v := verdict limit front.length (rs.map Report.brief)
      verdict limit front.length ((rs.map (Report.capped limit)).map Report.brief) = v ∧
        (front++output (rs.map (Report.capped limit))).take v.1 =
          (front++output rs).take v.1 := by
    induction rs generalizing front with
    | nil => exact ⟨rfl,rfl⟩
    | cons r rs ih =>
      have own : output ((r::rs).map (Report.capped limit)) =
          (r.capped limit).bytes++output (rs.map (Report.capped limit)) := rfl
      have all : output (r::rs) = r.bytes++output rs := rfl
      dsimp only
      rw [own,all,List.map_cons,List.map_cons,List.map_cons,capped_brief]
      by_cases over : limit < r.bytes.length
      · rw [Report.brief,verdict_over (by omega),verdict_over (by omega),Report.capped,
          ite_eq_left over]
        refine ⟨rfl,?_⟩
        dsimp only
        rw [← List.append_assoc,← List.append_assoc,
          near (front++r.bytes.take (limit+1)) _ (by
            rw [List.length_append,List.length_take];omega),
          near (front++r.bytes) _ (by rw [List.length_append];omega),
          List.take_append,List.take_append,List.take_take,Nat.min_eq_left (by omega)]
      · rw [Report.capped,ite_eq_right over,Report.brief,← List.append_assoc,
          ← List.append_assoc]
        by_cases far : limit < front.length+r.bytes.length
        · rw [verdict_over far,verdict_over far]
          refine ⟨rfl,?_⟩
          dsimp only
          rw [near (front++r.bytes) _ (by rw [List.length_append];omega),
            near (front++r.bytes) _ (by rw [List.length_append];omega)]
        · cases r.error with
          | none =>
            rw [verdict_next far,verdict_next far,← List.length_append]
            exact ih _
          | some e =>
            rw [verdict_error far,verdict_error far,← List.length_append]
            refine ⟨rfl,?_⟩
            dsimp only
            rw [List.take_left,List.take_left]
  obtain ⟨one,two⟩ := same [] rs
  simp only [List.nil_append,List.length_nil] at one two
  rw [settle,settle,one,two]

/-- **A chain over capped reports is the serial decoder.** It stops at the first report that does
    not fit, so no later one needs the bytes that are missing in it. -/
theorem serial_capped (f : Bytes → B → Report E) {out : Bytes} (fits : out.length ≤ limit)
    (blocks : List B) : serialFrom (fun out b => (f out b).capped limit) limit out blocks =
      serialFrom f limit out blocks := by
  induction blocks generalizing out with
  | nil => rfl
  | cons b bs ih =>
    rw [serialFrom,serialFrom,write_eq fits,write_eq fits,Report.capped]
    by_cases over : limit < (f out b).bytes.length
    · rw [ite_eq_left over,ite_eq_left (by rw [List.length_take];omega),ite_eq_left (by omega)]
      dsimp only
      rw [List.take_append,List.take_append,List.take_take,Nat.min_eq_left (by omega)]
    · rw [ite_eq_right over]
      by_cases far : limit < out.length+(f out b).bytes.length
      · rw [ite_eq_left far]
      · rw [ite_eq_right far]
        cases (f out b).error with
        | some e => rfl
        | none => exact ih (by rw [List.length_append];omega)

/-! ## Reports and bytes in any order -/

/-- The jobs with their numbers. -/
def numbered : Nat → List (Report E) → List (Nat × Report E)
  | _, [] => []
  | i, r::rs => (i,r)::numbered (i+1) rs

theorem numbered_later {i : Nat} {rs : List (Report E)} {x : Nat × Report E}
    (mem : x ∈ numbered i rs) : i ≤ x.1 := by
  induction rs generalizing i with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (ih later)

theorem numbered_apart {i : Nat} {rs : List (Report E)} {x y : Nat × Report E}
    (hx : x ∈ numbered i rs) (hy : y ∈ numbered i rs) : x = y ∨ x.1 ≠ y.1 := by
  induction rs generalizing i with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp hx with rfl | lx <;> rcases List.mem_cons.mp hy with rfl | ly
    · exact .inl rfl
    · exact .inr (Nat.ne_of_lt (numbered_later ly))
    · exact .inr (Nat.ne_of_gt (numbered_later lx))
    · exact ih lx ly

/-- Every worker puts its report into the slot of its job. -/
def deliver (slots : List (Option (Report E))) (arrived : List (Nat × Report E)) :
    List (Option (Report E)) := arrived.foldl (fun s x => s.set x.1 (some x.2)) slots

theorem deliver_order (front : List (Option (Report E))) (rs : List (Report E)) :
    deliver (front++List.replicate rs.length none) (numbered front.length rs) =
      front++rs.map some := by
  induction rs generalizing front with
  | nil => rfl
  | cons r rs ih =>
    have next := ih (front++[some r])
    rw [List.length_append,List.length_singleton,List.append_assoc,List.append_assoc] at next
    rw [deliver,numbered,List.foldl_cons,List.length_cons,List.replicate_succ]
    dsimp only
    rw [List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self,List.set_cons_zero]
    exact next

/-- **The order in which reports arrive does not matter.** -/
theorem deliver_any {rs : List (Report E)} {arrived : List (Nat × Report E)}
    (perm : arrived.Perm (numbered 0 rs)) :
    deliver (List.replicate rs.length none) arrived = rs.map some := by
  refine Eq.trans ?_ (deliver_order [] rs)
  refine perm.foldl_eq' (fun x hx y hy s => ?_) _
  rcases numbered_apart (perm.mem_iff.mp hx) (perm.mem_iff.mp hy) with rfl | apart
  · rfl
  · exact List.set_comm _ _ apart

/-- Pieces that are written in any order into a buffer that is too short leave the
    beginning of their concatenation. The limit needs no rule for the writers. -/
theorem place_clipped {pieces : List Bytes} {jobs : List (Nat × Bytes)}
    (perm : jobs.Perm (starts 0 pieces)) {buf : Bytes}
    (short : buf.length ≤ pieces.flatten.length) :
    placeAll buf jobs = pieces.flatten.take buf.length := by
  have one (b : Bytes) (n o : Nat) (piece : Bytes) :
      (place b o piece).take n = place (b.take n) o piece := by
    apply List.ext_getElem?
    intro i
    rw [place_get,List.getElem?_take,List.getElem?_take,place_get]
    split <;> simp
  have all (b : Bytes) (n : Nat) (jobs : List (Nat × Bytes)) :
      (placeAll b jobs).take n = placeAll (b.take n) jobs := by
    induction jobs generalizing b with
    | nil => rfl
    | cons j jobs ih =>
      rw [placeAll,List.foldl_cons,placeAll,List.foldl_cons,← one]
      exact ih _
  have whole := place_exact (buf := buf++List.replicate (pieces.flatten.length-buf.length) 0)
    perm (by rw [List.length_append,List.length_replicate];omega)
  rw [← whole,all,List.take_left]

/-- **The bytes of all reports can be written in any order.** The buffer has the length that
    the fold computes, and it ends as the output of the frame. -/
theorem settle_placed {rs : List (Report E)} {jobs : List (Nat × Bytes)} {buf : Bytes}
    (writes : jobs.Perm (starts 0 (rs.map Report.bytes)))
    (room : buf.length = (verdict limit 0 (rs.map Report.brief)).1) :
    settle limit rs = ⟨placeAll buf jobs,(verdict limit 0 (rs.map Report.brief)).2⟩ := by
  have short : buf.length ≤ (rs.map Report.bytes).flatten.length := by
    obtain ⟨rest,eq⟩ := joined_prefix rs
    have len := congrArg List.length eq
    rw [output,List.length_append] at len
    rw [room,verdict_joined (Nat.zero_le _),len]
    split <;> dsimp only <;> omega
  rw [settle,place_clipped writes short,room]
  rfl

/-- **A frame decoded by many workers.** The blocks are divided into runs in any way. The
    reports arrive in any order, and the bytes are written in any order. The buffer has
    the length that the fold computes. It ends as the output of the serial decoder, and
    the fold finds the same stop. -/
theorem frame_workers {f : B → Report E} {runs : List (List B)}
    {arrived : List (Nat × Report E)} {jobs : List (Nat × Bytes)} {buf : Bytes}
    {rs : List (Report E)}
    (reports : arrived.Perm (numbered 0 (runs.map (work f))))
    (slots : deliver (List.replicate runs.length none) arrived = rs.map some)
    (writes : jobs.Perm (starts 0 (rs.map Report.bytes)))
    (room : buf.length = (verdict limit 0 (rs.map Report.brief)).1) :
    serial f limit runs.flatten =
      ⟨placeAll buf jobs,(verdict limit 0 (rs.map Report.brief)).2⟩ := by
  have found := deliver_any reports
  rw [List.length_map,slots] at found
  have same : rs = runs.map (work f) := by
    have back := congrArg (List.filterMap id) found
    simpa using back
  rw [← settle_placed writes room,same,runs_serial]

/-! ## Checksums of the blocks -/

/-- A checksum of the stored bytes of each block needs no order at all. -/
theorem sums_any {C : Type} (sum : B → C) {jobs blocks : List B} (perm : jobs.Perm blocks) :
    (jobs.map sum).Perm (blocks.map sum) := perm.map sum

end RCompress.LZ4
