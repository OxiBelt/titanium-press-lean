import RCompress.Core.Restarts
import RCompress.Formats.Zstd.Parallel.Decoder

/-!
Encoder segments of one Zstandard frame.

An encoder may start over at the beginning of a segment. It then uses no table and no
repeat offset that was set in front of the segment, and it copies from the last L bytes
only. The decoder does not start over: at the same place its tables and offsets still
hold older values. This module proves that the segment does not notice.

The segments of any number of jobs therefore join to one frame: the header, the blocks of
all jobs in order and the flag of the last block. No byte is added at a joint.
-/
namespace RCompress.Zstd.Parallel
open Wire LZ LZ.Shared

variable {c : Context} {h out : Bytes} {bs : List Block} {k : Nat}

/-! ## Offsets that were set inside the segment -/

/-- No copy uses an offset that was set in front of the group. -/
def settled (is : List (Item Origin)) : Bool := is.all fun
  | .copy (.known _) _ => true
  | .copy _ _ => false
  | .lits _ => true

theorem settled_cons (i : Item Origin) (is : List (Item Origin)) :
    settled (i::is) = true ↔ settled [i] = true ∧ settled is = true := by
  simp [settled]

theorem settled_copy (o : Origin) (n : Nat) :
    settled [.copy o n] = true ↔ ∃ d, o = .known d := by
  cases o <;> simp [settled]

/-- The distances of a group are the same for all offsets in front of it exactly when it
    uses none of these offsets. -/
theorem settled_iff {is : List (Item Origin)} :
    settled is = true ↔ ∀ r r', located r is = located r' is := by
  induction is with
  | nil => simp [settled,located]
  | cons i is ih =>
    rw [settled_cons,ih]
    have split (r : Repeats) : located r (i::is) = i.map (Origin.value r)::located r is := rfl
    simp only [split,List.cons.injEq,forall_and]
    refine and_congr_left' ?_
    cases i with
    | lits xs => simp [settled,Item.map]
    | copy o n =>
      rw [settled_copy]
      constructor
      · rintro ⟨d,rfl⟩ r r'
        rfl
      · intro same
        have := same ⟨0,0,0⟩
        cases o with
        | known d => exact ⟨d,rfl⟩
        | first m => have := this ⟨m+1,m+1,m+1⟩;simp [Item.map,Origin.value] at this
        | second m => have := this ⟨m+1,m+1,m+1⟩;simp [Item.map,Origin.value] at this
        | third m => have := this ⟨m+1,m+1,m+1⟩;simp [Item.map,Origin.value] at this

theorem step_least {e f : Effect} {l v d : Nat} (got : Fate.step e l v = some f)
    (known : f.first = .known d) : f.least = e.least := by
  unfold Fate.step at got
  split at got
  · contradiction
  split at got
  · cases got;rfl
  dsimp only at got
  generalize (if l = 0 then v+1 else v) = slot at got
  split at got
  · cases got;rfl
  split at got
  · cases got;rfl
  split at got
  · cases got;rfl
  obtain ⟨need,ok,rfl⟩ := Option.map_eq_some_iff.mp got
  cases first : e.first with
  | known n =>
    rw [first,Effect.demand] at ok
    split at ok
    · cases ok
      simp [Effect.both,nothing]
    · contradiction
  | _ m => simp [first,Origin.less] at known

/-- A group that uses its own offsets asks for nothing in front of it. -/
theorem settle_least {e f : Effect} {is : List (Item Sequence)} {js : List (Item Origin)}
    (got : settle symbolic e is = some (js,f)) (own : settled js = true) :
    f.least = e.least := by
  induction is generalizing e js with
  | nil => cases got;rfl
  | cons i is ih =>
    cases i with
    | lits xs =>
      obtain ⟨x,later,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq
      exact ih later ((settled_cons ..).mp own).2
    | copy q n =>
      obtain ⟨y,one,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨x,later,eq⟩ := Option.map_eq_some_iff.mp more
      cases eq
      obtain ⟨u,step,eq⟩ := Option.map_eq_some_iff.mp one
      cases eq
      obtain ⟨here,rest⟩ := (settled_cons ..).mp own
      obtain ⟨d,known⟩ := (settled_copy ..).mp here
      rw [ih later rest,step_least step known]

theorem draft_least {limit : Nat} {bs : List Body} {d : Draft} (got : draft limit bs = some d)
    (own : settled d.items = true) : d.effect.least = nothing := by
  rw [draft] at got
  split at got
  · obtain ⟨x,run,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    exact settle_least run own
  · contradiction

/-- **Offsets in front of the group have no influence** when no copy uses them. -/
theorem perform_settled {limit : Nat} {bs : List Body} {d : Draft}
    (got : draft limit bs = some d) (own : settled d.items = true) (r : Repeats) (h : Bytes) :
    (perform c limit r h bs).map Prod.fst =
      if Reaches c h.length (located nothing d.items) then
        some (serial (c.dictionary++h) (located nothing d.items)) else none := by
  have free : ∃ t, d.effect.apply r = some t :=
    ⟨_,Effect.apply_iff.mpr ⟨by rw [draft_least got own];simp,rfl⟩⟩
  obtain ⟨t,free⟩ := free
  rw [perform_draft,got,Option.bind_some,free,settled_iff.mp own nothing r]
  simp only [Option.map_some,finish,Option.bind_some]
  split <;> rfl

/-! ## Tables that were set inside the segment -/

/-- Every table that the first state has is a table of the second one. -/
def Books.Sub (s t : Books) : Prop :=
  (∀ x, s.tree = some x → t.tree = some x) ∧ (∀ x, s.tables = some x → t.tables = some x)

theorem Books.none_sub (t : Books) : Books.Sub {} t := ⟨by simp,by simp⟩

theorem literals_sub {s t next : Option Huffman.Book} {pool raw : Bytes}
    (sub : ∀ x, s = some x → t = some x) (spec : Literals.Section s pool next raw) :
    ∃ more, Literals.Section t pool more raw ∧ ∀ x, next = some x → more = some x := by
  cases spec with
  | block header size data =>
    cases data with
    | raw kind len => exact ⟨t,.block header size (.raw kind len),sub⟩
    | run kind => exact ⟨t,.block header size (.run kind),sub⟩
    | fresh kind book bits => exact ⟨_,.block header size (.fresh kind book bits),by simp⟩
    | reuse kind book bits =>
      exact ⟨t,.block header size (.reuse kind (sub _ book) bits),fun x eq => sub x eq⟩

theorem column_sub {cfg : Seq.Column} {s t : Option FSE.Table} {mode : Nat} {x : FSE.Table}
    {raw : Bytes} (sub : ∀ x, s = some x → t = some x) (spec : Seq.ColumnSpec cfg s mode x raw) :
    Seq.ColumnSpec cfg t mode x raw := by
  cases spec with
  | predefined => exact .predefined
  | rle lt field => exact .rle lt field
  | normalized fit book => exact .normalized fit book
  | keep eq => exact .keep (sub _ eq)

theorem section_sub {s t next : Option Seq.Tables} {qs : List Sequence} {raw : Bytes}
    (sub : ∀ x, s = some x → t = some x) (spec : Seq.Section s qs next raw) :
    ∃ more, Seq.Section t qs more raw ∧ ∀ x, next = some x → more = some x := by
  cases spec with
  | none amount => exact ⟨t,.none amount,sub⟩
  | some pos amount tables payload =>
    refine ⟨_,.some pos amount ?_ payload,fun x eq => eq⟩
    have part {α : Type} (g : Seq.Tables → α) (x : α) (eq : s.map g = some x) :
        t.map g = some x := by
      obtain ⟨y,found,rfl⟩ := Option.map_eq_some_iff.mp eq
      rw [sub y found]
      rfl
    cases tables with
    | tables modes a b d =>
      exact .tables modes (column_sub (part _) a) (column_sub (part _) b) (column_sub (part _) d)

/-- More tables in front of a block do not change what it means. -/
theorem open_sub {s t : Books} (sub : s.Sub t) {b : Block} {x : Body} {u : Books}
    (got : openBlock c s b = some (x,u)) : ∃ v, openBlock c t b = some (x,v) ∧ u.Sub v := by
  rw [openBlock] at got
  split at got
  next kind =>
    obtain ⟨⟨pool,tree,rest⟩,lit,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨seqs,tables⟩,codes,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨le,a,book,eq⟩ := Literals.exact_read.mp lit
    obtain ⟨tree',book',one⟩ := literals_sub sub.1 book
    obtain ⟨tables',codes',two⟩ := section_sub sub.2 (Seq.section_exact.mp codes)
    refine ⟨⟨tree',tables'⟩,?_,one,two⟩
    simp only [openBlock,kind,↓reduceIte,Literals.exact_read.mpr ⟨le,a,book',eq⟩,
      Option.bind_eq_bind,Option.bind_some,Seq.section_exact.mpr codes',Option.pure_def]
  next kind =>
    obtain ⟨data,plain,eq⟩ := Option.map_eq_some_iff.mp got
    cases eq
    exact ⟨t,by rw [openBlock,ite_eq_right kind,plain];rfl,sub⟩

theorem openAll_sub {s t u : Books} (sub : s.Sub t) {x : List Body}
    (got : openAll c s bs = some (x,u)) : ∃ v, openAll c t bs = some (x,v) ∧ u.Sub v := by
  induction bs generalizing s t x with
  | nil => cases got;exact ⟨t,rfl,sub⟩
  | cons b bs ih =>
    obtain ⟨⟨body,after⟩,one,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨bodies,last⟩,others,eq⟩ := Option.map_eq_some_iff.mp more
    cases eq
    obtain ⟨after',one',sub'⟩ := open_sub sub one
    obtain ⟨last',others',end_⟩ := ih sub' others
    exact ⟨last',by simp only [openAll,one',Option.bind_some,others',Option.map_some],end_⟩

/-! ## A segment on its own -/

/-- The rule for the encoder. From the first block of the segment on, every table and every
    offset that is used again was set inside the segment. -/
def Restarted (c : Context) (bs : List Block) : Prop :=
  ∃ x d, openAll c {} bs = some x ∧ draft (blockLimit c.window) x.1 = some d ∧
    settled d.items = true

/-- Decode a segment from the bytes in front of it alone. -/
def alone (c : Context) (h : Bytes) (bs : List Block) : Option Bytes :=
  (openAll c {} bs).bind fun x => (draft (blockLimit c.window) x.1).bind fun d =>
    if settled d.items = true ∧ Reaches c h.length (located nothing d.items) then
      some (serial (c.dictionary++h) (located nothing d.items)) else none

/-- **The state of the decoder has no influence on a restarted segment.** Tables and offsets
    in front of it may be anything. Both sides fail together. -/
theorem restarted_blocks (own : Restarted c bs) (s : Tracks) (h : Bytes) (k : Nat) :
    (blocks c s h k bs).map Prod.fst =
      (alone c h bs).bind fun out => if out.length ≤ k then some out else none := by
  obtain ⟨x,d,opened,made,used⟩ := own
  obtain ⟨last,more,_⟩ := openAll_sub (Books.none_sub (books s)) opened
  have run := perform_settled (c := c) made used s.repeats h
  rw [blocks_open,more,alone,opened]
  simp only [Option.bind_some,made,used,true_and]
  rw [← run]
  cases perform c (blockLimit c.window) s.repeats h x.1 with
  | none => rfl
  | some y =>
    simp only [Option.map_some,Option.bind_some]
    split <;> rfl

theorem alone_restarted (got : alone c h bs = some out) : Restarted c bs := by
  obtain ⟨x,opened,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨d,made,last⟩ := Option.bind_eq_some_iff.mp more
  split at last
  next ok => exact ⟨x,d,opened,made,ok.1⟩
  next => contradiction

/-- A segment that decodes on its own decodes to the same bytes behind any blocks. -/
theorem alone_decoded (got : alone c h bs = some out) (s : Tracks) :
    ∃ t, Decoded c s h bs out t := by
  have run := restarted_blocks (alone_restarted got) s h out.length
  rw [got,Option.bind_some,ite_eq_left (Nat.le_refl _)] at run
  obtain ⟨⟨o,t⟩,run,rfl⟩ := Option.map_eq_some_iff.mp run
  exact ⟨t,(blocks_exact.mp run).1⟩

/-! ## The last L bytes are enough -/

theorem Reaches.older {pos : Nat} {is : List (Item Nat)} (plain : c.dictionary = [])
    (more : Nat) (ok : Reaches c pos is) : Reaches c (more+pos) is := by
  induction is generalizing pos with
  | nil => trivial
  | cons i is ih =>
    cases i with
    | lits xs => simpa only [Reaches,Nat.add_assoc] using ih ok
    | copy d n =>
      obtain ⟨⟨rule,pos_,le⟩,rest⟩ := ok
      rw [plain,List.length_nil,Nat.zero_add] at le
      refine ⟨⟨?_,pos_,by omega⟩,by simpa only [Nat.add_assoc] using ih rest⟩
      unfold Context.allowed at *
      split at rule <;> split at rule <;> (rw [ite_eq_left (by omega)]; omega)

/-- **A job needs the last bytes in front of its segment only.** Whatever came earlier, its
    blocks decode to the same bytes. -/
theorem alone_older (plain : c.dictionary = []) (got : alone c h bs = some out) (g : Bytes) :
    alone c (g++h) bs = some out := by
  obtain ⟨x,opened,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨d,made,last⟩ := Option.bind_eq_some_iff.mp more
  split at last
  next ok =>
    have within := ok.2.within
    rw [plain,List.length_nil,Nat.zero_add] at within
    rw [alone,opened,Option.bind_some,made,Option.bind_some,
      ite_eq_left ⟨ok.1,by rw [List.length_append];exact ok.2.older plain _⟩]
    rw [← last,plain,List.nil_append,List.nil_append,serial_front g h within]
  next => contradiction

theorem alone_retain (plain : c.dictionary = []) {L : Nat}
    (got : alone c (retain L h) bs = some out) : alone c h bs = some out := by
  have := alone_older plain got (h.take (h.length-L))
  rwa [retain,List.take_append_drop] at this

/-! ## All jobs -/

/-- Consecutive jobs. Each one supplies the blocks of its bytes, coded against the last L
    bytes in front of them. -/
inductive Jobs (c : Context) (L : Nat) : Bytes → List (Bytes × List Block) → Prop where
  | nil (h : Bytes) : Jobs c L h []
  | cons {h x : Bytes} {bs : List Block} {rest : List (Bytes × List Block)} :
      alone c (retain L h) bs = some x → Jobs c L (h++x) rest → Jobs c L h ((x,bs)::rest)

/-- **The blocks of all jobs in order decode to the bytes of all jobs in order,** from any
    state of the decoder. -/
theorem Jobs.decoded (plain : c.dictionary = []) {L : Nat} {js : List (Bytes × List Block)}
    (jobs : Jobs c L h js) (s : Tracks) :
    ∃ t, Decoded c s h (js.flatMap (·.2)) (js.flatMap (·.1)) t := by
  induction jobs generalizing s with
  | nil => exact ⟨s,.nil ..⟩
  | cons one _ ih =>
    obtain ⟨t,first⟩ := alone_decoded (alone_retain plain one) s
    obtain ⟨u,rest⟩ := ih t
    exact ⟨u,first.join rest⟩

/-- An encoder of segments whose blocks decode on their own. -/
def Sound (c : Context) (L : Nat) (enc : Bytes → Bytes → List Block) : Prop :=
  ∀ h x, h.length ≤ L → alone c h (enc h x) = some x

theorem Sound.jobs {L : Nat} {enc : Bytes → Bytes → List Block} (sound : Sound c L enc)
    (h : Bytes) (xs : List Bytes) :
    ∃ js, Jobs c L h js ∧ js.flatMap (·.2) = Restart.segments enc L h xs ∧
      js.flatMap (·.1) = xs.flatten := by
  induction xs generalizing h with
  | nil => exact ⟨[],.nil _,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨js,jobs,blocks,bytes⟩ := ih (h++x)
    refine ⟨(x,enc (retain L h) x)::js,.cons (sound _ x ?_) jobs,?_,?_⟩
    · rw [retain_length]
      exact Nat.min_le_left ..
    · rw [List.flatMap_cons,blocks,Restart.segments]
    · rw [List.flatMap_cons,bytes,List.flatten_cons]

/-! ## One frame -/

/-- The flag of the last block, and of no other one. -/
def flagLast : List Block → List Block
  | [] => []
  | [b] => [{b with last := true}]
  | b::b'::bs => {b with last := false}::flagLast (b'::bs)

theorem part_flag {s t : Tracks} {b : Block} (run : Part c s h b out t) (flag : Bool) :
    Part c s h {b with last := flag} out t := by
  cases run with
  | raw plain le =>
    cases plain with
    | raw _ xs => exact .raw (.raw flag _) le
    | rle _ n x => exact .raw (.rle flag n x) le
  | coded kind eq lit codes run le => exact .coded kind eq lit codes run le

theorem flagLast_decoded {s t : Tracks} (run : Decoded c s h bs out t) :
    Decoded c s h (flagLast bs) out t := by
  induction run with
  | nil => exact .nil ..
  | @cons s u t h b bs a z one rest ih =>
    cases bs with
    | nil => cases rest;exact .cons (part_flag one true) (.nil ..)
    | cons b' bs => exact .cons (part_flag one false) ih

theorem flagLast_stream {w : Nat} (valid : ∀ b ∈ bs, Block.Valid w b) (some_ : bs ≠ []) :
    BlockStream w (flagLast bs) ((flagLast bs).flatMap Block.bytes) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    have here := valid b List.mem_cons_self
    cases bs with
    | nil =>
      have shape : Block.Shape w {b with last := true} (Block.bytes {b with last := true}) :=
        Block.shape_iff.mpr ⟨here,rfl⟩
      simpa [flagLast] using BlockStream.last shape rfl
    | cons b' bs =>
      have shape : Block.Shape w {b with last := false} (Block.bytes {b with last := false}) :=
        Block.shape_iff.mpr ⟨here,rfl⟩
      exact BlockStream.more shape rfl
        (ih (fun b mem => valid b (List.mem_cons_of_mem _ mem)) (by simp))

/-- **The jobs join to one frame:** the header, the blocks of all jobs in order with the
    flag on the last one, and the checksum if the header asks for it. -/
theorem jobs_frame {p : Policy} {head : Header} {front tr : Bytes} {cs : Option Nat} {L : Nat}
    {js : List (Bytes × List Block)} (window : head.window ≤ p.maxWindow)
    (dict : chooseDictionary p head.dictionary = some emptyDictionary)
    (header : HeaderSpec head front) (some_ : js.flatMap (·.2) ≠ [])
    (valid : ∀ b ∈ js.flatMap (·.2), Block.Valid head.window b)
    (jobs : Jobs (context p head emptyDictionary) L [] js)
    (size : lengthOK head.content (js.flatMap (·.1)).length)
    (sum : Check (js.flatMap (·.1)) head.checksum cs) (trailer : Trailer head.checksum cs tr) :
    Stream p (front ++ (flagLast (js.flatMap (·.2))).flatMap Block.bytes ++ tr)
      (js.flatMap (·.1)) := by
  obtain ⟨t,run⟩ := jobs.decoded rfl emptyDictionary.tracks
  have frame := FrameSpec.standard header (flagLast_stream valid some_) trailer
  have result := FrameOutput.standard window dict (flagLast_decoded run) size sum
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) frame.progress),
    [.standard head (flagLast (js.flatMap (·.2))) cs],?_,?_⟩
  · simpa using Series.cons frame Series.empty
  · simpa using Joined.cons result Joined.nil

/-! ## Every job writes its own bytes -/

/-- The flag of the last block belongs to the last job. All other jobs clear their flags. -/
theorem flagLast_append (as : List Block) {bs : List Block} (some_ : bs ≠ []) :
    flagLast (as++bs) = as.map (fun b => {b with last := false}) ++ flagLast bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases rest : as++bs with
    | nil => exact absurd (List.append_eq_nil_iff.mp rest).2 some_
    | cons b more =>
      rw [List.cons_append,rest,flagLast,← rest,ih]
      rfl

/-- The bytes that a job writes when `final` tells whether it is the last one. -/
def jobBytes (final : Bool) (bs : List Block) : Bytes :=
  (if final then flagLast bs else bs.map fun b => {b with last := false}).flatMap Block.bytes

/-- **Jobs write their blocks in any order.** The place of a job is the prefix sum of the
    sizes in front of it. The buffer ends as the frame of `jobs_frame`. No job looks at the
    blocks of another one. -/
theorem jobs_placed {front tr buf : Bytes} {js : List (List Block)} {z : List Block}
    (some_ : z ≠ []) {writes : List (Nat × Bytes)}
    (perm : writes.Perm (starts 0 (front::js.map (jobBytes false)++[jobBytes true z,tr])))
    (room : buf.length =
      (front::js.map (jobBytes false)++[jobBytes true z,tr]).flatten.length) :
    placeAll buf writes =
      front ++ (flagLast (js.flatten++z)).flatMap Block.bytes ++ tr := by
  have parts (js : List (List Block)) : (js.map (jobBytes false)).flatten =
      (js.flatten.map fun b : Block => {b with last := false}).flatMap Block.bytes := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.map_cons,List.flatten_cons,ih,List.flatten_cons,List.map_append,
        List.flatMap_append]
      rfl
  rw [place_exact perm room,flagLast_append _ some_]
  simp only [List.cons_append,List.flatten_cons,List.flatten_append,parts,List.flatMap_append,
    jobBytes,↓reduceIte,List.append_assoc,List.flatten_nil,List.append_nil]

/-- **An encoder that starts over can be divided among any number of jobs.** The jobs write
    the blocks of the serial encoder, and these decode to the input. -/
theorem encoder_jobs (plain : c.dictionary = []) {L : Nat} {enc : Bytes → Bytes → List Block}
    (sound : Sound c L enc) (jobs : List (List Bytes)) (s : Tracks) :
    Restart.segmentJobs enc L [] jobs = Restart.segments enc L [] jobs.flatten ∧
      ∃ t, Decoded c s [] (Restart.segmentJobs enc L [] jobs) jobs.flatten.flatten t := by
  have same := Restart.segmentJobs_serial enc L [] jobs
  refine ⟨same,?_⟩
  obtain ⟨js,run,blocks,bytes⟩ := sound.jobs [] jobs.flatten
  obtain ⟨t,ok⟩ := run.decoded plain s
  rw [blocks,bytes] at ok
  exact ⟨t,by rwa [same]⟩

end RCompress.Zstd.Parallel
