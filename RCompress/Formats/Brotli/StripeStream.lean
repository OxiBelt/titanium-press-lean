import RCompress.Formats.Brotli.StripeRead

/-!
A decoder that reads the stripes of a stream at the same time.

The markers of a stream claim where the stripes are, how many bytes are in front of each
and which are the last two of them. Every stripe goes to a worker with the guarded reader.
The workers know nothing of each other. Then one pass over their results compares every
claim with the outputs in front of it. If a worker has failed or a claim is wrong, then the
serial decoder reads the whole stream.

The claims are an argument here. `parallel_eq_serial` holds for all of them, so it does not
matter how a decoder finds the markers and whether these are markers at all. A decoder that
does not want to start workers, for example because it has no memory for them, corresponds
to the empty list.

`stripes_complete` is the other direction. The workers of a stream whose stripes keep the
rules of `Kept` and whose claims are true are accepted.
-/
namespace RCompress.Brotli.Stripe
open Wire LZ ReadAhead

/-- What the markers say about one stripe: the output in front of it and the number of its
    bits. -/
structure Part where
  claim : Claim
  bits : Nat
  deriving DecidableEq, Repr

/-- All that a worker gets: the position of its first bit in the stream, the claim, the
    entries of the ring that it knows, and its bits. -/
structure Job where
  bit : Nat
  claim : Claim
  ring : Partial
  bits : Bits

/-- The jobs for some bits. The worker of the last stripe gets all bits that are left. A
    worker inside of the stream does not know the ring. -/
def jobs (bit : Nat) (q : Partial) (bs : Bits) : List Part → List Job
  | [] => []
  | [p] => [⟨bit,p.claim,q,bs⟩]
  | p::p'::ps => ⟨bit,p.claim,q,bs.take p.bits⟩ ::
      jobs (bit+(bs.take p.bits).length) {} (bs.drop p.bits) (p'::ps)

/-- The result of a worker: whether it has read the last meta-block of the stream, its bytes
    and ring, and the bits that are left. -/
abbrev Result := Option (Bool × Own × Bits)

def Job.run (e : Environment) (j : Job) : Claim × Result :=
  (j.claim,read e j.claim j.bit ⟨[],j.ring⟩ j.bits)

/-- The check behind the workers. `h` is the output in front of the stripe, and `fits`
    compares a claim with what is true for `h`. No worker has failed. The last one has read
    the last meta-block of the stream, and only fill bits are left. -/
def join (fits : Claim → Claim → Bool) (h : Bytes) : List (Claim × Result) → Option Bytes
  | [] => none
  | (_,none)::_ => none
  | (m,some (last,w,rest))::more =>
    if fits m (.of h) then
      if last then
        if more.isEmpty ∧ rest.length < 8 ∧ rest = List.replicate rest.length false then
          some (h++w.bytes) else none
      else join fits (h++w.bytes) more
    else none

/-- The test of a whole claim. -/
def equal (claimed true_ : Claim) : Bool := claimed == true_

theorem equal_strict (m t : Claim) (ok : equal m t) : m = t := eq_of_beq ok

theorem equal_self (m : Claim) : equal m m := beq_self_eq_true m

/-- The joined outputs of the workers if all of them are accepted. The first worker knows the
    ring that every stream starts with. -/
def fast (fits : Claim → Claim → Bool) (ctx : ContextTables) (d : Sources) (shared : Bool)
    (limit : Nat) (parts : List Part) (xs : Bytes) : Option Bytes := do
  let (w,bs) ← (window shared).run (unpack xs)
  let results := (jobs (8*xs.length-bs.length) (.known {}) bs parts).map
    (Job.run (environment ctx d w))
  let out ← join fits [] results
  if out.length ≤ limit then some out else none

/-- The parallel decoder: the workers if they are accepted, or else the serial decoder. -/
def parallel (fits : Claim → Claim → Bool) (ctx : ContextTables) (d : Sources) (shared : Bool)
    (limit : Nat) (parts : List Part) (xs : Bytes) : Option Bytes :=
  match fast fits ctx d shared limit parts xs with
  | some out => some out
  | none => decode ctx d shared limit xs

variable {fits : Claim → Claim → Bool} {e : Environment} {q q' : Partial} {h next : History}
  {bs bits rest fill : Bits} {bit limit : Nat} {parts : List Part} {out : Bytes} {last : Bool}
  {ctx : ContextTables} {d : Sources} {shared : Bool} {xs : Bytes}

/-- What the check says about the first worker. The serial reader has read the same bits, and
    the check goes on behind its output, or this was the last stripe. -/
theorem join_first (plain : e.Plain) (strict : ∀ m t, fits m t → m = t)
    (agree : q.Agrees h.recent) {m : Claim} {more : List (Claim × Result)}
    (got : join fits h.bytes.toList (Job.run e ⟨bit,m,q,bs⟩::more) = some out) :
    ∃ (last : Bool) (next : History) (bits rest : Bits), Serial e last bit h next bits ∧
      bs = bits++rest ∧
      if last then more = [] ∧ (rest.length < 8 ∧ rest = List.replicate rest.length false) ∧
        next.bytes.toList = out
      else rest = [] ∧ join fits next.bytes.toList more = some out := by
  unfold Job.run at got
  dsimp only at got
  cases found : read e m bit ⟨[],q⟩ bs with
  | none => rw [found] at got; contradiction
  | some x =>
    obtain ⟨last,w,rest⟩ := x
    rw [found,join] at got
    split at got
    next claim =>
      cases strict _ _ claim
      obtain ⟨next,bits,kept,eq,ends,same⟩ := read_sound plain
        (⟨(List.append_nil _).symm,agree⟩ : Behind h.bytes.toList ⟨[],q⟩ h) found
      refine ⟨last,next,bits,rest,kept.serial,eq,?_⟩
      rw [same.text]
      cases last with
      | true =>
        simp only [↓reduceIte] at got ⊢
        split at got
        next ok => cases got; exact ⟨List.isEmpty_iff.mp ok.1,ok.2,rfl⟩
        next => contradiction
      | false => exact ⟨ends rfl,got⟩
    next => contradiction

/-- **The stripes one after the other.** Let all workers be accepted. Then the bits are the
    meta-blocks of a stream in the serial reader, up to fill bits, and its output is the
    joined output of the workers. -/
theorem stripes_sound (plain : e.Plain) (strict : ∀ m t, fits m t → m = t)
    (agree : q.Agrees h.recent)
    (got : join fits h.bytes.toList ((jobs bit q bs parts).map (Job.run e)) = some out) :
    ∃ next bits fill, Sequence e bit h next bits ∧ bs = bits++fill ∧
      (fill.length < 8 ∧ fill = List.replicate fill.length false) ∧
      next.bytes.toList = out := by
  induction parts generalizing bit q bs h with
  | nil => contradiction
  | cons p ps ih =>
    cases ps with
    | nil =>
      obtain ⟨last,next,bits,rest,spec,eq,done⟩ := join_first plain strict agree got
      cases last with
      | true => exact ⟨next,bits,rest,spec,eq,done.2⟩
      | false => exact absurd done.2 (by simp [join])
    | cons p' ps =>
      rw [jobs,List.map_cons] at got
      obtain ⟨last,mid,a,rest,spec,eq,done⟩ := join_first plain strict agree got
      cases last with
      | true =>
        have := done.1
        cases ps <;> simp [jobs] at this
      | false =>
        obtain ⟨rfl,later⟩ := done
        rw [List.append_nil] at eq
        obtain ⟨next,b,fill,seq,tail,zero,same⟩ := ih (Partial.agrees_unknown _) later
        rw [eq] at seq
        refine ⟨next,a++b,fill,Lead.sequence spec seq,?_,zero,same⟩
        rw [List.append_assoc,← tail,← eq,List.take_append_drop]

/-- What the workers find is what the serial decoder finds. -/
theorem fast_sound (plain : ∀ w, (environment ctx d w).Plain) (strict : ∀ m t, fits m t → m = t)
    (got : fast fits ctx d shared limit parts xs = some out) :
    decode ctx d shared limit xs = some out := by
  obtain ⟨⟨w,bs⟩,start,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨out',joined,done⟩ := Option.bind_eq_some_iff.mp more
  split at done
  next le =>
    cases done
    obtain ⟨a,wide,whole⟩ := (Grammar.run_iff ..).mp start
    have size := congrArg List.length whole
    rw [unpack_length,List.length_append] at size
    rw [show 8*xs.length-bs.length = a.length by omega] at joined
    obtain ⟨next,b,fill,spec,rfl,zero,text⟩ := stripes_sound (h := {}) (plain w) strict
      (Partial.agrees_self _) joined
    refine decode_iff.mpr ⟨le,w,a,b,next,wide,spec,text.symm,?_⟩
    have pad : padding (a++b).length = fill.length := by
      rw [List.length_append] at size
      rw [padding,List.length_append]
      omega
    rw [align,pad,← zero.2,List.append_assoc,whole]
  next => contradiction

/-- **The parallel decoder is the serial decoder.** This holds for every input, also where
    the serial decoder finds an error, and for all claims about the stripes. The test of a
    claim may refuse more than it has to, but it has to compare the position and both
    bytes. -/
theorem parallel_eq_serial (plain : ∀ w, (environment ctx d w).Plain)
    (strict : ∀ m t, fits m t → m = t) (parts : List Part) :
    parallel fits ctx d shared limit parts xs = decode ctx d shared limit xs := by
  unfold parallel
  cases got : fast fits ctx d shared limit parts xs with
  | none => rfl
  | some out => exact (fast_sound plain strict got).symm

/-! ## Streams whose workers are accepted -/

/-- The stripes of a stream in the serial reader. Each of them keeps both rules, and what the
    markers say is true. Only the first one may use entries of the ring that it has not
    set. -/
inductive Striped (e : Environment) :
    Nat → Partial → History → List Part → History → Bits → Prop where
  | last {bit n : Nat} {q q' : Partial} {h next : History} {a : Bits} :
      Kept e h.bytes.size true bit q h q' next a →
      Striped e bit q h [⟨.of h.bytes.toList,n⟩] next a
  | more {bit : Nat} {q q' : Partial} {h mid next : History} {p : Part} {ps : List Part}
      {a b : Bits} : Kept e h.bytes.size false bit q h q' mid a →
      Striped e (bit+a.length) {} mid (p::ps) next b →
      Striped e bit q h (⟨.of h.bytes.toList,a.length⟩::p::ps) next (a++b)

/-- They are the meta-blocks of a stream. -/
theorem Striped.serial (ok : Striped e bit q h parts next bits) :
    Sequence e bit h next bits := by
  induction ok with
  | last kept => exact kept.serial
  | more kept _ ih => exact Lead.sequence kept.serial ih

/-- **All workers are accepted** if every stripe keeps both rules and the claims are true. -/
theorem stripes_complete (plain : e.Plain) (true_ : ∀ m, fits m m) (agree : q.Agrees h.recent)
    (ok : Striped e bit q h parts next bits)
    (zero : fill.length < 8 ∧ fill = List.replicate fill.length false) :
    join fits h.bytes.toList ((jobs bit q (bits++fill) parts).map (Job.run e)) =
      some next.bytes.toList := by
  induction ok with
  | @last bit _ q q' h next a kept =>
    obtain ⟨out,done,text,_⟩ := guarded_complete plain rfl agree kept fill (by simp)
    rw [jobs,List.map_cons,List.map_nil,Job.run]
    dsimp only
    rw [done,join,ite_eq_left (true_ _),ite_eq_left rfl,ite_eq_left ⟨rfl,zero⟩,text]
  | @more bit q q' h mid next p ps a b kept _ ih =>
    obtain ⟨out,done,text,_⟩ := guarded_complete plain rfl agree kept [] fun _ => rfl
    rw [List.append_nil] at done
    rw [jobs,List.map_cons,Job.run]
    dsimp only
    rw [List.append_assoc,List.take_left,List.drop_left,done,join,ite_eq_left (true_ _),
      ite_eq_right (by decide),← text]
    exact ih (Partial.agrees_unknown _)

/-- **A stream with stripes is decoded by its workers.** The serial decoder has nothing to
    do. -/
theorem fast_complete {w : Window} {a b : Bits} (plain : (environment ctx d w).Plain)
    (true_ : ∀ m, fits m m) (wide : (window shared).accepts w a)
    (ok : Striped (environment ctx d w) a.length (.known {}) {} parts next b)
    (whole : unpack xs = align (a++b)) (le : next.bytes.size ≤ limit) :
    fast fits ctx d shared limit parts xs = some next.bytes.toList := by
  let fill := List.replicate (padding (a++b).length) false
  have short : fill.length < 8 := by
    unfold fill
    rw [List.length_replicate]
    exact Nat.mod_lt _ (by decide)
  have same : fill = List.replicate fill.length false := by
    simp [fill]
  have split : unpack xs = a++(b++fill) := by rw [whole,align,List.append_assoc]
  have size := congrArg List.length split
  rw [unpack_length,List.length_append] at size
  have joined := stripes_complete (fits := fits) (h := {}) plain true_ (Partial.agrees_self _) ok
    ⟨short,same⟩
  unfold fast
  rw [split,Grammar.run_append _ wide]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [show 8*xs.length-(b++fill).length = a.length by omega]
  rw [show ({} : History).bytes.toList = [] from rfl] at joined
  rw [joined,Option.bind_some,Array.length_toList,ite_eq_left le]

end RCompress.Brotli.Stripe
