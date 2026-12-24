import RCompress.Formats.Brotli.StripeStream
import RCompress.Formats.Brotli.ContextWitness

/-!
Why a decoder has to compare the two claimed bytes.

The stream of `ContextWitness` has a raw meta-block with one byte and a meta-block whose
literals have contexts. Let each of them be a stripe. The marker between them claims the
right position and a wrong last byte. The worker of the second stripe then selects other
trees. It still uses all of its bits and writes the right number of bytes, so nothing in its
result tells that it is wrong. A decoder that compares only the position returns another
text than the serial decoder.
-/
namespace RCompress.Brotli.Stripe
open Wire ContextWitness

/-- A test that forgets the two bytes. -/
def loose (claimed true_ : Claim) : Bool := claimed.pos == true_.pos

/-- The two stripes of a stream of `ContextWitness`. The marker between them claims that the
    output in front of it is the byte y. -/
def twoParts (y : UInt8) : List Part := [⟨{},31⟩,⟨⟨1,y,0⟩,168⟩]

variable {e : Environment} {c : Coding} {s s' : Categories} {m : Claim} {w w' : Own}
  {bit k : Nat} {bs rest : Bits}

/-- A body that is one command. -/
theorem body_once (positive : 0 < k) (first : step e c m s w k bs = some (w',s',rest))
    (full : w'.bytes.length = w.bytes.length+k) (covered : s'.covered = true) :
    body e c m s w k bs = some (w',rest) :=
  body_cons positive first (progress_iff.mpr (.inl (by omega)))
    (by rw [full,Nat.add_sub_cancel_left,Nat.sub_self,body]; simp [covered])

/-- The last meta-block of a stream if its body is one command. The kernel can run this. -/
def once (e : Environment) (m : Claim) (w : Own) (bs : Bits) : Option (Own × Bits) :=
  (header.run bs).bind fun
    | (⟨true,.coded k⟩,tail) => ((coding e.large).run tail).bind fun ((s,c),mid) =>
      (step e c m s w k mid).bind fun (w',s',rest) =>
        if 0 < k ∧ w'.bytes.length = w.bytes.length+k ∧ s'.covered = true then some (w',rest)
        else none
    | _ => none

theorem read_once (got : once e m w bs = some (w',rest)) :
    read e m bit w bs = some (true,w',rest) := by
  obtain ⟨⟨head,tail⟩,read_,more⟩ := Option.bind_eq_some_iff.mp got
  dsimp only at more
  split at more
  next k _ is =>
    cases is
    obtain ⟨⟨⟨s,c⟩,mid⟩,books,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨w₁,s',r⟩,first,more⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at more
    split at more
    next ok =>
      cases more
      have done : block e m bit w bs = some (true,w',rest) := by
        unfold block payload
        rw [read_,Option.bind_some]
        dsimp only
        rw [books,Option.bind_some]
        dsimp only
        rw [body_once ok.1 first ok.2.1 ok.2.2]
        rfl
      have some_ : bs ≠ [] := by
        rintro rfl
        exact absurd (block_consumed done) (Nat.not_lt_zero _)
      rw [read,ite_eq_right some_]
      split
      next none_ => rw [done] at none_; contradiction
      next again => rw [done] at again; cases again; rfl
      next again => rw [done] at again; cases again
    next => contradiction
  next => contradiction

/-- The bits behind the window. -/
def bits (x : UInt8) : Bits := (unpack (stream x)).drop 1

/-- The two workers and the check, for a first byte x and a claim y about it. -/
theorem fast_two {fits : Claim → Claim → Bool} {x y : UInt8} {text : Bytes} {fill : Bits}
    (start : (window false).run (unpack (stream x)) = some (⟨16,false⟩,bits x))
    (size : 8*(stream x).length-(bits x).length = 1 ∧ ((bits x).take 31).length = 31)
    (one : block place {} 1 ⟨[],.known {}⟩ ((bits x).take 31) =
      some (false,⟨[x],.known {}⟩,[]))
    (two : once place ⟨1,y,0⟩ ⟨[],{}⟩ ((bits x).drop 31) = some (⟨text,{}⟩,fill))
    (zero : fill.length < 8 ∧ fill = List.replicate fill.length false)
    (accept : fits {} {} = true ∧ fits ⟨1,y,0⟩ ⟨1,x,0⟩ = true) (short : text.length = 2) :
    fast fits contextTables {staticLists := []} false 3 (twoParts y) (stream x) =
      some (x::text) := by
  have first : read place {} 1 ⟨[],.known {}⟩ ((bits x).take 31) =
      some (false,⟨[x],.known {}⟩,[]) := by
    have some_ : (bits x).take 31 ≠ [] := by
      intro none_
      rw [none_] at size
      exact absurd size.2 (by decide)
    rw [read,ite_eq_right some_]
    split
    next none_ => rw [one] at none_; contradiction
    next again => rw [one] at again; cases again
    next again => rw [one] at again; cases again; rw [read]; rfl
  have second := read_once (bit := 32) two
  unfold fast
  rw [start]
  simp only [Option.bind_eq_bind,Option.bind_some,twoParts,jobs,size.1,size.2,List.map_cons,
    List.map_nil,Job.run]
  rw [show environment contextTables {staticLists := []} ⟨16,false⟩ = place from rfl,first,second]
  have here : Claim.of [x] = ⟨1,x,0⟩ := rfl
  simp [join,here,accept,zero.1,← zero.2,show Claim.of [] = {} from rfl,short]

theorem start : (window false).run (unpack (stream 0)) = some (⟨16,false⟩,bits 0) := by
  decide +kernel

theorem size : 8*(stream 0).length-(bits 0).length = 1 ∧ ((bits 0).take 31).length = 31 := by
  decide +kernel

theorem raw_first : block place {} 1 ⟨[],.known {}⟩ ((bits 0).take 31) =
    some (false,⟨[0],.known {}⟩,[]) := by decide +kernel

/-- **Contexts do not stop these workers.** The literal contexts of the second stripe are not
    flat. With true claims both workers are accepted. -/
theorem contexts_accepted :
    fast equal contextTables {staticLists := []} false 3 (twoParts 0) (stream 0) =
      some [0,97,99] :=
  fast_two (text := [97,99]) (fill := [false,false,false]) start size raw_first
    (by decide +kernel) (by decide) (by decide) rfl

/-- **The two bytes have to be compared.** The markers are right about the position, but they
    claim the byte 1 in front of the second stripe, where the output has the byte 0. Without
    the comparison both workers are accepted, and the result is not the one of the serial
    decoder. With the comparison the serial decoder reads the stream. -/
theorem loose_wrong :
    parallel loose contextTables {staticLists := []} false 3 (twoParts 1) (stream 0) =
        some [0,99,98] ∧
      decode contextTables {staticLists := []} false 3 (stream 0) = some [0,97,99] ∧
      parallel equal contextTables {staticLists := []} false 3 (twoParts 1) (stream 0) =
        some [0,97,99] := by
  have wrong := fast_two (fits := loose) (y := 1) (text := [99,98]) (fill := [false,false])
    start size raw_first (by decide +kernel) (by decide) (by decide) rfl
  have serial := fast_sound (fun _ => ⟨rfl,rfl⟩) equal_strict contexts_accepted
  refine ⟨?_,serial,?_⟩
  · unfold parallel
    rw [wrong]
  · rw [parallel_eq_serial (fun _ => ⟨rfl,rfl⟩) equal_strict,serial]

end RCompress.Brotli.Stripe
