import RCompress.Formats.Deflate.ParallelRead

/-!
The parallel DEFLATE reader with bounded output memory.

The reader works in rounds. A round takes the next runs from the chain, decodes
them with the last n bytes of the output in front of them and forgets everything
but the window behind them. The number of runs in a round may depend on its
position in any way. The result is that of the serial reader for every input.
-/
namespace RCompress.Deflate.Parallel
open Wire LZ BlockWalk

variable {r : Dynamic.Rule} {w n k pos : Nat} {raw h : Bytes}
  {expand : Bytes → List (List Token) → Option Bytes}

/-- The parallel reader in rounds. The round at bit `pos` takes the next runs from the
    chain, at most `many pos` + 1 of them. It gets the history `h` and leaves the last n
    bytes behind it to the next round. `k` is what is left of the output limit. -/
def rounds (n : Nat) (expand : Bytes → List (List Token) → Option Bytes) (many : Nat → Nat)
    (seg : Source Token) (raw h : Bytes) (k pos : Nat) : Option (Bytes × Bytes) :=
  match _eq : few (8*raw.length) seg (many pos+1) pos with
  | none => none
  | some runs => (expand h (runs.map Extent.data)).bind fun out =>
    if out.length ≤ k then
      if finished runs then some (out,raw.drop ((reach pos runs+7)/8))
      else (rounds n expand many seg raw (retain n (h++out)) (k-out.length)
        (reach pos runs)).map fun x => (out++x.1,x.2)
    else none
termination_by 8*raw.length-pos
decreasing_by
  have := few_reach _eq
  omega

theorem rounds_step {many : Nat → Nat} {seg : Source Token} {runs : List (Extent Token)}
    (got : few (8*raw.length) seg (many pos+1) pos = some runs) :
    rounds n expand many seg raw h k pos = (expand h (runs.map Extent.data)).bind fun out =>
      if out.length ≤ k then
        if finished runs then some (out,raw.drop ((reach pos runs+7)/8))
        else (rounds n expand many seg raw (retain n (h++out)) (k-out.length)
          (reach pos runs)).map fun x => (out++x.1,x.2)
      else none := by
  rw [rounds]
  split
  next none => rw [none] at got;contradiction
  next _ same => cases got.symm.trans same;rfl

/-- The reader from any position, with the history and the limit that are left there. -/
theorem rounds_read (le : (Fused.policy w).window ≤ n) (exactly : ∀ h, Exact w h (expand h))
    (many : Nat → Nat) (seg : Source Token) (raw h : Bytes) (k pos : Nat) :
    rounds n expand many seg raw h k pos =
      (BlockWalk.read (8*raw.length) seg pos).bind fun (ts,last) =>
        (LZ.decode (Fused.policy w) h ts).bind fun out =>
          if out.length ≤ k then some (out,raw.drop ((last+7)/8)) else none := by
  induction h, k, pos using rounds.induct (n := n) (many := many) (seg := seg)
    (raw := raw) with
  | case1 h k pos none =>
    rw [rounds,read_few seg (many pos+1) pos,none]
    split
    · rfl
    · contradiction
  | case2 h k pos runs got ih =>
    have here : expand h (runs.map Extent.data) = LZ.decode (Fused.policy w) h (content runs) :=
      exactly h _
    rw [rounds_step got,read_few seg (many pos+1) pos,got,here,Option.bind_some]
    split
    next =>
      simp only [Option.bind_some]
    next =>
      simp only [ih]
      cases BlockWalk.read (8*raw.length) seg (reach pos runs) with
      | none => cases LZ.decode (Fused.policy w) h (content runs) <;> simp
      | some later =>
        obtain ⟨ts,last⟩ := later
        simp only [Option.map_some,Option.bind_some,Provenance.Planes.decode_append,
          Provenance.Planes.decode_retain le]
        cases LZ.decode (Fused.policy w) h (content runs) with
        | none => rfl
        | some out =>
          simp only [Option.bind_some]
          cases LZ.decode (Fused.policy w) (h++out) ts with
          | none => simp
          | some more =>
            simp only [Option.bind_some,Option.map_some,List.length_append]
            by_cases first : out.length ≤ k
            · by_cases rest : more.length ≤ k-out.length
              · simp [first,rest,show out.length+more.length ≤ k by omega]
              · simp [first,rest,show ¬out.length+more.length ≤ k by omega]
            · simp [first,show ¬out.length+more.length ≤ k by omega]

/-- Rounds of any sizes give the same result as one join of all runs. Every statement
    about `join` therefore holds for rounds, cancelled workers included. -/
theorem rounds_join (le : (Fused.policy w).window ≤ n) (exactly : ∀ h, Exact w h (expand h))
    (many : Nat → Nat) (seg : Source Token) :
    rounds n expand many seg raw h k 0 = join seg (expand h) k raw := by
  rw [rounds_read le exactly,join_read (exactly h)]

/-- **One stream in rounds of any sizes.** A round needs its runs and the last 32768 bytes
    in front of them. The start positions, the round sizes and the input are arbitrary. -/
theorem rounds_stream (many : Nat → Nat) (cut : Nat → Bool) (r : Dynamic.Rule) (w : Nat)
    (h : Bytes) (k : Nat) (raw : Bytes) :
    rounds 32768 (Provenance.Planes.decoder (Fused.policy w) 32768) many (workers r raw cut)
      raw h k 0 = readStream r w h k raw := by
  rw [rounds_join (Nat.min_le_left ..) (planes_exact w)]
  exact decode_read cut r w h k raw

end RCompress.Deflate.Parallel
