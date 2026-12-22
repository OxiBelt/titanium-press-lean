import Checks.Common

namespace Checks
open RCompress Wire LZ Deflate LZ.Graph

/-- Words, repeats and a few noise bytes from a fixed generator. -/
def jobText (n seed : Nat) : Bytes := Id.run do
  let mut s := seed
  let mut out : Array UInt8 := #[]
  let words : Array String := #["window","ring","chain","a","of the","position","abc","abcabc"]
  while out.size < n do
    s := (s*1103515245+12345)%2147483648
    out := out ++ words[(s/65536)%words.size]!.toUTF8.toList.toArray
    if (s/1024)%5 == 0 then out := out.push (UInt8.ofNat (s/7%251))
  return out.toList.take n

/-- The second job keeps the window before the cut and the input after it.
    Returns the distance from the job start to the first position that
    both walks visit, and whether the serial walk passes the cut itself. -/
def twoJobs (p : Limits) (slots depth : Nat) (h xs : Bytes) (c : Nat) : Option (Nat × Bool) := do
  let serial := greedy _ (order p (h++xs).toArray slots depth)
  let kept := retain p.window (h++xs.take c)
  let job := greedy _ (order p (kept++xs.drop c).toArray slots depth)
  let gone := (dropped p h xs c).length
  let q ← (List.range ((kept++xs.drop c).length+1)).find? fun q =>
    kept.length ≤ q && land job q kept.length == q && land serial (gone+q) h.length == gone+q
  let own := encode p slots depth kept (xs.drop c)
  let joined := front serial (gone+q) h.length ++ own.drop (front job q kept.length).length
  if encode p slots depth h xs = joined then
    some (q-kept.length,land serial (h.length+c) h.length == h.length+c)
  else none

/-- Jobs start every `step` bytes. A job counts from the first position
    at or after its start that the preceding job also visits. -/
def jobPlan {g : Graph} (st : Strategy g) (step : Nat) : List Job := Id.run do
  let n := g.input.size
  let mut plan : List Job := []
  let mut prev := 0
  let mut c := step
  while c < n do
    let m := ((List.range (n+1)).find? fun m =>
      c ≤ m && land st m prev == m && land st m c == m).getD n
    plan := plan ++ [⟨c,m⟩]
    prev := c
    c := c+step
  return plan

def jobsLinked {g : Graph} (st : Strategy g) : Job → List Job → Bool
  | a, [] => land st a.meet a.start == a.meet
  | a, b::rest => land st a.meet a.start == a.meet && land st b.meet a.start == b.meet &&
      decide (a.meet ≤ b.meet) && jobsLinked st b rest

/-- Whether the job that starts at c and keeps only its window visits
    position m of the input. -/
def ownVisit (p : Limits) (slots depth : Nat) (h xs : Bytes) (c m : Nat) : Bool :=
  let kept := retain p.window (h++xs.take c)
  let job := greedy _ (order p (kept++xs.drop c).toArray slots depth)
  land job (kept.length+(m-c)) kept.length == kept.length+(m-c)

/-- A plan found by jobs that keep only their windows. A meeting
    position is never before the preceding one. -/
def ownPlan (p : Limits) (slots depth step : Nat) (h xs : Bytes) : List Job := Id.run do
  let mut plan : List Job := []
  let mut prev := 0
  let mut last := 0
  let mut c := step
  while c < xs.length do
    let m := ((List.range (xs.length+1)).find? fun m => max c last ≤ m &&
      ownVisit p slots depth h xs prev m && ownVisit p slots depth h xs c m).getD xs.length
    plan := plan ++ [⟨c,m⟩]
    prev := c
    last := m
    c := c+step
  return plan

def jobs : IO Unit := do
  let settings : List (Limits × Nat × Nat × Bytes × Bytes) := [
    (⟨32768,3,258⟩,64,8,[],jobText 300 1),
    (⟨16,3,258⟩,16,4,[],jobText 300 2),
    (⟨8,3,20⟩,4,2,jobText 13 5,jobText 200 3),
    (⟨5,3,9⟩,1,3,jobText 40 9,jobText 160 4)]
  let mut cuts := 0
  let mut off := 0
  let mut late := 0
  let mut worst := 0
  for (p,slots,depth,h,xs) in settings do
    for c in [:xs.length+1] do
      let some (gap,onCut) := twoJobs p slots depth h xs c
        | throw <| IO.userError s!"two jobs at cut {c}"
      cuts := cuts+1
      unless onCut do off := off+1
      if gap > 0 then late := late+1
      worst := max worst gap
  let mut workers := 0
  let mut moved := 0
  for (p,slots,depth,step,xs) in [(Limits.mk 32768 3 258,64,8,40,jobText 400 1),
      (⟨16,3,258⟩,16,4,25,jobText 400 2),(⟨8,3,20⟩,1,2,7,jobText 300 3)] do
    let st := greedy _ (order p xs.toArray slots depth)
    let plan := jobPlan st step
    verify "job facts" (jobsLinked st ⟨0,0⟩ plan)
    verify "job slices" (slices st ⟨0,0⟩ plan == parse st 0)
    moved := moved+(plan.filter fun j => j.meet != j.start).length
    workers := workers+plan.length+1
  verify "late meetings occur" (late > 0 && moved > 0)
  -- Every job keeps only its window, and the plan comes from those jobs.
  let mut trimmed := 0
  let mut shifted := 0
  for (p,slots,depth,step,h,xs) in [(Limits.mk 16 3 258,16,4,25,[],jobText 400 2),
      (⟨8,3,20⟩,1,2,7,jobText 13 5,jobText 300 3),(⟨5,3,9⟩,1,3,11,jobText 40 9,jobText 160 4)] do
    let plan := ownPlan p slots depth step h xs
    let serial := greedy _ (order p (h++xs).toArray slots depth)
    verify "windowed facts"
      (jobsLinked serial ⟨h.length,h.length⟩ (plan.map (Job.after h.length)))
    verify "windowed slices"
      (owned p slots depth h xs ⟨0,0⟩ plan == encode p slots depth h xs)
    trimmed := trimmed+plan.length+1
    shifted := shifted+(plan.filter fun j => j.meet != j.start).length
  verify "windowed meetings move" (shifted > 0)
  -- The right payload copies from the left output.
  let left := store [1,2,3,4,5]
  let right := pack (fixedBlock true [.copy 5 13])
  let third := pack (fixedBlock true [.lit 9,.copy 19 4])
  let text : Bytes := [1,2,3,4,5,1,2,3,4,5,1,2,3,4,5,1,2,3]
  verify "independent join refuses" ((Splice.join .complete 32768 0 18 left right).isNone)
  let some wire := Splice.chain .complete 32768 0 18 left right
    | throw <| IO.userError "chained join"
  verify "chained output" (inflate 18 wire == some text)
  verify "chained size" (wire.length ≤ left.length+right.length &&
    left.length+right.length ≤ wire.length+1)
  verify "chained credit" ((Splice.chain .complete 32768 0 17 left right).isNone)
  verify "chained window" ((Splice.chain .complete 5 0 18 left right).isSome &&
    (Splice.chain .complete 4 0 18 left right).isNone)
  verify "chained order" ((Splice.chain .complete 32768 0 18 right left).isNone)
  let payloads := [left,right,third]
  let some all := Splice.chainAll .complete 32768 0 23 payloads
    | throw <| IO.userError "three jobs"
  let total := (payloads.map List.length).sum
  verify "three jobs" (inflate 23 all == some (text ++ [9,1,2,3,4]) &&
    all.length ≤ total && total < all.length+payloads.length)
  verify "no jobs" ((Splice.chainAll .complete 32768 0 23 []).isNone)
  -- Fragments written at prefix-sum offsets and combined in any order.
  let fragments : List Bits := [[true,false,true],[],[true,true,false,true,true,false,true],
    List.replicate 17 true,[false,true]]
  let placed := Wire.offsets 0 fragments
  let merge (xs : List (Nat × Bits)) := (xs.map fun x => Wire.embed x.1 x.2).foldl orBytes []
  verify "fragments in order" (merge placed == pack fragments.flatten)
  verify "fragments reversed" (merge placed.reverse == pack fragments.flatten)
  verify "fragments rotated" (merge (placed.drop 2 ++ placed.take 2) == pack fragments.flatten)
  IO.println s!"checked {cuts} two-job cuts ({off} off the serial path, {late} late meetings, \
    largest gap {worst}), {workers} stitched jobs ({moved} moved), {trimmed} windowed jobs \
    ({shifted} moved), chained joins and reordered fragments"

end Checks
