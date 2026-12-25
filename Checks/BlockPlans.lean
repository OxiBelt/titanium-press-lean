import Checks.ParallelDecoding

/-! The budget rule for blocks against all plans of short inputs, against an array program for
    long ones, and the time of its plans on several workers. -/

namespace Checks.BlockPlans
open RCompress BlockPlans
open Checks.ParallelDecoding (roll)

/-- Pieces with random works and losses. -/
def pieces (count most seed : Nat) : List Piece := Id.run do
  let mut s := roll (seed*7919+count)
  let mut out := []
  for _ in [:count] do
    s := roll s
    let work := s/65536%most+1
    s := roll s
    out := ⟨work,s/65536%most⟩::out
  return out

/-- The works of the blocks and the losses of the plan whose cuts are the bits of `mask`. -/
def divide (ps : Array Piece) (mask : Nat) : Array Nat × Nat := Id.run do
  let mut works := #[0]
  let mut lost := 0
  for h : k in [:ps.size] do
    if 0 < k && mask.testBit (k-1) then
      works := works.push 0
      lost := lost+ps[k].loss
    works := works.modify (works.size-1) (·+ps[k].work)
  return (works,lost)

/-- The time of p workers that take the blocks from the longest to the shortest one. -/
def timeOf (p : Nat) (works : Array Nat) : Nat := Id.run do
  let mut free := Array.replicate p 0
  for w in works.qsort (· > ·) do
    let mut first := 0
    for k in [1:p] do if free[k]! < free[first]! then first := k
    free := free.modify first (·+w)
  return free.foldl max 0

/-- The smallest loss with blocks of at most m, by a queue of the starts that are open and
    not worse than a later one. One pass over the pieces is enough. -/
def cheapest (ps : Array Piece) (m : Nat) : Option Nat := Id.run do
  let mut before := #[0]
  for q in ps do before := before.push (before[before.size-1]!+q.work)
  let mut sums := #[0]
  let mut queue := #[0]
  let mut head := 0
  for at_ in [1:ps.size+1] do
    while head < queue.size && before[at_]!-before[queue[head]!]! > m do head := head+1
    if head = queue.size then return none
    let own := if h : at_ < ps.size then ps[at_].loss else 0
    let sum := sums[queue[head]!]!+own
    sums := sums.push sum
    while head < queue.size && sums[queue[queue.size-1]!]! ≥ sum do queue := queue.pop
    queue := queue.push at_
  return some sums[ps.size]!

/-- All plans of short inputs. Returns the inputs, the plans, and the largest time of the rule
    on p workers in percent of the best time that any plan within the budget has. -/
def short : IO (Nat × Nat × Nat) := do
  let mut inputs := 0
  let mut plans := 0
  let mut worst := 100
  for count in [1:10] do
    for seed in [:12] do
      let list := pieces count (if seed%2 = 0 then 5 else 40) seed
      let ps := list.toArray
      let all := (Array.range (2^(count-1))).map (divide ps)
      let total := (list.map Piece.loss).sum
      inputs := inputs+1
      plans := plans+all.size
      for budget in [0,total/8,total/3,total/2,total] do
        let within := all.filter (·.2 ≤ budget)
        let limit := within.foldl (fun m plan => min m (plan.1.foldl max 0)) (workOf list)
        verify "the rule finds the shortest longest block" (best budget list = limit)
        let mine := within.filter fun plan => plan.1.foldl max 0 = limit
        for p in [1:7] do
          let least := within.foldl (fun t plan => min t (timeOf p plan.1)) (workOf list)
          for plan in mine do
            let time := timeOf p plan.1
            verify "the rule is good on several workers" (p*time ≤ (2*p-1)*least)
            if plan.1.size ≤ p then verify "the rule is the best" (time = least)
            worst := max worst (100*time/least)
      for m in [:workOf list+1] do
        let some_ := all.filter (·.1.foldl max 0 ≤ m)
        let least := some_.foldl (fun l plan => match l with
          | none => some plan.2
          | some l => some (min l plan.2)) none
        verify "one pass finds the smallest loss" (match list with
          | [] => true
          | q::rest => BlockPlans.least m q.work rest = least)
        verify "the queue finds it too" (cheapest ps m = least)
  return (inputs,plans,worst)

/-- The rule for blocks of one length, against its cuts by counting. -/
def lengths : IO Nat := do
  let mut cases := 0
  for blocks in [2:7] do
    for n in [1:200] do
      let size := (n+blocks-1)/blocks
      let mut cuts := #[]
      let mut at_ := size
      while at_ < n do
        cuts := cuts.push at_
        at_ := at_+size
      let mine := (Array.range (n+3)).filter (equal blocks n)
      verify "equal blocks" (mine = cuts && cuts.size < blocks)
      cases := cases+1
  return cases

/-- With a budget for one cut, the only best plan of 2 k equal pieces has the cut behind k. -/
def middles : IO Unit := do
  for k in [1:6] do
    let list := List.replicate (2*k) (⟨1,1⟩ : Piece)
    let all := (Array.range (2^(2*k-1))).map (divide list.toArray)
    let limit := best 1 list
    let mine := all.filter fun plan => plan.2 ≤ 1 && plan.1.foldl max 0 = limit
    verify "the best cut is in the middle" (limit = k && mine.map (·.1) = #[#[k,k]])

end Checks.BlockPlans

namespace Checks
open BlockPlans in
def blockPlans : IO Unit := do
  let (inputs,plans,worst) ← short
  let cases ← lengths
  middles
  verify "the rule can be late" (worst > 100)
  IO.println s!"block plans passed {inputs} inputs with {plans} plans, the budget rule takes at \
    most {worst} percent of the best time; {cases} lengths have equal blocks"

end Checks
