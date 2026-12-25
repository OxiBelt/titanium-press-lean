# One LZMA2 stream written and read by many workers

LZMA looks serial from end to end. Its match finder keeps
search trees that every position changes. Every coded bit
moves a probability that later bits use. Its literals are
coded in contexts that depend on earlier output. Can
several workers still write the exact bytes of one serial
encoder? Can several workers read one stream and return
what the serial decoder returns? What does an encoder pay
to make that possible?

The answer to the first question is yes for an encoder
that parses segment by segment. The match finder runs in
lanes that start one window early. The token state and the
probabilities in front of a segment come from two prefix
scans over maps. Every segment is then coded on its own,
and nothing is reset between segments. The second answer
is weaker than for [DEFLATE](ParallelDecoding.md). The
window decides which bits a literal is made of, so a
worker can start only where the dictionary is reset. If
the loss of one reset is bounded, an encoder can place
resets within a fixed share of lost bytes, and a long
input still gets any number of units. Nothing here is a
measurement, and nothing describes a particular
implementation.

| Step | Object | Main theorems |
|---|---|---|
| Search in lanes | Trees without old nodes | `grow_cut`, `lane_start` |
| Choose units later | Prefixes of one list | `late_cut`, `unit_serial` |
| Search by classes | One state per class | `workers_free`, `lane_log` |
| Find the token state | Twelve states, four distances | `sync_four`, `expand_same` |
| Find the probabilities | Monotone maps, any scan | `drive_meet`, `bounded_scan` |
| Code alone | One range coder per chunk | `write_eq`, `round_trip` |
| Write | The serial bytes | `parallel_serial`, `parallel_chunks` |
| Read without a window | One chunk, two results | `window_decides` |
| Read alone | Units between resets | `stream_units`, `units_placed` |
| Choose the resets | A budget | `loss_share`, `cut_count` |
| Choose them for a whole input | Plans of blocks | `best_le`, `budget_workers` |
| Schedule | Dependent jobs | `encode_scales`, `cuts_scale` |

Threads for LZMA are not new.
[liblzma](https://github.com/tukaani-project/xz/blob/v5.4.5/src/liblzma/common/stream_encoder_mt.c)
encodes independent blocks and can decode such blocks in
parallel. The LZMA2 encoder of
[7-Zip](https://www.7-zip.org/sdk.html) works on blocks
that start with a dictionary reset, and it can run the
hashing and the trees of a match finder in two threads of
their own. [fast-lzma2](https://github.com/conor42/fast-lzma2)
builds one radix match table for a whole block with many
threads and codes slices of the block, each from fresh
probabilities. This note adds proofs of equality with a
serial encoder that resets nothing, and bounds for the
parts that stay serial. It does not claim that the methods
themselves are new.

## Trees without their old nodes

[TreeFinder](../RCompress/Algorithms/TreeFinder.lean)
models the binary trees of LZMA's match finders. A new
position descends from the root. The nodes that it meets
fall into a smaller and a greater part, and it becomes the
root above both. The descent ends at a node beyond the
window, after a fixed number of nodes, or at a node whose
common prefix reaches the `nice` limit. In the last case
the new position takes over the children of that node.

Children are older than their parents. An old node
therefore never uses up a step that a recent node needs.
**Theorem.** `grow_cut` drops every node older than s from
a tree. The rest is the tree that a finder builds when it
starts at s. This holds for every comparison of two
positions, every depth limit and every window.
`lane_start` gives the matches. With a window of D bytes a
finder that starts with empty trees at s ≤ p - D reports
at p what the serial finder reports.

`found_prefix` says more. All starts and all windows give
prefixes of one list, and each prefix ends at the distance
that is allowed. `late_cut` applies this after the search.
If a unit starts at u, or if the window shrinks, the
matches are what is left of the list that was found
before. The starts of units can be chosen after the
search.

[SuffixTree](../RCompress/Algorithms/SuffixTree.lean) has
the comparison of bytes. **Theorem.** `race_eq` covers the
loop of LZMA, which starts every comparison behind the
bytes that are known to agree. It builds the same trees
and reports the same matches as full comparisons.
`found_match` shows that every reported pair is a match
inside the window and the input.

The finder BT4 also has tables of newest positions for two
and three bytes. `newest_found` shows that such a table is
a finder of depth one, so all statements cover it. The
encoder below may use any number of finders.

## Classes as separate machines

A hash of the next bytes selects the tree of a position.
[ClassSplit](../RCompress/Algorithms/ClassSplit.lean)
treats items that fall into classes, where a step reads
and writes the state of its own class only. **Theorem.**
`order_free` holds for every schedule that keeps the order
inside each class. It ends in the serial states and makes
the serial reports. `workers_free` follows for any
division of the classes among any number of workers and
for any interleaving of these workers.

[LaneFinder](../RCompress/Algorithms/LaneFinder.lean) puts
both together. **Theorem.** `lane_log` lets a lane start
one window early while its workers divide the classes.
Every position of the lane gets the matches of the serial
finder.

Trees are values in this model. LZMA keeps them in a
cyclic array with one place for each position of the
window. **Experiment.** Threads that share one such array
spoil results. A thread that is ahead overwrites nodes
that another one still needs. An array with a place for
every position of the lane has no such conflict.

## What the tokens carry

The contexts of LZMA depend on a state with twelve values,
and a token may repeat one of the last four distances.
[States](../RCompress/Formats/LZMA/States.lean) has the
transitions of the format. **Theorem.** `sync_four` shows
that four tokens lead all twelve states to the same state,
whatever the tokens are. By `sync_three` three tokens are
enough unless the first one is a short repeat, and
`sync_sharp` shows that both numbers are the least ones.

Distances can be traced before they are known.
`reads_trace` replaces the four old distances by names and
puts the true ones in at the end. `first_only` assumes
that no token of a segment repeats a distance from before
the segment. Then only the first token can depend on those
distances. A parser can always meet this condition,
because it knows the distances of its own segment.
**Theorem.** `expand_same` draws the conclusion for the
encoder. The contexts and bits behind the fourth token of
a segment are the same for all states and distances in
front of it. A worker summarizes them at once, and the
scan over the states adds the events of four tokens.

## Probabilities as maps

LZMA keeps an 11-bit probability of a zero for every
context. A bit moves it by 1/32 of the distance to one end
of the range. A segment acts on one context through the
bits of that context alone.
[CarriedModel](../RCompress/Algorithms/CarriedModel.lean)
treats this action as a map. **Theorem.** `drive_inside`
keeps all probabilities within 31, …, 2017, and
`drive_mono` shows that the map is monotone. `drive_meet`
follows. Start at 31 and at 2017 and apply the bits. If
both runs end at the same value, every start ends there,
and the segment fixes the probability on its own.
Otherwise the recorded bits are the map.

Maps of neighbouring segments combine before any
probability is known. **Theorem.** `scan_starts` proves
that a prefix scan over a tree of any shape finds the
probabilities that the serial run has in front of every
segment. `encode_scan` concludes that segments coded on
their own give the serial bytes. The coder is an arbitrary
function of the events of one segment and their
probabilities. A state reset is a constant map, and by
`reset_absorbs` the scan needs nothing in front of it.

The two runs need not meet. `flips_open` shows that
alternating bits keep them 30 apart for ever, so recorded
bits have no bound. `drive_close` says how close the runs
come. After 148 bits at most 32 values are left.
[BoundedEffect](../RCompress/Algorithms/BoundedEffect.lean)
keeps those 148 bits and a table of 32 values.
**Theorem.** `holds_mul` shows that two such effects
combine to one, and `bounded_scan` finds the serial
probabilities with them. `size_le` bounds every effect by
180 entries at every node of the tree. One step of the
scan does a bounded amount of work for each context,
however long the segments are.

## One range coder per chunk

[RangeCoder](../RCompress/Formats/LZMA/RangeCoder.lean)
defines the coder twice. `encode` keeps the low end of the
interval as an unbounded number. `write` is the encoder of
LZMA with a low end of 33 bits, one byte that waits for a
carry and a count of the bytes 255 behind it. **Theorem.**
`write_eq` proves that both give the same bytes, however
many bytes a late carry changes. `round_trip` is the
converse direction for every model whose weights follow
from the bits so far. The decoder returns the bits, ends
with the code 0 and leaves the bytes behind the chunk
alone.

LZMA2 starts a new range coder with every chunk. A chunk
that resets nothing keeps the probabilities, the token
state and the last distances. Only these values pass from
one chunk to the next, and the scans find them.

## The bytes of the serial encoder

[Encoder](../RCompress/Formats/LZMA/Encoder.lean) combines
the parts. The serial encoder searches the whole input,
parses one segment after another and codes it with the
state and the probabilities that the segments in front of
it left. The parallel one searches in lanes and uses the
two scans. The parser is any function of a segment and the
matches at its positions. The map from tokens to contexts
and the coder are arbitrary as well.

**Theorem.** `parallel_serial` proves that both write the
same bytes, for every choice of lanes, workers, schedules
and scan trees. No state is reset. `parallel_bounded` is
the case of bounded effects. `unit_serial` covers units
that are chosen after the search. The lanes do not know
the start u of a unit. The parser drops the matches that
reach back before u, and the bytes are those of a serial
encoder whose finders start at u with empty trees.

A chunk has at most 64 KiB of code, so the division of a
segment into chunks depends on the probabilities.
**Theorem.** `parallel_chunks` allows any such division. A
serial decoder that carries the probabilities from chunk
to chunk reads all bits back and needs to know nothing of
lanes and scans. A parser may also store a segment. Its
events then name the bytes and touch no probability of the
coder.

## A literal needs the window

A DEFLATE chunk can be replayed over bytes and references
to an unknown window. The
[decoding study](ParallelDecoding.md#symbols-for-an-unknown-window)
rests on this. LZMA selects the contexts of a literal by
the top lc bits of the byte in front of it. Behind a copy
the byte at the last distance selects them too. The window
thus decides which bits the range decoder sees, and not
only which bytes are copied.

[Literals](../RCompress/Formats/LZMA/Literals.lean) has
witnesses for every lc, with lp = 0 and pb = 2.
**Theorem.** `window_decides` holds for every window size
of at least one byte. One chunk with seven bytes of code
is valid behind two windows. With lc = 3 its second
literal is 128 behind the first window and 132 behind the
second, and neither window holds either byte. No list of
bytes and references to the window gives both results. The
chunk starts with a fresh state and fresh probabilities,
so a state reset does not help. With lc = 0 the byte in
front is not used, and the witness has a literal behind a
short repeat. `tokens_symbols` is the contrast. A list of
DEFLATE tokens has one symbolic form for all windows.

## Units between dictionary resets

A chunk that resets the dictionary also drops the
properties, the probabilities and the state.
[Units](../RCompress/Formats/LZMA/Units.lean) cuts the
chunks of a stream in front of each such reset. The
decoder of a chunk body is a parameter and may read
everything since the last reset. **Theorem.**
`decode_units` proves that the units decode on their own
and that their outputs are the parts of the serial output.
By `output_none` the serial decoder fails exactly when a
unit fails. `stream_units` states this for the byte stream
with its control bytes, as an equation for every input,
trailing bytes and damaged streams included.

The headers contain the sizes. `units_placed` finds the
place of every unit by a walk over the headers, before
anything is decoded, and lets the units be written in any
order.

## Resets within a budget

A reset in front of a segment costs bytes. The segments
behind it lose their old matches and the probabilities.
[UnitCuts](../RCompress/Algorithms/UnitCuts.lean) has a
rule for the encoder. It cuts when the losses so far and
the new one are at most the share num/den of the bytes in
front of the segment. **Theorem.** `loss_share` keeps the
total loss within that share, and `within` does so at the
end of every prefix. With 1/1000 a stream of a million
bytes loses at most a thousand.

Let every segment have at least a bytes, let a cut cost at
most L bytes, and let g a num be at least den L.
**Bound.** `cut_near` finds a cut among any g + 1
neighbouring segments. By `cut_count` n segments have at
least n/(g + 1) cuts, rounded down. The number of units
grows with the input without bound, while the lost share
stays the same. `chunks_size` bounds every unit by the
size of g + 1 segments.

The sizes are those of the code, which exists only after
the coder has run. A rule that waits for them puts the
coder into the chain of decisions. **Theorem.**
`estimates_share` lets the rule read lower estimates of
the sizes and upper estimates of the losses. The true
losses stay within the share of the true sizes.

## Blocks for a whole input

An encoder that has the whole input can choose better
places than a rule that only knows the losses so far.
[BlockPlans](../RCompress/Algorithms/BlockPlans.lean)
divides a list of pieces into blocks. Each piece has the
work of its decoder and the bytes that a cut in front of
it loses. **Theorem.** `best_plan` gives a plan whose
losses stay within a budget. By `best_le` no other plan
within the budget has a shorter longest block. One pass
over the pieces decides whether a limit on the blocks is
possible (`allows_iff`). A higher limit is possible too,
so halving finds the smallest one.

The rule does not ask how many workers the decoder has.
**Bound.** Let T be its time under any greedy schedule on
p workers, and let T' be the time of any other plan within
the budget under any schedule on p workers. Then
`budget_workers` states

    p T <= (2 p - 1) T'.

With as many workers as blocks T is not longer than T'
(`budget_wide`). Such an encoder writes bytes that depend
on the input and the budget only, and never loses a factor
of two against one that asks for the number of workers.
By `blocks_needed` a speedup of s needs at least s blocks.

**Theorem.** A rule for a whole input is out of reach for
an encoder that has to decide on the way. `equal_late`
shows this for a fixed number of blocks of the same
length, whatever the delay of the encoder is. `best_late`
gives inputs of equal pieces whose best plan has its only
cut in the middle. The rule of the section above is the
one for an encoder with a limited buffer.

## Time in a cost model

[LaneSchedule](../RCompress/Cost/LaneSchedule.lean) uses
the jobs with integer costs and the greedy schedules of
the [decoding study](ParallelDecoding.md#time-in-a-cost-model).
A lane has one search job for every group of classes. A
segment is parsed when the search of its lane is done. The
carried probabilities form a chain, and so do the output
offsets. Coding and placing are separate jobs. **Bound.**
`encode_time` states for p workers

    p T <= work + (p - 1) (one search + one parse
           + all carries + one code + all offsets
           + one placement).

A single pass of the finder has a ceiling. The positions
of a class are inserted one after another. **Bound.** If
the largest class has u of every v positions, an insertion
costs f and a serial encoder costs a per byte,
`pass_ceiling` limits the speedup to a v / (f u) for every
number of workers. An input of equal bytes has one class.
Lanes remove this limit. By `lane_price`, lanes of at
least B positions insert at most 1 + D/B times the
positions of one pass.

**Model.** Let u be the sum of the costs per byte of all
phases. `encode_scales` proves that for every p and every
ε there are a number of blocks and an input length from
which every greedy schedule reaches the speedup
(1 - ε) p a / u, and that no schedule exceeds p a / u. The
window in front of a lane, the steps of both chains and
the division of the classes do not matter then.
`encode_attained` shows for all rates that the conditions
can be met. With segments of a fixed size the chain of
carries is a ceiling again (`carry_ceiling`). By
`encode_latency` only one offset and one placement are
left when everything else is done.

A unit is decoded by one worker. **Bound.** If the longest
unit costs u / v per byte of the whole stream,
`unit_ceiling` limits the speedup to a v / u. A stream
with a single dictionary reset does not gain from more
workers. `cuts_scale` combines this with the budget. Let
segments have at most S bytes, and let the walk over a
header be short compared with the decoding of a segment.
From a stream length of 2 m p (g + 1) S on, every greedy
schedule of p workers loses at most one part in m + 1. A
fixed share of lost bytes is therefore enough for a
decoder without a ceiling.

## Statements that had to change

1. A long segment does not always fix a probability, as
   `flips_open` shows. A scan that only compares the two
   ends has to pass on recorded bits without a bound. The
   bounded form replaces them.
2. Three tokens do not hide the state behind a short
   repeat. `sync_sharp` has the witness, and four tokens
   are enough.
3. Trees of different classes are independent, but their
   places in a cyclic array of one window are not. The
   statement about workers holds for trees as values, and
   the array needs a place for every position of a lane.
4. The budget rule reads sizes that depend on the
   probabilities. Without `estimates_share` every decision
   would wait for the coder of the segment before it.

## Evidence and reproduction

**Experiment.** `lake test` runs
[the LZMA checks](../Checks/ParallelLZMA.lean). They
compare the proved definitions with programs on arrays
that share no definition with them.

The finder with son arrays agrees on 270 inputs with
20927 matches, in 9000 lanes, under 1620 interleavings of
threads and after 1620 late cuts. In the same
interleavings a shared array of one window gives a wrong
result at 661 positions. A program for BT4 with the hashes
of LZMA carries the best length from its two tables to the
trees. Its 24432 matches are the records of the three
reports of the model, and 6713 of them come from the
tables alone. A unit that starts in the middle of an input
gets what is left of these lists.

An array of probabilities agrees with the scans over 28
segments with 20091 events. The contexts of these short
segments see few bits, and the two ends of the range met
in 11 of 1376 cases only. In 1200 runs of random bits the
ends met after 149 to 453 bits. The coder with machine
words agrees in 540 cases, with carries over up to 58
bytes. All 256 lists of four tokens hide the state, and
one of the 64 lists of three tokens does not.

An LZMA2 decoder on arrays reads a stream of liblzma 5.4.5
with three units. The units give the serial result there
and on 706 truncated and changed copies, 56 of which are
still accepted. The chunks of the proof were decoded
behind 7680 windows with lc from 0 to 4. For every lc the
windows give two different outputs.

The whole encoder writes 2440 bytes as five units with 23
segments and 44 chunks, two of them stored. It uses the
three finders of BT4, lanes that do not know the units,
three shapes of scan trees and all kinds of tokens. The
array decoder reads the stream. The budget rule has a run
with a share of 1/1000 and segments of 1000 bytes that
lose up to 30 bytes at a cut. It turns 2400 segments into
644 units. All 92 simulated schedules satisfy the bounds,
and 88 of them were checked to be valid and greedy.

[The checks of the plans](../Checks/BlockPlans.lean) try
all 6132 plans of 108 short inputs. For every budget the
rule finds the shortest longest block, and a program with
a queue finds the smallest loss for every limit in one
pass. On one to six workers the plans of the rule take at
most 1.42 times the best time within the budget, with the
longest blocks first. With as many workers as blocks they
take the best time.

Reference tool, separate from the Lean results: liblzma
5.4.5 decodes the stream of the whole encoder to the
input. The check stores the CRC-32 of that stream. Behind
the windows of the proof liblzma returns the outputs of
the proof, for lc from 0 to 4.

```bash
set -eo pipefail
lake build RCompress Audit
lake test > .lake/lzma.txt
grep -F 'LZMA finder passed 270 inputs with 20927 matches' .lake/lzma.txt
grep -F 'LZMA model passed 28 segments with 20091 events' .lake/lzma.txt
grep -F '706 damaged streams with 56 accepted' .lake/lzma.txt
grep -F 'LZMA encoder passed 2440 bytes in 23 segments, 44 chunks' .lake/lzma.txt
grep -F 'block plans passed 108 inputs with 6132 plans' .lake/lzma.txt
```

The audit covers the 14 modules of this study. Their theorems depend
on `propext`, `Classical.choice` and `Quot.sound` only.

## Handoff

A port has to establish the following facts. Everything
else is covered by the theorems.

1. A lane starts with empty tables and trees at least one
   window before the first position that it reports. The
   order inside every class is the order of the input. No
   thread overwrites a node that another thread of the
   lane can still visit.
2. The limit of a comparison is a function of the
   position. It may depend on the end of the whole input,
   and not on a lane or on a unit that is chosen later.
   The parser shortens matches that pass the end of its
   segment.
3. The parser reads its segment, the matches there and
   nothing that depends on earlier segments. In
   particular its prices do not come from the carried
   probabilities. Tokens end with the segment and repeat
   distances of their own segment only.
4. The decision to store a segment is made before the
   scan. A stored chunk leaves the probabilities, the
   state and the distances as they are.
5. Bits that LZMA codes with equal parts have no
   probability and no entry in the scan.
6. The literal contexts read the byte in front and, behind
   a copy, the byte at the last distance. An encoder knows
   both bytes from the input. The first four tokens of a
   segment wait for the state and the distances.
7. The first coded chunk of a unit resets everything. All
   others reset nothing. If a unit starts with a stored
   chunk, that one resets the dictionary, and the first
   coded chunk sets the properties. A unit has its own
   position count, and the byte in front of its first
   literal counts as 0.
8. Estimates for the budget are on the safe side: sizes
   are not too large and losses are not too small. The
   plan for a whole input reads the same estimates. They
   do not depend on the number of workers.
9. A decoder cuts the stream only at control bytes 1 and
   from 224 on. It checks every size against the output
   limit before it places a unit.

In the model blocks should grow with the number of
workers. `encode_scales` takes one lane per block and
2 m p blocks for a loss of one part in m + 1.

## Limits and negative results

The serial encoder here parses segment by segment without
the carried probabilities. The parsers of LZMA and liblzma
use prices from their current probabilities and carry them
on. Their output is a different stream, and the ratio of
the two is not part of any statement. It has to be
measured.

The theorems about the encoder end at bits. The decoder
returns the bits of all segments. That these bits spell
tokens, and that the tokens copy the right bytes, is
checked by programs and not proved. The decoder is told
how many bits a chunk has, where LZMA uses the size in the
header. The decoder of a chunk body is a parameter in the
theorems about units. How BT4 joins its three lists is
checked and not proved. Blocks, indexes and checksums of
the xz container are not modeled.

`window_decides` excludes a symbolic form for all chunks.
It does not exclude a worker that guesses contexts and
starts again. An encoder could also reset the state and
select contexts only by bytes that the chunk itself has
written. Such chunks might have a symbolic form, but they
were not studied.

The bound L for the loss of a cut is a hypothesis about
the data. If an input repeats a window of random bytes, a
cut costs about the size of the window. L can then be
large, and units get long. A stream that was written
without resets has one unit and no parallel decoder here.

The plan for a whole input is the best one for the given
works and losses. In truth the loss of a cut also depends
on the cut in front of it, since a match that crosses both
is lost once. How well an encoder can estimate the losses
before it codes is not part of any statement.

The cost model has equal workers, integer costs and free
dispatch. Memory bandwidth, cache misses and memory are
not counted. Lanes insert the positions of a window twice,
and each lane has trees of its own. The equality theorems
allow a scan over a tree, but the plan of the encoder has
a chain only. The constants a, f, u and tau are
parameters. A statement about real speed needs a
measurement of them.
