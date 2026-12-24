# One DEFLATE stream decoded by many workers

A decoder reads a DEFLATE stream from its first bit to
its last. A worker that starts in the middle can read the
codes of a block, but a copy may reach into 32 KiB of
output that it has not seen. Can several workers decode
one stream and return exactly what the serial decoder
returns, rejected inputs included? How much of the work
stays serial, and does that part limit the speedup?

The answer to the first question is yes for every set of
start positions. Workers decode with symbols in place of
the unknown bytes. Each chunk then acts as a map from the
window in front of it to the window behind it. The maps
combine before any window is known, and every chunk is
resolved on its own. The answer to the second question is
a cost model. In it the serial part is a constant number
of window steps per chunk, and a chunk size that grows
with the number of workers makes it as small as desired.
Nothing here is a measurement, and nothing describes a
particular implementation.

| Step | Object | Main theorems |
|---|---|---|
| Find starts | Bytes 00 00 FF FF | `flush_marked`, `work_shift` |
| Read blocks | Runs between starts | `walk_work`, `decode_read` |
| Decode alone | Two byte planes | `expands_trace`, `expands_planes` |
| Find the windows | Maps, any scan | `tree_windows`, `expands_chunks` |
| Resolve | One table per window | `decoder_decode` |
| Bound the memory | Rounds of runs | `rounds_stream` |
| Schedule | Dependent jobs | `chain_time`, `linear_scaling` |
| Wrong starts | A rule for the queue | `chain_read`, `wrong_starts` |

Decoding with symbols for an unknown window is known from
[pugz](https://arxiv.org/abs/1905.07224) and
[rapidgzip](https://arxiv.org/abs/2308.08955). The
[rapidgzip description](https://github.com/mxmlnkn/rapidgzip)
calls the propagation of windows a serializing step. This
note adds proofs of equality with the serial reader, a
form in two planes that an ordinary byte decoder can run,
and bounds for the propagation.

## Symbols for an unknown window

[Provenance](../RCompress/Algorithms/Provenance.lean)
replays a token list over any alphabet. A copy moves
symbols and never looks at them. **Theorem.** `replay_iff`
shows that replay over the bytes is the existing
semantics `Expands`. `replay_map` is naturality: mapping
the history and the literals through any function maps the
output through it, and both sides fail together.

The alphabet `Sym n` has the 256 bytes and one reference
for each position of an unknown window of n bytes. `trace`
replays a list from the window of references and uses no
history. **Theorem.** `expands_trace` holds for every
history h, short or long, when the format's window is at
most n. The list expands against h to a exactly when the
trace exists, no reference in it names one of the n - |h|
missing positions, and a is the trace with every reference
replaced by its byte. `trace_total` says when the trace
exists: every token satisfies the length and window rules.
The amount of history plays no part in that.

With n bytes of history the middle condition is empty and
`decode_frame` is an equation between the two decoders.

## Two byte planes

A symbol fits in two bytes. Byte v is the pair (v,0) and
position i is the pair (i mod 256, 128 + i/256).
[SymbolPlanes](../RCompress/Algorithms/SymbolPlanes.lean)
proves that this is injective for n up to 32768 and that
the second byte is zero for bytes only.

**Theorem.** `low_plane` and `high_plane` are instances of
naturality. Each half of the trace is an ordinary byte
expansion of the same copies. The low plane starts from
the window i mod 256 and takes the literals. The high
plane starts from 128 + i/256 and takes a zero for every
literal. A byte decoder that executes each copy twice
therefore computes the symbols.

A table with 65536 entries holds v at entry v and window
byte i at entry 32768 + i. `look_resolve` proves that the
entry with index low + 256 high is the resolved byte.
`expands_planes` states the whole result without symbols:
two byte expansions, one test on the indices and one
lookup per byte.

[PlaneDecoder](../RCompress/Algorithms/PlaneDecoder.lean)
puts these steps into one function of bytes. **Theorem.**
`decoder_decode` proves that it equals the serial `decode`
for every history and every division of the token list.
`decoder_rounds` divides the chunks into rounds. A round
needs the last n bytes of the output in front of it and
nothing else. `decoder_first` lets the ordinary decoder
take the first chunk of a round, whose history is known.

## Windows as maps

The last n symbols of a chunk, with the unknown window in
front when the chunk is short, say where every byte of the
next window comes from. [WindowMaps](../RCompress/Algorithms/WindowMaps.lean)
treats this tail as a map. **Theorem.** `tail_append`
gives the map of two concatenated chunks as the
composition of their maps. Composition is associative and
has the unknown window as its unit. `frame_carry` says
that the map takes the true window in front of a chunk to
the true window behind it.

[TreeScan](../RCompress/Core/TreeScan.lean) proves that a
prefix scan over any binary tree returns the states of
the serial run, and that `balance` attains the least
possible depth, the rounded-up logarithm of the number of
chunks. **Theorem.** `tree_windows` applies this to the
maps. A chain, a tree and any other scan yield the same
windows. `expands_chunks` is the main statement. For any
chunks, the serial expansion of their concatenation exists
exactly when every chunk has a trace and none refers to a
position in front of the stream. Its bytes are the chunks
resolved with the scanned windows. `assemble_decode` says
the same about the decoder as a function.

A tree combines maps before a window exists. On planes
`combine_compose` shows the price: two table lookups per
position where a chain needs one.

## Clean tails

A tail without a reference is a constant map. **Theorem.**
`clean_iff` proves the converse as well: only such tails
are constant. `clean_absorbs` shows that they absorb every
map in front of them, and `windows_clean` cuts the chain
there. The windows behind a clean chunk need nothing in
front of it. `clean_tail` gives the test. The chunk has at
least n symbols and the last n are bytes. In the planes
the last n high bytes are zero. After that point
`trace_clean` lets the worker continue with one plane.

An encoder can arrange this. In
[Lineage](../RCompress/Algorithms/Lineage.lean) it keeps
one flag per output position. A literal is clean, a copied
byte has the flag of its source, and the window in front
of the segment is not clean. **Theorem.** `lineage_exact`
proves that a flag is true exactly when the byte is the
same for every window. `clean_lineage` cuts the chain
exactly when the last n flags are true. `tidy_clean` is a
rule for the encoder. From some token on every copy reads
clean bytes only, and at least n bytes follow. For a copy
that overlaps itself the first d source flags are enough.
`tidy_literals` shows that the rule can always be met.

## Where workers start

[BlockWalk](../RCompress/Algorithms/BlockWalk.lean) is
independent of the format. A block reader returns the
block at a position and the position behind it. A worker
reads blocks from its start up to the final block or to a
boundary where some worker started. The accepted runs are
those on the chain from the true start. **Theorem.** For
every set of starts, `walk_work` proves that the accepted
runs are the serial blocks grouped at the starts.
`group_stops` adds that every start that is a serial
boundary is used and no other one is. `read_honest` covers
all other policies. Workers may stop at any boundary, fail
or give up. If the chain of their reports reaches the
final block, it is the serial result.

[ParallelRead](../RCompress/Formats/Deflate/ParallelRead.lean)
instantiates this with the existing DEFLATE block reader,
whose tokens do not depend on earlier output. **Theorem.**
`decode_read` is an equality of functions between the
parallel decoder and `readStream`. It covers the output,
the bytes behind the stream, a preset history, the output
limit and every rejected input, for any set of bit
positions. The [zlib](../RCompress/Formats/Zlib.lean) and
[gzip](../RCompress/Formats/Gzip/Member.lean) readers call
`readStream`, so the equation applies inside them.
`workers_read` allows any exact expansion of the runs,
such as a tree of windows. `join_sound` is `read_honest`
for complete streams. `chain_read` says which reports are
needed. Only the workers on the chain have to arrive, and
all others may be cancelled. `limited_read` applies it to
workers that give up when their run exceeds the output
limit. A wrong start cannot claim more memory than a right
one then.

[ParallelRounds](../RCompress/Formats/Deflate/ParallelRounds.lean)
bounds the memory for the output. A round takes a few runs
from the chain and decodes them with the last 32768 bytes
in front of them. It passes on the next window, the
position and the rest of the output limit, and nothing
else. **Theorem.** `rounds_stream` proves that rounds of
any sizes give the result of the serial reader for every
input. `rounds_join` carries all statements about one join
over to rounds.

[FlushMarks](../RCompress/Formats/Deflate/FlushMarks.lean)
treats the usual search. **Theorem.** `flush_marked` shows
that the end of every empty stored block is a byte
boundary behind 00 00 FF FF. The search misses none of
them. It may find others, inside stored data for example.
`work_shift` shows that a worker at a byte boundary can
read the remaining bytes as a stream of its own.

## Time in a cost model

[GreedySchedule](../RCompress/Cost/GreedySchedule.lean)
models jobs with integer costs that may need the results
of other jobs, on p equal workers. A schedule is greedy
when a worker is idle only while every job that has not
started waits for an unfinished one. **Bound.**
`greedy_makespan` extends the classical bound for list
scheduling to dependent jobs. p times the makespan is at
most the total work plus p - 1 times the longest chain.
[GreedyExists](../RCompress/Cost/GreedyExists.lean) proves
that every plan has a valid greedy schedule.

[ParallelScan](../RCompress/Cost/ParallelScan.lean) gives
chunk k the costs d(k) for decoding, w(k) for the window
behind it and r(k) for resolving. Only the windows form a
chain. There is no barrier between the phases. **Bound.**
`chain_time` states, with longest costs D and R and all
windows together costing W,

    p T <= sum d + sum r + W + (p - 1) (D + W + R).

`list_scheduling` is the case without dependencies.
`merge_latency` bounds the time behind the last decoded
chunk by the same formula without the decoding costs.

**Model.** Let a serial decoder cost a per byte and the
two phases together c per byte. `linear_scaling` proves
that for every p and every ε there are a number of chunks
and a stream length from which some schedule reaches the
speedup (1 - ε) p a / c, and that no schedule exceeds
p a / c. The number of workers has no ceiling.

`round_tradeoff` is the form for a long stream with
bounded memory. The stream is decoded in rounds, one after
another, with m p chunks of S bytes each. If decoding and
resolving S bytes costs at least m p window steps, the
speedup of all rounds together is at least m/(m + 2) of
p a / c. If it costs at most b p window steps, the output
of a round is complete within (m + (m + 1) b) p window
steps of its last decoded chunk. Neither bound depends on
the number of rounds. The latency per worker is a
constant.

**Hypothesis.** A window step costs about as much as
resolving 32 KiB of output. If so, m p tau <= c S asks for
chunks of m p 32 KiB times the share of resolution in c.
With 16 workers, m = 8 and a share of one third this is
1.4 MiB. The missing experiment is a measurement of the
three costs in a port.

Three ceilings hold for every number of workers.
`serial_ceiling` covers any chain of jobs. `window_ceiling`
is the chain of windows with a fixed chunk size S: the
speedup is at most a S / tau, where a window step costs
tau. `writer_ceiling` is a writer that takes the chunks
one after another. A tree removes the second one.
[TreeWindows](../RCompress/Cost/TreeWindows.lean) proves
`tree_time` for 2^e chunks, with 2 e window steps on the
longest path and at most two per chunk in total.
`tree_scales` keeps S fixed and reaches the rate
p a / (c + 4 tau / S) on long streams.

Clean tails also remove the ceiling of the window chain.
[CleanChain](../RCompress/Cost/CleanChain.lean) drops the
needs that a clean chunk does not have. **Bound.** In
`cut_time` only the longest uncut part of the chain is on
the longest path. If one of any g neighbouring chunks is
clean, `cut_scales` keeps S fixed and reaches the rate
p a / (c + tau / S) for every p. There is still a single
window step per chunk, where a tree has up to two. The
price is paid by the encoder, which has to follow the rule
for clean tails.

These theorems count the accepted chunks only. Wrong
starts add work, and an input can hold many of them.
**Experiment.** Twenty marks in one stored block made
twenty workers read the whole rest of the stream. The 21
runs held 4011 tokens, the stream 281.

[ChainFirst](../RCompress/Cost/ChainFirst.lean) has a rule
that makes such work harmless. A start is known to be
right when the accepted run in front of it has ended. A
job that is known and ready is taken before any wrong
start. **Bound.** `wrong_starts` proves for this rule that
the output is complete within the time that one worker
needs for the accepted chunks, for any number of wrong
starts of any length. That is c / a times the serial time
plus the window steps. `chain_first` is the general form.

## Placement

Output offsets are prefix sums of the symbol counts and
are known before any window is. [PlaceBytes](../RCompress/Core/PlaceBytes.lean)
is the byte-level companion of the
[bit-level merge](ParallelJobs.md#fragments-at-prefix-sum-offsets).
**Theorem.** `place_jobs` proves that pieces written at
these offsets in any order equal the concatenation, and
that the rest of the buffer keeps its contents.
`decoder_placed` applies it to the chunks. Each one is
resolved and written on its own, in any order, and the
buffer ends with the output of the serial decoder.
`place_fragments` is the case of an encoder that ends
every piece at a byte boundary.

## Statements that had to change

1. Decoding without history needs a dummy window that is
   at least as long as the format's window. With fewer
   positions a legal distance has no symbol. The theorems
   about decoding carry the hypothesis `p.window ≤ n`.
2. The latency behind the last decoded chunk is not a
   multiple of p window steps alone. That chunk has yet to
   be resolved, and its size is a free parameter.
   `group_latency` has the form p tau + 2 R. When a chunk
   resolves in at most q window steps, `worker_latency`
   gives (1 + 2 q) tau per worker.
3. A clean tail needs n symbols. A chunk that is shorter
   than the window is never clean, even if it consists of
   literals. Its successor still sees older bytes.

## Evidence and reproduction

**Experiment.** `lake test` runs
[the parallel decoding checks](../Checks/ParallelDecoding.lean).
It divides 80 generated token lists at every subset of
their boundaries, 6144 divisions in total, with windows of
1, 5, 7, 16 and 600 bytes and histories that are empty,
short, exact and long. Chains, balanced trees and trees
that hang to either side are compared with the serial
expansion. In 14 lists the serial decoder rejects a
distance, in 9 of them although every chunk decodes alone.
A program on byte arrays with one real table, written
without the proved definitions, agrees on 240 divisions.
Writing the accepted ones of these from the last chunk to
the first gives the same bytes.

An encoder that follows the rule for clean tails keeps
2670 of 2912 random copies, and all 180 tails are clean. A
stream with blocks of all three kinds has five marks at
block boundaries. A sixth lies in stored data in front of
a complete DEFLATE stream. The worker there succeeds, and
its run is dropped. The stream, its 147 prefixes, 147
versions with one inverted bit and a second stream with a
distance before its start agree with the serial reader in
621 comparisons. Six of them use the full window of 32768
bytes, as does the array program on the same runs. The
others are repeated with a limit for the workers, with
every worker off the chain cancelled and in rounds of one
to three runs. All 472 simulated schedules satisfy the
definition of a valid greedy schedule and the bounds. In
100 of them four wrong starts compete with the chain under
the rule above, and in 100 others clean chunks cut it.

```bash
set -eo pipefail
lake build RCompress Audit
lake test > .lake/parallel.txt
grep -F 'checked 6144 chunk divisions (66 token lists' .lake/parallel.txt
grep -F '9 of them for their history only' .lake/parallel.txt
grep -F '621 parallel reads (5 right marks, 1 wrong' .lake/parallel.txt
```

The audit covers the 17 new modules. Their theorems depend
on `propext`, `Classical.choice` and `Quot.sound` only.

## Handoff

A port has to establish the following facts. Everything
else is covered by the theorems.

1. The dummy windows are exactly i mod 256 and
   128 + i/256, with i = 0 for the oldest byte. Literals
   write zero to the high plane. Both planes execute the
   same copies, overlap included.
2. A worker checks every distance against the window limit
   of the serial decoder and against nothing else. It does
   not know the history, so it cannot reject a distance
   that reaches before the stream.
3. When the number h of known bytes in front of a chunk is
   less than n, a pair with a high byte of 128 or more and
   an index below 32768 + n - h rejects the stream. Preset
   dictionary bytes count as known. Chunks behind the
   first n bytes need no test.
4. A worker stops only at a block boundary. Passing a
   marked position inside a block means that the mark was
   wrong. A run is accepted when the accepted run before
   it stops exactly at its start. The success of a worker
   says nothing about its start.
5. Failures, limits and trailing bytes come from the
   accepted runs alone. A failure on another run is
   dropped. A failure on the chain means that the serial
   decoder fails too. The theorems do not say which error
   it reports. A port can find out by running its ordinary
   decoder again from the start of the failing run. By
   `rounds_read` the window and the limit that are left
   there are all it needs.
6. The next window is read completely before the table is
   overwritten. A chunk with fewer than n symbols takes
   the rest from the dummy windows.
7. A worker may stop with a failure when its run exceeds
   the output limit. The total is checked on the chain.
8. Resolution may run in any order and on any worker once
   its window exists. Offsets come from symbol counts.
9. Work at wrong starts is lost, and an input can hold many
   marks that each begin a long valid run. A port needs a
   bound for that work. It can cancel a worker when the
   chain has passed its start, and it can limit how far
   ahead workers start. `chain_read` covers both. A worker
   that ends a job of the chain takes the next known job of
   the chain before any other one. By `wrong_starts` the
   time is then bounded even if nothing is cancelled.

Choose a chain of windows and let the chunk size grow with
the number of workers. In the model m = 8 chunks per
worker with m p tau <= c S keep at least 80 percent of the
ideal rate. When the encoder is under control, a clean
tail in every g-th chunk removes this rule for the chunk
size. A tree is worth its double work only when the chunk
size is fixed, no tail is clean and the chain is the
bottleneck.

## Limits and negative results

The parallel cost per byte includes two phases. If c is
twice the serial cost, two workers gain nothing, because
no schedule exceeds p a / c. Known windows help: the first
chunk of a round and everything behind a clean tail need
one plane and no resolution.

A stream without block boundaries that the search finds
has one chunk. The theorems hold for any other source of
positions, including bit positions, but finding them is
outside this study. The longest run between accepted
starts enters the time bound with a factor of almost one,
so evenly spaced marks matter as much as their number.

The model has equal workers, integer costs and free
dispatch. Memory bandwidth, cache misses and the search
for marks have no cost in it. Symbols take twice the
memory of the output, and the model does not count memory
at all. The constants a, c and tau are parameters. A
statement about real speed needs a measurement of them.

Symbols need a token list that does not depend on the
window. LZMA has none, because the window selects the
contexts of its literals. The
[LZMA study](ParallelLZMA.md#a-literal-needs-the-window)
has a witness.

Rounds bound the memory for the output only. The input is
one complete list of bytes, and a reader that receives it
in pieces was not modeled. The checksums of the wrappers
combine from partial sums as in
[the job study](ParallelJobs.md#checksums).
