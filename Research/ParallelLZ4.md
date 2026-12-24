# One LZ4 frame on many workers

An LZ4 frame is a list of blocks. Every block has its
stored length in front, so a reader finds all starts by
hopping from one length to the next. A block decodes to at
most B bytes, with B between 64 KiB and 4 MiB. Independent
blocks copy only from themselves. Linked blocks may copy
from the last 64 KiB in front of them, and the
[frame description](https://github.com/lz4/lz4/blob/dev/doc/lz4_Frame_format.md)
says that this makes "multi-threaded decoding impossible".

Can many workers decode one frame, or encode one block,
and return exactly what the serial program returns, with
its errors and its limit for the output? Is there a point
from which more workers do not help?

Independent blocks need nothing but a fold over lengths
and errors when all workers are done. Linked blocks can be
decoded by many workers too, with symbols for the unknown
window as in the [DEFLATE study](ParallelDecoding.md). The
window of LZ4 is 255 bytes too long for two byte planes.
Only copies near the start of a part can reach these bytes,
and a third plane covers them. One block can be encoded in
segments. In a cost model the speedup has no limit. A
checksum of the whole content is a chain and sets one.

Nothing here is a measurement, and nothing describes a
particular implementation.

| Step | Object | Main theorems |
|---|---|---|
| Independent blocks | A fold over reports | `settle_serial`, `frame_workers` |
| Unknown lengths | Guessed places | `place_first`, `compact_placed` |
| Linked blocks | Two byte planes | `pairs_iff`, `part_exact` |
| Copies too far | A third plane | `part_full`, `part_late` |
| Without that plane | A later start | `restart_first`, `linked_exact` |
| Windows alone | One number per symbol | `window_codes`, `linked_codes` |
| Errors and limits | The first missing byte | `symbol_report`, `linked_bounded` |
| Encode one block | Joined segments | `tree_join`, `block_decodes` |
| Content checksum | Four lanes | `run_guess`, `checksum_ceiling` |
| Schedule | Jobs with costs | `block_scales`, `linked_time` |

## Independent blocks

[BlockReports](../RCompress/Formats/LZ4/BlockReports.lean)
models a block decoder as a function of its block. It
returns the bytes that it produced and the error that ended
it, if there was one. The serial decoder tests the limit
before every byte and stops at the first byte that does not
fit or at the first error, whichever comes first in the
stream. The workers know neither the limit that is left nor
the other blocks.

**Theorem.** `settle_serial` proves that a fold over the
lengths and errors finds the output length and the stop of
the serial decoder. The bytes are the beginning of the
concatenated reports. `runs_serial` allows any division of
the blocks into runs. `frame_workers` adds the rest of the
freedom. The reports arrive in any order, and their bytes
are written in any order into a buffer of the length that
the fold has found. Its content and the stop are the serial
result.

Two statements save work. `settle_enough` says that reports
behind the stop have no influence, so their workers can be
cancelled. `settle_capped` lets a worker give up behind the
first byte that exceeds the limit of the whole frame,
although its report then has the wrong length and no error.
So a limit for the output also limits the memory of each
worker.

A checksum of the stored bytes of each block needs no order
at all.

## Places before lengths

A worker does not know where its block goes before the
lengths of all earlier blocks are known. It can guess that
they are full. [GuessedPlaces](../RCompress/Core/GuessedPlaces.lean)
gives every piece the room that it can fill at most, so
block i goes to i B. **Theorem.** `place_right` proves that
the guess is right exactly when every earlier piece fills
its room. By `place_first` this holds up to and including
the first short piece and for no later one. `guessed_exact`
is the usual case: when only the last block is short,
nothing has to move.

Otherwise `compact_placed` moves the pieces to the front,
one after another in the order of the stream. A piece never
lands on a later piece that still has to move, so one
buffer is enough. The rooms may differ, which covers runs
of blocks.

## Linked blocks and 65280 positions

A copy may reach 65535 bytes back. A worker that starts at
a block without the bytes in front of it replays its tokens
over 256 byte values and one reference for each unknown
position. The DEFLATE study keeps such symbols in two byte
planes. [PagePlanes](../RCompress/Algorithms/PagePlanes.lean)
asks how large the window may be. **Theorem.** `pairs_iff`
proves that a code for the symbols in two bytes exists
exactly when the window has at most 65280 positions. The
window of LZ4 has 255 more. `trace_window` adds that they
all occur: one copy over the whole window names every
position.

With 65280 positions no pair is left over. Byte v is the
pair (v,0) and position i, counted from the oldest one, is
the pair (i mod 256, 1 + i/256). The lookup table for a
known window is the list of the 256 byte values followed by
the window. As before, each plane is an ordinary byte
expansion of the same copies.

The 255 positions are missing only at the start of a part.
A copy that begins q bytes behind the start with the
distance d reaches d - q bytes in front of it.
[NearCopies](../RCompress/Algorithms/NearCopies.lean) calls
a part near when d <= 65280 + q holds for all copies.
**Theorem.** `expands_near` proves that the symbolic replay
with 65280 positions is exact for every near part and every
history. `part_first` shows that only the first tokens
decide this, up to an output of 255 bytes.

[LinkedParts](../RCompress/Formats/LZ4/LinkedParts.lean)
states the results in the numbers of the format. By
`part_exact` a near part expands to a behind the history h
exactly when three conditions hold. Both planes exist, no
pair names one of the 65280 - |h| missing positions, and a
is the result of one lookup per pair.

## A third plane

Some parts are not near. In
[ThirdPlane](../RCompress/Algorithms/ThirdPlane.lean) a
symbol has a rank: first the 256 byte values, then the
newest 65280 positions, then the 255 oldest ones. The low
and the middle byte of the rank are the two planes, and one
more byte marks the oldest positions. **Theorem.**
`part_full` proves that three byte expansions decode every
legal part without its history. No distance is too far. The
lookup table has 255 more entries at its end, for the
oldest bytes of the window.

The third plane costs nothing before it is needed.
`part_two` proves that it is zero as long as the part is
near, and that the other planes are the two from above. By
`part_late` a worker can begin with two planes and add the
third one at the first copy that is too far, with zeros for
everything in front of it.

## A later start

Two planes can also be enough when a part is not near. The
worker starts its planes again behind every copy that is
too far, and q counts from there. The tokens in front of
the last start are the head of the part. They wait until
the window is known. **Theorem.** `restart_first` proves
that one pass over the tokens finds the earliest start that
works. `linked_exact` puts the parts together. The chain
decodes each head, resolves the planes behind it and passes
on the window. The result is the serial decoder for every
division of the stream into parts.

The price is a serial part, and `far_stream` shows how large
it can be. In a legal stream every copy can have the
distance 65535. No start in it works, and the chain decodes
all of it.

**Experiment.** Such copies are not only constructed. The
lz4 command line program, version 1.9.4 with the options
`-B4 -BD`, was given 1 MiB with a period of 40 bytes. It
writes every second block as one copy of 65531 bytes with
the distance 65520. In this stream of 16 blocks the chain
decodes 524248 of 1048576 bytes itself when every block is a
part. With three blocks for each part it decodes 196593
bytes. With four blocks or with three planes it decodes
none.

An encoder that uses no distance above 65280 makes every
sequence boundary a good start. That is `short_starts`.

## One number for each symbol

The planes keep every symbol of a part. A worker that looks
only for the next window can do with less. It moves one
number of two bytes for each symbol and keeps the last
65536 of them. A byte is its value. A position above 256 is
its own number, counted from the oldest of 65536 places. The
257 oldest positions share the number 256.

[WindowCodes](../RCompress/Formats/LZ4/WindowCodes.lean)
shows when that is enough. **Theorem.** By `window_codes`
one lookup for each of the last numbers gives the window
behind the part, unless the shared number is among them. The
table is the window in front of the part with the byte
values in its first 256 places. By `window_known` that
window does not matter when all numbers are bytes.

The output comes from a second pass, in which the serial
decoder decodes every part behind its window.
**Theorem.** `linked_codes` proves that both passes together
are the serial decoder for every division into parts. After
a part with the shared number at its end, the next one waits
for the output. So the test decides about the time and never
about a byte. The price is a second pass over almost every
part. The first pass needs no memory that grows with the
part, and it reports no errors.

## Where a linked part stops

A worker finds errors in the stored bytes alone. It cannot
see that a copy reaches in front of the stream.
[LinkedReports](../RCompress/Formats/LZ4/LinkedReports.lean)
proves that its symbols contain this error at the right
place. **Theorem.** By `symbol_report` the first symbol that
names a missing position is the first byte of the copy at
which the serial decoder stops. The bytes in front of it are
the output of the serial decoder. `part_report` and
`ranks_report` say this in two and in three planes. So a
report of a linked part follows from its planes and the
window.

The fold of the first section does not ask how a report was
made. `linked_three` combines both. For linked blocks in
any runs, with errors, with a limit and with a dictionary
in front of the frame, the fold over the reports gives the
bytes and the stop of the serial decoder. `linked_two` is
the same for two planes with a later start.

`linked_bounded` is the statement closest to a program. The
workers use three planes and stop behind limit + 1 symbols.
A chain takes the runs in order, turns the symbols into
bytes with the output in front of them and ends at the
first error or at the limit. It is the serial decoder.

## Segments inside one block

An encoder needs no new idea to encode several blocks at
once. It knows the input in front of every block, also when
blocks are linked, and `place_exact` in
[PlaceBytes](../RCompress/Core/PlaceBytes.lean) allows the
finished blocks to be written in any order.

It can also cut the input of one block into segments. A
worker parses its own segment and may copy from the window
in front of it. [SegmentJoin](../RCompress/Formats/LZ4/SegmentJoin.lean)
describes its result as a list of sequences, each a run of
literals with the copy behind it, and a tail of literals.
A block has no place for a tail in the middle. The join puts
it in front of the literals of the next sequence. A segment
without a copy only makes the tail longer.

**Theorem.** `join_tokens` proves that the joined tokens are
the concatenation, and by `join_expands` they expand to the
whole input. The join is associative. `tree_join` and
`pass_join` say that any tree of joins gives the sequences
of one serial pass with a pending run of literals, and so
the same block.

[BlockWire](../RCompress/Formats/LZ4/BlockWire.lean) has the
stored bytes: one byte for two lengths, continuation bytes
of 255 and the distance in two bytes. **Theorem.** By
`join_wire` only the first length fields of a segment
change. The pending literals go behind them, and all other
bytes are copied as the worker wrote them. `pieces_placed`
allows the segments to be written in any order at prefix
sums of their lengths. `block_decodes` closes the circle. A
reader of the joined block gets its sequences back, and
they expand to the input.

The format ends a block with literals. The last 5 bytes are
literals, and the last copy starts at least 12 bytes in
front of the end. By `ends_all` the block obeys these rules
when every segment does. `ends_last` asks for less. If the
last segment has at least 12 bytes and obeys them, the
others need not.

## The content checksum

A frame may end with a checksum of the whole content. It
reads 16 bytes at a time into four lanes.
[XXH32](../RCompress/Checksum/XXH32.lean) looks at one lane.
A word w takes the state s to rot(s + w P2, 13) P1 modulo
2^32 with two odd constants. **Theorem.** `step_state` and
`step_word` prove that this is a bijection of the states for
every word and a bijection of the words for every state.
By `run_guess` two states agree behind any list of words
only if they agree in front of it. `stripes_guess` says the
same about the four lanes together. A worker that guesses
the lanes in the middle of the content has the right lanes
at its end only if the guess was right.

`hash_append` shows what a later piece needs: the lanes
behind the earlier one and the length. `step_affine` proves
that the step is of the form a s + b for no word. The rules
that join two CRC-32 or two Adler-32 values are built on
maps of that kind, so they do not carry over. This is no
proof that every other rule fails. Any map of the 2^32
states of a lane can be written down as a table.

## Time in a cost model

[FrameTime](../RCompress/Cost/FrameTime.lean) uses the jobs
and the greedy schedules of the
[DEFLATE study](ParallelDecoding.md#time-in-a-cost-model).
All costs are parameters.

**Bound.** Let a block cost d per byte, in a decoder or in
an encoder, and have at most S bytes. `block_time` bounds
the time T of p workers for N bytes by

    p T <= d N + (p - 1) d S.

That is the work divided by p and at most one block more.
**Model.** `block_scales` turns this into a speedup of
(1 - 1/m) p for every frame with at least m (p - 1) S bytes,
and `block_unbounded` says that no number is an upper limit.

**Bound.** With a content checksum at h per byte
`checksum_floor` gives T >= h N for every number of workers.
`checksum_ceiling` follows. No schedule is more than
1 + d / h times as fast as the serial decoder. More workers
stop paying soon. By `checksum_enough` p >= d / h workers
need at most twice the time h N and one block more. An
encoder has the same ceiling, since `serial_ceiling` of the
DEFLATE study holds for every plan with such a chain.
Checksums of the blocks have no such limit.

**Bound.** For linked blocks `linked_time` adds one window
step for each part, and the heads when there are only two
planes. A window has a fixed size. Without heads this is the
plan of the DEFLATE study, so the speedup has no limit when
the parts grow with the number of workers. But it starts
low. Let the serial decoder cost a per byte, and let a
worker need dc for the planes and rc for the lookups.
`rate_ceiling` gives a speedup of at most p a / (dc + rc).
If dc + rc is 3 a, three workers gain nothing.

Heads are a serial part. `linked_floor` says that no number
of workers is faster than one worker on all heads.

All starts are known, so workers can prefer the front of
the stream. If they do, `front_first` bounds the time in
which the first k parts are complete by the time that one
worker needs for the same jobs.

## Statements that had to change

1. A start 255 bytes later does not always make two planes
   enough. The copies behind the new start have distances
   up to 65535 as well, and q counts from the new start, as
   `far_stream` shows. The bytes in between help only if
   the worker knows them before it begins the planes. Then
   they enter the low plane as they are, the positions
   still count from the old start, and `part_later` proves
   that every legal continuation is exact.
2. The end rules do not follow from the last segment alone.
   A last segment of three literals obeys them, and the
   copy in front of it is too close to the end.
   `ends_short` is this example.
3. The limit cannot be tested at a guessed place. The true
   place of a piece is never behind the guessed one, but it
   can be in front of it. A piece that does not fit where it
   was guessed may still fit.

## Evidence and reproduction

**Experiment.** `lake test` runs
[the LZ4 checks](../Checks/ParallelLZ4.lean). The proved
functions are compared with separate loops over byte arrays
that share no definition with them.

For independent blocks, 200 generated lists with full,
short, empty and failing blocks are tested with every limit
up to one byte more than their length and with every
division into runs. Of the 3074 combinations of list and
limit 2391 stop at the limit and 381 at an error. In 66
lists a short block makes later ones move.

Small windows of 9 to 20 bytes test linked blocks at every
division of four blocks into runs, with and without a
dictionary. In 512 of 14400 comparisons the serial decoder
stops at a copy that only the planes reveal. The real window
is used for 52 copies with distances from 65279 to 65535
near the start of a part, of which 15 are too far for two
planes. Some histories have exactly the bytes that the copy
needs, others one byte less. In long streams with many
copies of the largest distances 104 parts start later, and
the chain decodes 316235 bytes itself. With three planes it
decodes none.

Generated text is parsed as a whole or in segments of 1 to
64 bytes. All 540 joined blocks decode to their input,
33162 segments have no copy and 2574 no tail. When no
segment follows the end rules, 104 of 180 blocks break
them.

In a window of 300 bytes, streams are cut into parts of
several lengths and decoded in two passes. All 96 results
agree with a separate loop. Of the windows 38 follow from
the numbers, and 274 have a shared one and come from the
output.

The hash agrees with six known values. The maps of 84 lists
of 1 to 300 words are not affine. A block of the lz4 command
line program gives its text back, and the model writes the
same bytes for its sequences. Another frame of that program
has two linked blocks. The second one begins with the
distance 65520, so it needs the third plane or a later
start. All 375 simulated schedules satisfy the definition of
a valid greedy schedule and the bounds.

```bash
set -eo pipefail
lake build RCompress Audit
lake test > .lake/lz4.txt
grep -F 'checked 3074 block frames (2391 end at the limit' .lake/lz4.txt
grep -F '14400 linked frames (512 with a copy in front of the stream)' .lake/lz4.txt
grep -F '52 distances at the cut-off (15 too far), 104 later starts' .lake/lz4.txt
grep -F '540 joined blocks (33162 segments without copies' .lake/lz4.txt
grep -F '38 windows from single numbers and 274 with a shared one' .lake/lz4.txt
```

The audit covers the 12 new modules. Their theorems depend
on `propext`, `Classical.choice` and `Quot.sound` only.

## Handoff

A port has to establish the following facts. Everything
else is covered by the theorems.

1. The report of a block is what the serial decoder would
   say about this block. A stored length or a block checksum
   that is wrong is an error without bytes at the place of
   the block.
2. The fold goes through the reports in the order of the
   stream. It tests the limit before the error of the same
   block. Everything behind the first stop is dropped.
3. A worker may stop behind limit + 1 bytes or symbols and
   may not stop earlier because of the limit.
4. Pieces at guessed places move in the order of the stream,
   and a move may overlap itself. Nothing is known about the
   limit before all earlier lengths are known.
5. The dummy windows have 65535 entries. Entry i < 255 is
   (i,0), and entry 255 + i is (i mod 256, 1 + i/256), with
   the oldest byte first. Literals write zero to the high
   plane. Both planes execute the same copies, overlap
   included.
6. A copy that reads one of the first 255 entries is too far
   for two planes. This is the only additional test, and no
   counter is needed for it. Every other rule for a token is
   that of the serial decoder. The two planes go on
   unchanged. The third plane begins here with 255 ones, then
   zeros up to the current position, and executes this copy
   and all later ones. Literals write zero to it.
7. A symbol has the rank v = low + 256 high + 65536 third.
   Below 256 it is a byte. Below 65536 it is byte v - 1 of
   the last 65535 bytes in front of the part, and otherwise
   byte v - 65536 of them, both counted from the oldest one.
8. When only h < 65535 bytes are known in front of the part,
   dictionary included, a symbol for one of the 65535 - h
   oldest bytes is missing. The part ends in front of the
   first missing symbol with the error for a distance that
   is too large.
9. The next part needs the last 65535 bytes of this one. A
   chain that resolves them first has a constant amount of
   work for each part. By `fill_range` and `seek_range` the
   rest can be resolved later, in any order and by any
   worker. The first part of a frame knows its history and
   needs no symbols.
10. In an encoder the place of a segment needs the lengths of
    all earlier segments with their changed first fields. One
    pass over the parses finds the pending literals and these
    lengths.
11. The last segment has at least 12 bytes and obeys the end
    rules, or every segment that can be the last one does.

An encoder that is under control should use independent
blocks when many workers will decode the frame. If it links
its blocks, it should use no distance above 65280. The
content checksum fits when a speedup of 1 + d / h is enough.
Block checksums protect the stored bytes without this limit.

## Limits and negative results

The theorems about linked blocks start from tokens. How a
block is read is modeled in BlockWire for blocks that the
model writes, and the check adds blocks of another program.
There is no proof that a reader accepts every block that the
format allows. The frame header, the hops over the stored
lengths and skippable frames were not modeled, and neither
was a reader that receives its input in pieces.

How a worker finds its copies is outside the model, and so
is the loss of compression when segments are parsed alone.
The planes take two or three times the memory of the output.
**Hypothesis.** Ordinary encoders need the third plane for
few parts, except for data with a short period. The missing
experiment is a count over the frames of a corpus.

The four lanes of the checksum are four chains, so up to
four workers could share them, and h would be the cost of
one lane. The bound does not say that a decoder has to
compute the checksum. It says what the checksum costs when
it does.

The model has equal workers, integer costs and free
dispatch. Memory bandwidth and cache misses have no cost in
it, and all constants are parameters. A statement about real
speed needs a measurement of them.
