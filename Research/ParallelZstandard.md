# One Zstandard stream on many workers

A Zstandard frame stores the size of every block. A walk
over the headers finds all block starts, so no worker has
to guess where to begin. Three other things keep a worker
from decoding blocks in the middle of a frame. A block may
use the entropy tables of earlier blocks. Its offsets may
repeat earlier offsets. Its copies may reach megabytes
back. Can many workers decode one frame and return exactly
what the serial decoder returns, rejected inputs included?
Can many workers write one frame? Which parts stay serial?

The answer to the first question is yes for every division
of the blocks into groups. Only short facts pass from
group to group: the last definition of each table, the
effect on the repeat offsets and the length. A group then
executes its copies with references to absolute positions
of the output. The references are filled when the output
in front of the group is final. The answer to the second
question is yes for an encoder that starts over at fixed
places. The answer to the third question is a cost model.
In it the rate grows with the number of workers without a
ceiling, as long as the stream stores where its segments
start and no checksum covers the whole output. The model
also names the price, which is memory. Nothing here is a
measurement, and nothing describes a particular
implementation.

| Step | Object | Main theorems |
|---|---|---|
| Find the blocks | Stored starts as hints | `startGroups_blocks`, `starts_honest` |
| Find the tables | Last definition of each table | `open_sites`, `openApart_eq` |
| Read the offsets | Origins and effects | `compose_apply`, `settle_symbolic` |
| Find the places | Any scan over effects and lengths | `tree_places`, `perform_draft` |
| Copy ahead | Bytes and absolute references | `fill_serial`, `commit_serial` |
| Store the symbols | A byte and a 16-bit number | `pair_injective`, `planes_serial` |
| Decode a stream | Groups of blocks | `blocks_apart`, `stream_groups` |
| Encode a stream | Segments that start over | `startOver_jobs`, `jobs_frame` |
| Decode frames apart | Stated sizes | `frames_apart`, `cut_stream` |
| Schedule | Dependent jobs | `shared_time`, `shared_scaling` |
| Count the work | Groups in flight | `hostile_work` |

The note continues
[the study of DEFLATE](ParallelDecoding.md), which names
earlier work on symbols for unknown bytes. Its prefix
scans, its placement of bytes and its schedules are used
again. Its windows are not. A Zstandard window is too
large to pass from group to group.

## Block starts

The header of a block tells where the next block starts,
so the walk over the headers is a chain. A stream may
store some block starts, for example in a skippable frame,
and then several workers can walk at the same time. Stored
starts may be wrong.
[Starts](../RCompress/Formats/Zstd/Parallel/Starts.lean)
treats them as hints and uses the format-independent
[BlockWalk](../RCompress/Algorithms/BlockWalk.lean) of the
DEFLATE study. A worker reads headers from its hint up to
a block boundary that is a hint too. The runs on the chain
from the first block are accepted, and they are the
groups.

**Theorem.** `startGroups_blocks` proves for every set of
hints that these groups contain the blocks of the serial
reader, and that one side fails exactly when the other
does. A wrong hint costs time and changes nothing.
`starts_honest` covers workers that stop at other
boundaries, give up or skip a hint. If the chain of their
runs reaches the last block, it is the serial list.
`hinted_blocks` goes from the bytes of the blocks to the
output.

## Groups and their tables

[Decoder](../RCompress/Formats/Zstd/Parallel/Decoder.lean)
splits the serial decoder of this repository into two
passes. The first pass opens a block. It undoes the
entropy coding and yields literals and sequences. The
second pass executes them. **Theorem.** `blocks_open`
proves that the two passes together are the serial block
decoder, failures included. One worker opens a group of
neighbouring blocks.

A group needs the four tables in front of it: the literal
tree and the tables for literal lengths, offsets and match
lengths.
[Tables](../RCompress/Formats/Zstd/Parallel/Tables.lean)
finds the definitions of a block. It reads table
descriptions and decodes no literal and no sequence.
**Theorem.** `open_sites` proves that the tables behind a
block are its own definitions, and the tables in front of
it where it defines nothing. The last definition wins, for
each table on its own. `ownAll_site` gives the search. Go
back to the last block that defines the table.
`openApart_eq` opens all groups at the same time from
these definitions. The result is that of the serial order,
and it is missing exactly when the serial order fails.

## Repeat offsets behind an unknown start

[RFC 8878](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.5)
keeps three recent offsets. The offset values 1, 2 and 3
name them. Without literals the values shift by one, and
value 3 means the first offset minus one.
[Offsets](../RCompress/Formats/Zstd/Parallel/Offsets.lean)
follows the offsets from an unknown start. Every offset
that a group meets is a constant or one of the three
unknown offsets minus a constant. The effect of a group
consists of three such expressions and one lower bound for
each unknown offset. The group fails when an offset in
front of it is below its bound. A group that fails for all
offsets has no effect at all.

**Theorem.** `single_resolve` proves that one sequence has
the effect that the RFC describes. `compose_apply` proves
that the form is closed under composition, failures
included. `Fate.ext` shows that the form is canonical.
Groups that act alike on all offsets have the same data.
Composition is therefore associative, by `mul_assoc`, and
has a unit. A block without sequences has the unit as its
effect, by `draft_plain`.

`settle_symbolic` is the statement about sequences. A
worker reads its group with unknown offsets and obtains
copies with symbolic distances. The true offsets turn them
into the serial distances and the serial offsets behind
the group. One side fails exactly when the other does.
`draft_small` bounds the data. Behind n sequences no
expression subtracts more than n, and no bound exceeds
n + 1.

## Places

A group gives its effect and its length to a scan.
[Drafts](../RCompress/Formats/Zstd/Parallel/Drafts.lean)
calls the three offsets and the position in front of a
group its place. **Theorem.** `tree_places` proves that a
chain, a balanced tree and any other bracketing give the
serial places. The place behind the last group contains
the length of the output. It is known before any byte is.

`execute_finish` splits the rules of the format into three
parts. The number of literals, the match lengths and the
size of the block need the block alone. The distances need
the three offsets in front of the block. The window and
the start of the frame need its position and nothing else.
`perform_draft` puts the parts together for a group. Its
place decides whether it is accepted. The place and the
output in front of it determine its bytes.

## Copies from one shared output

In the study of DEFLATE a symbol names an index of a
window that is passed on.
[SharedOutput](../RCompress/Algorithms/SharedOutput.lean)
lets a symbol name an absolute position of the output that
all workers share. A worker runs its literals and copies
into private memory. A copy from its own output moves
bytes and references alike. A copy from the output in
front of the group looks at a frontier. Everything below
the frontier is final and may be read at once. Any other
position becomes a reference. When the output in front of
the group is final, the fill replaces every reference by
the byte at its position.

**Theorem.** `fill_serial` proves that this execution and
the fill give the serial bytes. It holds for any frontier,
and every byte of the group may have its own. A worker may
look at the frontier as often as it likes. `draft_early`
shows that the execution depends on no byte at or behind
its frontiers, so it can run while other groups are
written. `fill_front` proves that the fill reads positions
in front of the group only. The symbols do not depend on
each other. By `patch_all` and `fill_pieces` the fill can
be divided among workers in any way and run in any order.
If the frontier has reached the group, `drafted_final`
shows that its symbols are its bytes and nothing is left
to fill. `commit_serial` is the statement for all groups.
Their results in order are the serial output.

The window has no bound in these theorems.
`serial_expands` proves that the execution is the
reference expansion of this repository. `serial_front`
proves that output further back than every distance has no
influence. The common reason is naturality, as in the
study of DEFLATE. A copy moves symbols and never looks at
them, and `solo_map` states what follows from that.

## Numbers and a list

The Rust library names the bytes in a simpler way than
the two planes of the next section. A group writes numbers
with 16 bits. The numbers below 256 are the literals. A
copy from in front of the group takes a new number for
each of its bytes, and a list notes the position that
each number stands for. When the numbers run out, the rest
of the group goes on as a group of its own, which
`serial_append` allows.

**Theorem.** `numbers_serial` proves that the list turns
the numbers into the serial output. It has to give every
literal back, and for each number the byte at its
position. This is naturality again, with numbers for
symbols. Nothing is asked about the order in which the
entries of the list are found, or by whom. The byte at a
position in an earlier group follows from the numbers and
the list of that group. So the lists can be completed
group by group before the output is written, and the
output can then be written in any order.

## A byte and a 16-bit number

[PiecePlanes](../RCompress/Algorithms/PiecePlanes.lean)
stores a symbol as a byte v and a number g with 16 bits.
Byte b is the pair (b,0). Position q is the pair ((q - B)
mod 256, 256 + (q - B) / 256). The base B is a multiple of
65536, and 255 pieces of 65536 bytes can be named from
there. **Theorem.** `pair_injective` proves that different
symbols have different pairs, and `high_zero` that g is
zero for bytes only. `low_plane` and `high_plane` are
instances of naturality. Each plane is an ordinary
execution of the same copies.

The final output is read in the same pieces. The upper
half of g selects a piece, and the lower half with v
selects entry 256 (g mod 256) + v. Piece 0 is a table that
maps every byte to itself, so bytes and references take
the same lookup. `look_value` proves that the lookup
returns the byte of the symbol. `planes_serial` is the
whole result. Two executions and one lookup per byte give
the serial bytes.

By `fits_window` every reference has a pair if the window
and the dictionary have at most 254 pieces together. That
is 16,646,144 bytes. For a larger window `fits_frontier`
asks that no frontier was below the base. A worker then
waits until the output below the base is final.

## The decoder as a function

**Theorem.** `blocks_groups` and `blocks_apart` prove that
the parallel block decoder equals the serial one. They
hold for every division into groups, for every scan that
gives the serial places, for all frontiers, for every
state in front of the blocks and for every limit on the
output. `blocks_planes` is the same statement for planes.
`stream_groups` is an equation between functions. For
every input, policy and output limit the parallel decoder
returns what `RCompress.Zstd.decode` returns, and both
reject the same inputs. By `stream_exact` it accepts
exactly the streams that the format relation admits within
the limits.

`failure_again` is about errors. If the groups in front of
a group are accepted and the group is not, then the serial
decoder fails inside this group when it goes on from the
state that they left. A port can find the error of the
serial decoder in this way. It decodes one group again.

## A worked example

A sequence is a triple of literal length, offset value and
match length. The frame starts with the offsets 1, 4 and
8.

| Group | Block | Symbolic distances | Distances | Bytes |
|---|---|---|---|---|
| 1 | Raw data | none | none | `abcde` |
| 2 | Literal `x`, sequences (0,1,3) and (1,2,3) | second, first | 4, 1 | `bcd`, `x`, `xxx` |
| 3 | No literal, sequences (0,2,4) and (0,3,3) | third, third - 1 | 8, 7 | `ebcd`, `xxx` |

Group 2 starts at position 5. Its first sequence has no
literal, so value 1 names the second offset. Its second
sequence has a literal, so value 2 names the second offset
too. By then that is the old first one. Behind both
sequences the three offsets are back in their old order,
and the effect of the group is the unit. Group 3 starts at
position 12. Its value 3 without a literal is the offset
before it minus one, and the group asks for a third offset
of at least 2. The offsets behind it are 7, 8 and 1.

Suppose that nothing is final when group 3 runs. Its
symbols are references to the positions 4, 5, 6, 7, 9, 10
and 11. With base 0 these numbers are the plane v, and g
is 256 everywhere. If group 1 is final, position 4 is read
at once and its pair is (101,0). Position 13 is the end of
a chain. It refers to position 5, and in group 2 position
5 refers to position 1. The fill of group 3 waits for
group 2, so one lookup is enough. The
[check file](../Checks/ParallelZstandard.lean) proves
these values in the kernel.

## Encoders that start over

[Restarts](../RCompress/Core/Restarts.lean) is independent
of the format. A machine reads bytes and emits symbols.
**Theorem.** `jobs_serial` assumes that at some places its
state is a function of the last L bytes. Jobs that begin
at such places give the serial output for every number of
jobs. `startOver` makes such a machine from any encoder of
one segment. At every multiple of the segment length it
forgets everything but the last L bytes. `startOver_jobs`
is the result for it. A job covers one segment or several.

The decoder does not start over. At the start of a segment
it still holds tables and offsets of the blocks in front.
[Segments](../RCompress/Formats/Zstd/Parallel/Segments.lean)
has the rule for the encoder. Every table and every offset
that a segment uses again was set inside the segment.
**Theorem.** `restarted_blocks` proves that the state of
the decoder has no influence then, and that both sides
fail together. `settled_iff` shows that the rule for
offsets cannot be weakened. The distances of a group are
the same for all offsets in front of it exactly when the
group uses none of them. `alone_retain` treats the
history. A segment that decodes from the last L bytes
decodes to the same bytes behind any longer output.

`jobs_frame` joins the jobs. The header, the blocks of all
jobs in order with the flag on the last one, and the
checksum form a complete frame. It decodes to the segments
in order. No byte is added at a joint. `encoder_jobs`
combines both halves for an encoder whose segments decode
on their own. That condition is called `Sound`, and an
encoder has to establish it.

Blocks are whole bytes, so the place of a job in the frame
is the sum of the sizes in front of it. `jobs_placed`
proves that the jobs may write at these places in any
order. No job looks at the blocks of another one, and only
the last job sets the flag of the last block. **Bound.**
The jobs are independent. By `list_scheduling` of the
DEFLATE study, K jobs of cost at most q take

    p T <= (K + p - 1) q

on p workers. The rate grows with p as long as there are
many more jobs than workers. Every job reads L bytes of
history again, and long segments make this share small.

## Frames that stand alone

A segment needs the last L bytes in front of it, so a
decoder cannot start there. A frame needs nothing. An
encoder can start a new frame after every so many bytes.
It pays with a larger stream, because every frame forgets
the data in front of it.
[Frames](../RCompress/Formats/Zstd/Parallel/Frames.lean)
treats a stream of such frames. The header of a frame may
state the size of its content. The sizes of all frames in
front of a frame give its place in the output before
anything is decoded.

**Theorem.** `frames_apart` is about any list of frames
that state their sizes. Every worker decodes a frame with
its stated size as the limit. If all of them succeed and
the sizes fit into the limit of the call, the serial
decoder returns the outputs in order. It fails in every
other case. `frames_placed` proves that the places are
the prefix sums of the stated sizes, and that the workers
may write in any order. `frames_front` treats a list that
goes on with other frames. The serial decoder goes on
behind the frames that were decoded ahead. That covers a
frame that does not state its size and a frame that
fails. So a port can find the error of the serial decoder
here as well.

`parts_stream` is the statement about the encoder. Parts
of the input that are compressed on their own are one
stream of the whole input. No field of the format tells
how many frames follow. A stream that ends between two
frames is therefore a stream with a part of the data.
**Theorem.** `cut_stream` proves that a stream without
its last byte is never a stream, and the same for up to
seven bytes. An encoder that keeps the last byte of a
frame back until it writes more never leaves an output
that looks complete by mistake.

**Bound.** Frames are independent jobs. Let all frames
together cost at least as much as m of the longest one.
`frames_speedup` proves for every greedy schedule that p
workers are at least

    p m / (m + p - 1)

times as fast as one. `frames_scaling` draws the
conclusion that there is no ceiling. For every p and
every ε a stream with enough frames of a fixed size
reaches the speedup (1 - ε) p. With 4032 frames of the
same cost 64 workers are 63 times as fast as one.
`frames_ceiling` is the other side. As long as one worker
decodes a frame, a stream of m equal frames is never
decoded more than m times as fast. Idle workers can lift
this ceiling with the groups of this note, inside a frame
that is not done. The ends of the frames come from the
walk over the block headers, so `header_ceiling` below
holds here, too.

## Time in a cost model

[SharedFill](../RCompress/Cost/SharedFill.lean) gives
every group the following jobs with integer costs.

| Job of group k | Waits for |
|---|---|
| Walk to the start of the group | walk of k - 1 |
| Decode the entropy coding | walk of k, commit of k - R |
| Place, one scan step with cost a | decode of k, place of k - 1 |
| Copy with references | place of k |
| Fill, divided into shares | copy of k, commit of k - 1 |
| Commit, with cost y | copy and fill of k, commit of k - 1 |
| Checksum | commit of k, checksum of k - 1 |

At most R groups are in flight, because the commit of
group k - R frees the memory for group k. **Bound.**
`shared_time` holds for every greedy schedule on p
workers. Here d, e and r are the costs of decoding,
copying and filling a group, D and E the largest d and e,
and F is the largest share of a fill. W is the whole walk
and X the whole checksum. For K groups

    p T <= sum d + sum e + sum r
           + p (W + X + (1 + (K - 1) / R) (D + E)
                + K (a + F + y)).

**Model.** A serial decoder costs b per byte. Decoding,
copying and filling cost c per byte together. A group has
m p shares of β bytes, m p groups are in flight, and a + y
is at most c β. For N bytes `stream_time` gives

    m p T <= (m + 2) c N + (m p + 2) c (m p β)
             + m p (W + X).

The first term is the ideal time c N / p times 1 + 2 / m.
The second one does not grow with N. **Model.**
`shared_scaling` draws the conclusion. For every ε one β
and one m serve all numbers of workers. On a long stream
with m p W <= c N and no checksum some schedule reaches
the speedup (1 - ε) p b / c, and no schedule exceeds
p b / c. The number of workers has no ceiling. The checks
contain an instance. A serial decoder costs 2 per byte,
the three phases cost 1, 2 and 1, a scan step costs 500
and a commit 1000. On long streams one share size and one
m make 64 workers 31 times and 6400 workers 3100 times as
fast as the serial decoder.

`shared_latency` bounds the merge. After the last group
has been executed with references, the output is complete
within R (y + (m + 1) F) and the time for the checksum.
With R = m p this is a constant per worker. It does not
depend on the length of the stream.

## Ceilings

The following quantities limit the speedup for every
number of workers. In the table d and e are costs per
byte.

| Quantity | Ceiling | Theorem |
|---|---|---|
| A walk with cost h per block header | 131072 / h bytes per unit of time | `header_ceiling` |
| Commits with cost y, groups of at most S bytes | b S / y | `commit_ceiling` |
| R groups in flight | b R / (d + e) | `ring_ceiling` |
| A checksum with cost x per byte | b / x | `checksum_ceiling` |

The first ceiling belongs to the format. A block has at
most 131072 bytes, and only its header tells where the
next one starts. Stored starts lift it. Let every group
begin at a stored start and walk over its own headers. If
a stored start stands for G bytes of output and
m p h <= c G, the walk over the stored starts is as cheap
as `shared_scaling` asks. This is `stored_starts`. The
last ceiling belongs to the checksum. No way to combine
the XXH64 values of two parts is known to this study, so
the model treats it as one chain. The checksum is optional
in a frame.

Memory lifts the other two. **Bound.** `memory_floor`
proves for N bytes in the time T

    y (d + e) N^2 <= R S T^2.

R S is the memory for output in flight. It grows with the
square of the speedup. Large groups pay for the commits,
and many groups keep the workers busy. The schedule of
`shared_scaling` has m p groups of m p β bytes in flight,
so in this plan the square is exact up to a constant
factor.

**Hypothesis.** A scan step and a commit together cost no
more than the work on 16 KiB of output. Then β is 16 KiB.
With m = 4 and 16 workers a group has 1 MiB, and 64 groups
in flight have 64 MiB. With 64 workers it is 1 GiB. The
missing experiment is a measurement of the costs in a
port.

**Hypothesis.** Two levels of groups need less memory. The
parts of a large group resolve their references to each
other first, and only the large group is filled and
committed in order. The memory should then grow with the
power 3/2 of the speedup, for one more lookup per byte.
The missing proof is a plan with parts inside groups and a
scan with two levels.

## Work on hostile input

Accepted groups are real blocks, so each block is opened
by one worker.
[Work](../RCompress/Formats/Zstd/Parallel/Work.lean)
counts what the scheme does beyond that. **Theorem.**
`headers_total` treats hints. Each worker gives up when it
passes the next hint. All workers together read at most
one header for every three bytes and one more per worker,
whatever the hints and the bytes are. `planes_work` counts
three symbols per byte, two in the planes and one in the
fill. `draft_span` bounds what a group can claim before
its place is known. That is the block limit, at most
131072 bytes, for each of its blocks.

**Model.** A serial decoder pays u per block, v per symbol
and w per byte, with u at least 1. A group costs σ more
for its scan step and its commit. A group that fails is
decoded again at most once. For an accepted input
`accepted_work` bounds the work by 4 + σ times the serial
work. For any input `hostile_work` adds the work of the R
groups in flight, which may lie behind a failure and are
lost then.

## Statements that had to change

1. A group cannot copy before its place is known, because
   its references are absolute positions. The order is
   decode, place, copy. Only the entropy decoding runs
   earlier, and it needs nothing but the tables in front
   of the group.
2. The frontier needs no condition. The plan was to sample
   it at or below the start of the group. Copies ask for
   positions in front of the group only, so a larger value
   changes nothing.
3. A window of 255 pieces does not fit, although 255
   pieces can be named. Rounding the base down costs one
   piece. The bound is 254 pieces for the window and the
   dictionary together.
4. The work on a rejected input is not a multiple of the
   serial work. A serial decoder stops at the first
   failure, when up to R groups behind it may be in
   flight. The bound has a term for them.
5. A restarted encoder must not rely on the offsets 1, 4
   and 8 of a new frame. The decoder holds others at that
   place. The rule names the offsets that the segment has
   set, and `settled_iff` excludes all others.
6. The theorems about segments assume that the frame has
   no dictionary. A distance that reaches into a
   dictionary depends on the length of all output in front
   of it. The last L bytes do not determine it.

## Evidence and reproduction

**Experiment.** `lake test` runs
[the checks](../Checks/ParallelZstandard.lean). All 1885
lists of up to three sequences over two literal lengths
and six offset values are cut at every place. 818 of them
fail for all offsets in front of them, and 205 others for
some of seven triples.

288 lists of random blocks are divided at every subset of
their boundaries. These are 3840 divisions in four
contexts, two of them with a dictionary. The serial
decoder rejects 52 lists, 39 of them although every block
passes the checks on its own. A chain of places agrees
with it on symbols and on planes, with frontiers that show
nothing, everything or a random part. A balanced tree and
trees that hang to either side agree too. If no block is
final, 3128 symbols are references, and 615 of these refer
to other references. A program on byte arrays, written
without the proved definitions, agrees on the 1920
divisions without a dictionary. It executes the groups
from the last to the first and fills each one backwards.

A frame of 1302 bytes holds 4500 bytes of text in five
blocks. The command line tool of the reference
implementation wrote it, version 1.5.5, with
`-19 --zstd=wlog=10,hlog=8,clog=8,slog=4,mml=3,strat=5`.
Nine of its tables come from earlier blocks. All 16
divisions find the same tables as the serial order. The
output is the same on symbols and on planes. 90 versions
of the first two blocks have one inverted bit. The
parallel decoder agrees with the serial one on all of
them, and 47 are rejected. In 44 of these a block is at
fault, and the serial decoder finds the failure again
behind the accepted groups. 60 frames of random blocks,
ten of them invalid, agree in 840 comparisons. 160 sets of
right and wrong hints give the serial list of blocks. One
input has two complete blocks inside a raw block. Workers
read them to the end in 32 runs, and none of these enters
the result. 121 damaged lists agree with a hint at every
position.

An encoder of segments with two blocks uses 41 repeat
offsets. Every segment decodes from its last L bytes,
behind other histories and from four states of the
decoder. 128 divisions into jobs write the serial blocks,
and the joined frames decode. The frame is the same when
the last job writes first. A run-length encoder that
starts over every four bytes agrees on 48 more divisions.
A block that repeats an offset from in front of its
segment decodes to different bytes from different states.
320 random loads satisfy the bound on the work. All 300
simulated schedules are valid and greedy and satisfy the
bounds that apply to them.

```bash
set -eo pipefail
lake build RCompress Audit
lake test > .lake/zstandard.txt
grep -F 'checked 1885 offset lists (818 always fail' .lake/zstandard.txt
grep -F '3840 block divisions (236 streams, 52 rejected' .lake/zstandard.txt
grep -F '938 Zstandard inputs in groups (57 rejected' .lake/zstandard.txt
```

The text comes from the function `text 4500 7` of the
check file, which also contains the frame. The SHA-256
digests are

    b1e91d8f7698a17b343ca8456ed38404
    af4419a7a2d764f81af1734c01f1b9ec  text
    399a34985816acbded21ef2277d32c0e
    ab8557ce8a690c144c7f808678ffd609  frame

The audit covers the eleven new modules. Their theorems
depend on `propext`, `Classical.choice` and `Quot.sound`
only.

## Handoff

A port has to establish the following facts. Everything
else is covered by the theorems.

1. Stored starts are hints. A run counts only if the
   accepted run in front of it stops exactly at its start.
   If the chain breaks, the serial walk goes on from
   there.
2. The four tables have their last definitions
   independently of each other. A predefined table and a
   table with one symbol are definitions. Raw and RLE
   literals define no tree. A block without sequences
   defines no sequence table, and raw and RLE blocks
   define nothing.
3. The three offsets in front of a group are unknown at
   first. Subtracting one from a constant asks that it is
   at least 2, and otherwise the group fails. Subtracting
   one from an unknown offset minus m raises the bound of
   that offset to at least m + 2.
4. A group passes three expressions, three bounds and its
   length to the scan. The three bounds are tested with
   the true offsets in front of the group.
5. The window and the start of the frame are tested as in
   the serial decoder, with the position of the copy in
   the frame. No test reads a byte of the output.
6. Every byte below the frontier was written before the
   worker read the frontier. For each copied byte both
   planes use the same sample of the frontier.
7. Both planes execute the same copies, overlap included.
   Literals and bytes that were read early are zero in the
   plane of numbers.
8. The base is the start of the group minus the window and
   the dictionary, rounded down to a multiple of 65536, or
   zero. Beyond 254 pieces the worker waits until the
   output below the base is final.
9. A fill starts when all output in front of its group is
   final. The frontier moves behind the group when all
   shares of the fill have ended.
10. Failures are taken in the order of the groups. The
    first group that fails means that the serial decoder
    rejects the input. The theorems do not name the error.
    By `failure_again` the ordinary decoder finds it when
    it decodes this group again from the tables, the
    offsets and the output in front of it.
11. An encoder that starts over uses no repeat offset
    before the segment has set it. A new offset sets the
    first one only. The other two are set when it moves
    on. Every table of a segment is defined in the segment
    before it is repeated, and copies stay within the last
    L bytes in front of the segment.
12. The number of groups in flight bounds the memory, the
    latency of the merge and the work that a failure
    wastes. A group starts to decode only when the group R
    places in front of it is final.

Choose the group size in proportion to the number of
workers. In the model a group needs one share for every
worker that fills it, and each share has to be worth a
scan step and a commit. The entropy decoding of a group is
the work of one worker. Several groups per worker
therefore have to be in flight.

## Limits and negative results

Two planes and a fill are more work than a serial copy. If
c is twice the serial cost, two workers gain nothing,
because no schedule exceeds p b / c. Final output helps. A
group that starts to copy when everything in front of it
is final needs one plane and no fill.

The rate has a ceiling for every number of workers if a
frame does not store its segment starts, if it is checked
with a serial checksum or if the memory in flight is
fixed. The fills run in order, one group after another.
This is what makes long chains of references harmless, and
it is also the reason for the commit ceiling.

The model has equal workers, integer costs and free
dispatch. Memory bandwidth and cache misses have no cost
in it. The planes take three bytes per byte of output in
flight. The constants are parameters. A statement about
real speed needs a measurement of them.

Nothing is said about the compression ratio. An encoder
that starts over writes its tables again, loses its repeat
offsets and loses matches that are older than L bytes.
This loss was neither bounded nor measured. `Sound` is a
hypothesis about an encoder, and no particular match
finder was shown to satisfy it.

Groups end at block boundaries. A frame with one block has
one group, and the entropy coding of a group is decoded by
one worker. No theorem joins the two ways to use workers,
frames apart and groups inside a frame, in one schedule.
The input is one complete list of bytes. A reader that
receives it in pieces was not modeled.
