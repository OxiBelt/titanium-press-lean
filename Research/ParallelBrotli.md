# One Brotli stream written and read by several workers

A Brotli stream is a chain of
[meta-blocks](https://www.rfc-editor.org/rfc/rfc7932.html#section-9.2).
An encoder can cut its input into segments and write each
one as a meta-block of its own. Then several workers can
encode segments at the same time, and several workers can
decode them at the same time. Does the number of workers
leave a trace in the stream? What may a segment contain if
a worker has to read it before the output in front of it
exists? What is left to do when that output arrives, and
does this part limit the speedup?

The number of workers leaves no trace if the match finder
keeps the newest positions of every hash and enters all
positions. A segment then depends on the last window of
the input and on nothing else. A worker can read a segment
early under two conditions. The segment has no literal
contexts, and its distance codes do not refer to distances
of another segment. The formal reader then finds the same
tokens behind every earlier output. A segment that breaks
only the second condition has to wait for four distances,
but not for the output.

An encoder that wants to keep literal contexts can use
[stripes](#stripes). No copy reaches out of its stripe,
and a marker claims the position of the stripe and the
last two bytes in front of it. A worker reads the stripe
with this claim. If all claims turn out to be true, the
joined outputs of the workers are the output of the serial
decoder. If not, the serial decoder does the work.

Some copies wait for the output. One serial pass over them
has a ceiling, for every number of workers. The ceiling is
gone if only the last window of each segment passes from
one segment to the next.

Nothing here is a measurement, apart from the sizes in the
[handoff](#handoff), which come from the Rust library
titanium-press. Nothing else describes a particular
implementation.

| Step | Object | Main theorems |
|---|---|---|
| Find matches | K newest positions per hash | `offers_retain`, `parse_window` |
| Join segments | Pieces of bits | `jobs_serial`, `jobs_pack` |
| Read distance codes | Four entries, some unknown | `run_agrees`, `run_over` |
| Read a meta-block | Tokens without output | `scan_run`, `run_exact` |
| Read a stream | One worker per segment | `parts_stream`, `decode_parts` |
| Write a stream | Codes for every ring | `segment_ahead`, `stream_decode` |
| Literal contexts | Two texts for the same bits | `two_texts`, `no_reader` |
| Read a stripe | Contexts from a claim | `guarded_sound`, `guarded_iff` |
| Decode stripes | All workers, or the serial decoder | `stripes_sound`, `parallel_eq_serial` |
| Write stripes | One encoder for each stripe | `stripes_parallel` |
| Waiting copies | Known cells and a list | `settle_draft`, `settle_segments` |
| Finish in parallel | Windows first | `finish_tree`, `finish_fronts` |
| Schedule | One pass or windows | `replay_ceiling`, `late_no_ceiling` |

This note continues the studies of [jobs](ParallelJobs.md)
and of [parallel decoding](ParallelDecoding.md) for
DEFLATE. The codes of a DEFLATE block are read without any
earlier output. A Brotli meta-block has three ties to it:
the literal contexts, the last four distances and the
static dictionary.

## A finder with the newest positions

[NewestIndex](../RCompress/Algorithms/NewestIndex.lean)
models a table with one list of positions for each hash
bucket. A new position goes to the front of its list, and
the list is cut to K entries. Every position in front of
the current one is entered in order. The hash is any
function of the bytes from a position on.

**Theorem.** `offers_retain` compares the table after the
whole history with the table after its last R bytes. If R
is at least the window W, every bucket offers the same
candidates within the window, in the same order, at every
byte of the next segment. Candidates are distances here.
`parse_window` draws the conclusion. Take any parse that
sees the last W bytes, the rest of the segment and the
candidates. It depends on the last W bytes of the history
and on the segment. The parse can be greedy, lazy or
optimal, and `parses_window` allows several tables.

`table_kept` treats an encoder that keeps its table from
segment to segment. A hash of m bytes at one of the last
m - 1 positions of a segment reads into the next segment.
These positions have to wait for the next segment. Then
the kept table is the table that a new worker builds.

**Theorem.** `offers_grid` allows a finder that enters
every g-th position only. The buffer of a worker has to
start at a multiple of g. `skim_differs` is a negative
result about a table that enters the first position of
every token and skips the others. Two histories end with
the same three bytes, and their tables offer different
candidates within these three bytes. No worker with the
last three bytes can find what the serial encoder finds.

## Segments joined

[SegmentJobs](../RCompress/Algorithms/SegmentJobs.lean)
calls an encoder local when the last W bytes in front of a
segment decide its piece of the output. A job gets some
consecutive segments and the last W bytes in front of
them. **Theorem.** For every division of the segments into
jobs, `jobs_serial` proves that the joined pieces are the
output of the serial encoder. `jobs_pack` writes pieces of
bits at their offsets, in any order, and combines them by
OR. `finder_jobs` applies this to the finder above, with
any parse and any writer.

Raw bytes of a meta-block start at a byte boundary, so
such a piece depends on its position in the stream.
`jobsAt_serial` proves the same join for pieces that are
functions of their bit position.

## Distance codes behind an unknown ring

Short codes refer to the
[last four distances](https://www.rfc-editor.org/rfc/rfc7932.html#section-4).
[UnknownRing](../RCompress/Formats/Brotli/UnknownRing.lean)
runs a list of codes over a ring whose entries may be
unknown.

**Theorem.** If no code refers to an unknown entry, then
`run_agrees` gives the distances of the serial reader for
every ring in front that agrees with the known entries.
`run_over` states the exact ring behind the list. It has
the distances that the list has recorded, and then the
newest ones of the ring in front. One short step for each
segment therefore finds all rings. `run_known` is the case
of a known ring, where both sides also fail together.

The condition cannot be weakened. Let a code refer to an
unknown entry. `run_open` then names two rings that agree
with everything known. They lead to the same distances in
front of this code and to different ones for it.

## A meta-block without the output in front of it

[BlindInstruction](../RCompress/Formats/Brotli/BlindInstruction.lean)
treats one command of the formal reader of this library,
and [ReadAhead](../RCompress/Formats/Brotli/ReadAhead.lean)
the body of a meta-block. The function `scan` gets the
codes, what is known of the ring, the number of output
bytes in front, and the bits. It does not get the output.
It returns literals and copies, and it turns the word of a
dictionary reference into literals. Otherwise it reports
that the bits are invalid, or that it is blocked.

**Theorem.** Let the literal contexts be flat: within each
block type the context does not change the tree. Take any
history that agrees with the known entries of the ring and
has the stated length. `scan_run` compares `scan` with the
formal reader behind this history.

1. If `scan` returns tokens, the formal reader leaves the
   same bits, and its output is the expansion of the
   tokens.
2. If `scan` finds the bits invalid, the formal reader
   fails.
3. If `scan` is blocked, a code refers to an unknown entry
   of the ring. With a known ring this does not happen
   (`scan_known`).

So with flat contexts `run_exact` splits the formal reader
into the scan and the expansion of the tokens. Only the
second step needs the output in front. `run_independent`
says the same about two histories with the same ring and
the same reach. The reader fails behind both, or it takes
the same bits and executes the same tokens. By
`scan_extent` the tokens stand for exactly the number of
bytes in the header. All places in the output are known at
once.

`scan_over` finds the exact ring behind a body that was
read from an unknown ring. It has the distances that the
body has recorded, and then the newest ones of the ring in
front. `run_ring` states it for the formal reader.

The reach of a copy is the smaller one of the window and
the number of bytes in front. A longer distance names a
[dictionary word](https://www.rfc-editor.org/rfc/rfc7932.html#section-8),
and the length of the word depends on the word.
`effect_reach` shows that the reach cannot be left out. A
worker therefore needs the number of output bytes in front
of its segment. `scan_deep` is the exception. Behind at
least one window of output, a worker needs neither the
position nor the ring.

## A whole stream

[ParallelRead](../RCompress/Formats/Brotli/ParallelRead.lean)
puts the meta-blocks together. One worker reads the lead.
These are meta-blocks at the start of the stream, and they
may use contexts and any distance code. The other workers
start with an unknown ring. A worker that goes on to the
next meta-block of its segment keeps the ring that it has
recorded, and a worker that is blocked may wait for the
whole ring. `Parts` says that everything fits. A meta-block
starts at the bit and at the output position where the one
in front of it ends, and what a worker knows of the ring is
right there.

**Theorem.** `parts_stream` proves that the formal decoder
accepts such a stream. Its output is that of the lead and
then the expansion of all tokens. `segments_decode` is the
side of an encoder. Let the tokens of every meta-block
stand for a piece of the input behind the input in front
of it, which each worker can check on its own. Then the
decoder returns the input. `parts_settle`, `parts_fronts`
and `parts_tree` are the side of a decoder. They connect
the stream with three ways to finish the
[waiting copies](#copies-that-wait).

`decode_parts` is the other direction. Take any stream of
the ordinary format that the formal decoder accepts.
Workers with the ring in front of them read all of its
meta-blocks, or one of these has literal contexts that are
not flat. Nothing else blocks such a worker, by
`block_blocked`. The ring behind a meta-block follows from
the ring in front of it in one short step (`block_over`).
This step needs no output bytes.

The format has no list of its meta-blocks. Where a worker
starts is an input of these theorems. It can come from an
index beside the stream or from an earlier pass. A wrong
start is harmless as long as the parts are compared, for
then they do not fit.

## An encoder for such segments

[SegmentWriter](../RCompress/Formats/Brotli/SegmentWriter.lean)
builds an encoder from parts of this library. A segment
becomes one compressed meta-block with one literal tree
and with codes that are trained for it alone. Its parse is
any valid function of the last window and the segment. The
greedy hash-chain parse of this library is an instance
(`reference`), and so is every valid parse on the finder
above (`onFinder`).

The distance codes have to meet one condition. The packets
of a segment are right behind every ring in front of it.
`explicit` names every distance by its number. `own` takes
a short code where the segment has recorded the distance
itself.

The segments may follow a lead. This is any chain of
meta-blocks of the format, for example a first segment
with literal contexts and with the four distances that
every stream starts with.

**Theorem.** `segment_ahead` proves that a worker reads
such a meta-block from an unknown ring, at any bit
position, and finds the tokens of the parse. By
`stream_jobs` the stream does not depend on the number of
jobs. In `stream_ahead` all meta-blocks behind the lead are
read this way and fit together. By `stream_decode` the
formal decoder returns the text of the lead and the input
of the segments.

## Why literal contexts stop a worker

[ContextWitness](../RCompress/Formats/Brotli/ContextWitness.lean)
has two literal trees. The last byte selects the tree. The
first tree has one symbol and takes no bits, the second
one has two symbols. **Theorem.** By `two_texts` the bits
1 0 are the text 97 99 behind the byte 0, and one bit is
left. Behind the byte 1 they are the text 99 98, and none
is left. The next code starts at another place. By
`no_reader` no function of the ring, the position, the
length and the bits agrees with the formal reader.
`stream` puts both cases into complete streams that differ
in one raw byte.

One literal tree is enough for flat contexts, by
`coding_flat`. Block types with a tree for each of them
are flat as well.

## Stripes

Literal contexts make a stream shorter. An encoder can
keep them if the stream says where a worker may start and
which two bytes are in front of that place. The encoder
divides its input into stripes and keeps two rules.

1. No copy in a stripe reaches in front of its start.
2. No distance code in a stripe refers to a distance from
   before its start.

A meta-block of metadata stands between two stripes. This
marker claims the number of output bytes in front of the
next stripe, the last two of them and the length of a
stripe in the stream. Every decoder can read such a
stream, because a decoder skips metadata.

[StripeRead](../RCompress/Formats/Brotli/StripeRead.lean)
has the guarded reader, which is the program of a worker.
It starts with the claim and an unknown ring. The contexts
of the first two literals use the claimed bytes, and all
others use the bytes of the stripe. The claimed position
decides whether a distance is a copy or names a dictionary
word. A copy reads the bytes of the stripe and no others.
It fails if it reaches in front of them (`fetch_front`). A
code that refers to an unknown entry of the ring fails as
well.

**Theorem.** Let the guarded reader read some bits and
return its bytes and its ring. Take any output that has
the claimed length and ends with the claimed bytes, and
any ring. By `guarded_sound` the serial reader behind them
reads the same meta-blocks and ends at the same bit. It
appends the bytes of the worker, and its ring has all
entries that the worker knows. Every context map is
allowed.

`guarded_complete` is the other direction. The relation
`Kept` is the serial reader with both rules at every
command. If the claim is true, the guarded reader succeeds
on every stripe that the serial reader accepts under these
rules, with the same result. By `guarded_iff` it accepts
no other stripe.

[StripeStream](../RCompress/Formats/Brotli/StripeStream.lean)
gives each stripe to a worker. A worker gets its bits, the
position of the first one and the claim. Only the worker
of the first stripe knows the ring. One pass over the
results then makes the decision. It accepts if no worker
has failed, if each one has used exactly the bits of its
stripe, and if every claim is true for the joined outputs
in front of the stripe. The last stripe has to end the
stream. In every other case the serial decoder reads the
whole stream.

**Theorem.** If all workers are accepted, the joined
outputs are the output of the serial reader
(`stripes_sound`). By `parallel_eq_serial` the decoder with
workers is the serial decoder for every input, also where
that finds an error, and for every list of claims. So the
markers decide how long it takes, but not what the result
is. The workers of a stream are accepted if its stripes
keep both rules and its claims are true (`fast_complete`).

The two bytes have to be compared.
[StripeWitness](../RCompress/Formats/Brotli/StripeWitness.lean)
uses the stream with two literal trees from the last
section and a marker that claims the wrong last byte. The
position is right, and no worker fails. The joined output
is 0 99 98, but the serial decoder returns 0 97 99
(`loose_wrong`). With the true claim the same two workers
return the right text, although the contexts of the second
stripe are not flat (`contexts_accepted`).

[StripeWriter](../RCompress/Formats/Brotli/StripeWriter.lean)
connects stripes with the encoder above. What a worker
reads ahead without any output, the guarded reader reads
too if the copies stay in the stripe (`block_ahead`). So
this encoder can write every stripe as if the input
started there. By `stripes_parallel` all workers are
accepted for its streams, and their joined output is the
input. This encoder has one literal tree, so it does not
use what stripes are made for. For an encoder with
contexts `fast_complete` is the general statement, and the
two rules remain to be shown for it.

The model leaves out the following.

- How a decoder finds the markers. The claims are an
  argument, and the theorem holds for all of them. A
  search that finds nonsense costs time only.
- Input in pieces. The whole stream is there at the start.
- Memory. The output limit is tested, but there is no
  statement about the room that the workers need or about
  an allocation that fails. A decoder that gives up for
  such a reason takes the serial way, as with no claims.
- Threads. The workers are functions. There is no shared
  buffer, no order in which they finish, and no early stop
  when one of them has failed.
- The kind of an error. A failed decoder returns nothing.
- Time and size.

## Copies that wait

[DeferredCopies](../RCompress/Algorithms/DeferredCopies.lean)
gives a segment one cell for each byte. A worker writes
all literals and all copies of known cells. A copy waits
if it reaches in front of the segment or reads a cell that
is unknown. Its bytes are unknown then, and the copy goes
to a list.

**Theorem.** Put the output in front of the segment and
all known cells into one buffer. The other places may hold
anything. `settle_draft` proves that running the list in
order completes the serial output, copies that overlap
themselves included. A worker may let more copies wait
than it has to. `settle_right` allows every order in which
each source byte is right before it is read. The last
window in front of the segment is enough
(`finish_retain`). `settle_segments` is one pass over the
lists of all segments. `waits_total` counts its work: the
waiting copies write the unknown bytes, each of them once.

[DeferredWindows](../RCompress/Algorithms/DeferredWindows.lean)
avoids this pass. A segment can finish as soon as the
window in front of it exists, without any other segment.
`finish_tree` takes the windows from the
[maps](ParallelDecoding.md#windows-as-maps) of the
segments and a tree. `finish_fronts` uses the lists. It
goes from the last copy to the first and collects those
that the last window of the segment depends on. Only these
run in order. The others run behind them, and by
`settle_split` every copy runs once.

A map has a fixed size. The list of needed copies has no
such bound. In `need_everything` a segment repeats itself
to its end, and all of its copies are needed.

## Time in a cost model

[DeferredReplay](../RCompress/Cost/DeferredReplay.lean)
uses the jobs of the
[earlier model](ParallelDecoding.md#time-in-a-cost-model).
The serial decoder costs a per byte. Reading ahead costs
dc per byte, and running a waiting copy costs rc per byte.

**Bound.** Let one pass run the waiting copies of all
segments in order, and let them have at least the share f
of all bytes. `replay_ceiling` proves

    speedup <= a / (f rc)

for every number of workers and every valid schedule. In
units of the serial decoder, with a = 1 and rc = r, this
is 1 / (f r).

**Model.** Let only one window for each segment pass
through the chain, at the constant cost tau. Let the
waiting bytes have at most the share f. For every number p
of workers and every ε, `late_no_ceiling` finds a number
of segments and a stream length from which every greedy
schedule reaches the speedup

    (1 - ε) p a / (dc + f rc).

By `late_unbounded` enough workers reach any speedup. The
segments grow with p there. `late_tree_scales` keeps S
bytes for each segment and takes the windows from a tree.
The rate is p a / (dc + f rc + 4 tau / S).

The chain of `finish_fronts` runs the needed copies
instead of a step of constant cost. `replay_ceiling`
covers it with the share of the needed copies in place of
f.

**Hypothesis.** This share is small in ordinary data when
the segments are much longer than the window. The missing
experiment is a count on a corpus.

## Statements that had to change

1. A finder that enters every g-th position is not local
   by itself. The buffer of the worker has to start on the
   grid, or the grid has to use absolute positions.
2. A table that is kept from segment to segment equals a
   new table only if the last m - 1 positions of a segment
   wait for the next one.
3. A piece of bits is not a function of the window and the
   segment if it contains raw bytes. Their fill bits
   depend on the position.
4. Reading ahead has three results. The formal reader
   checks the ring, the reach and the dictionary while it
   reads, so a worker has to say whether an error holds
   behind every history or only for what it knows.
5. The number of the literal context may be passed to a
   dictionary reference. It has no effect without a shared
   dictionary, so the theorems exclude one.
6. A distance enters the ring only if its code is not 0
   and it is a copy. Whether it is a copy depends on the
   reach, so the statements about codes alone carry the
   reach of each use.
7. The absence of a ceiling needs a window step of
   constant cost. This holds for maps. It does not hold
   for the list of needed copies.

## Evidence and reproduction

**Experiment.** `lake test` runs
[the parallel Brotli checks](../Checks/ParallelBrotli.lean).
It compares the finder with a program that has a ring of K
slots for each bucket. Both agree in 2592 rows, for the
whole history and for its last window. A grid that does
not start at a multiple of its period gave other
candidates in 159 cases. The table that skips positions
was not local in 342 of 504 short histories.

A small encoder in the check parses segments with this
finder and writes each one as a meta-block with codes of
its own. The encoder of `stream` writes larger segments
with a window of 1008 bytes, with and without short codes.
In 50 divisions among jobs the joined pieces are the
serial stream, also when the last job writes first. The
formal decoder returns the inputs. One worker for each
meta-block starts with an unknown ring and finds the
tokens of the parse. One pass over the waiting copies
completes the bytes, and so do windows that go first.

Two more streams use distances of the segments in front.
Four of their meta-blocks blocked a worker, and all four
could be read again with the ring. In one stream the first
segment has literal contexts. It blocks a worker that
starts there, and the segments behind it are read ahead.
Raw segments agree as well.

Whole, shortened and damaged meta-blocks were read ahead
3733 times, with an unknown or a known ring. The worker
reported 2664 of them as invalid, and the formal reader
failed on each of these. In 118 cases the worker was
blocked. In all others the formal reader had the same
rest, the expansion of the tokens as its output, and the
ring that `scan_over` states. Four references to the
dictionary gave other tokens when the position changed.
Both witness streams are valid and block a worker at their
second meta-block.

Thirteen streams have 38 stripes with contexts, dictionary
words, copies and raw bytes. Two of these streams break a
rule, and their workers are refused. For all others the
joined outputs are what the formal decoder returns. All
152 wrong claims about positions, bytes and lengths were
refused. Without the comparison of the two bytes 7 of them
gave a wrong text. The decoder with workers agreed with
the formal decoder on 400 damaged streams. Its workers
were accepted on 115 of them, and 246 had an error.

Of 1500 random lists of distance codes 1070 could be read
behind an unknown ring. Their distances and the ring
behind them were those of the serial reader for four rings
in front. Among the other lists 364 had different
distances for these rings.

The 1440 drafts of segments held a wrong value in every
place that waits. A separate program on arrays, one pass,
windows in order, windows from a tree and the split into
needed and other copies all gave the serial output. All
120 simulated schedules satisfied the definition of a
valid greedy schedule and the bounds.

```bash
set -eo pipefail
lake build RCompress Audit
lake test > .lake/brotli.txt
grep -F '3733 meta-blocks ahead (118 blocked' .lake/brotli.txt
grep -F '38 stripes of 13 streams (154 refused' .lake/brotli.txt
grep -F '1070 code lists behind unknown rings' .lake/brotli.txt
grep -F '1440 drafts (8085 waiting copies' .lake/brotli.txt
```

The audit covers the fifteen new modules. Their theorems
depend on `propext`, `Classical.choice` and `Quot.sound`
only.

## Handoff

The Rust library titanium-press uses [stripes](#stripes),
because its encoder gains from literal contexts. Segments
that a worker reads without the output in front have to do
without them. For the joined Silesia corpus this made the
output 2.4 % larger. Stripes keep the contexts, and there
the output was 0.04 to 0.15 % larger. These sizes were
measured with that library, and no check here repeats
them. Stripes also have no waiting copies.

An encoder with stripes has to establish these facts.

1. No candidate of the match finder lies in front of the
   stripe. An empty table at its start is enough.
2. A short distance code refers to a distance that the
   stripe has recorded. The code 0 records nothing, and a
   dictionary word records nothing. The first stripe may
   use the four distances that every stream starts with.
3. The distance of a dictionary word depends on the
   position in the whole output, and the contexts of the
   first two literals depend on the bytes in front of the
   stripe.
4. The markers are true. A false one changes no result,
   but then the serial decoder does the work.

A decoder with stripes has to establish these facts.

1. The guarded reader differs from the serial one in the
   position, the two bytes, the unknown ring and the bound
   of a copy, and in nothing else. It tests the bound
   before it reads a byte.
2. A worker gets exactly the bits of its stripe. It ends
   between two meta-blocks and has used all of them. Only
   the last one reads the last meta-block of the stream.
3. Every worker has written as many bytes as there are
   between two claimed positions. Both claimed bytes are
   compared with the output when all workers are done.
4. In every other case the serial decoder reads the whole
   stream, and its result or its error is the answer.

The other design needs no markers. Its segments have no
contexts, and copies between them are allowed. A port has
to establish the following facts. Everything else is
covered by the theorems.

1. The finder enters every position, or every position of
   a fixed grid, and nothing that the parse does changes
   that. The hash reads the next m bytes. The last m - 1
   positions of a segment are entered with the next one,
   or no segment enters them.
2. No state of the parse passes from one segment to the
   next. This includes counters that skip ahead in data
   without matches, the last distances and statistics of
   symbols.
3. A job fills its table with the last W input bytes, or
   more. Candidates beyond the window are dropped before
   or behind the cut to K entries. Both orders agree,
   because a list is sorted by age (`take_live`).
4. Behind the first segment every block type has one
   literal tree. A short distance code refers to a
   distance that the segment has recorded. The code 0
   records nothing, and a dictionary word records nothing.
5. A worker of the decoder knows its first bit and the
   number of output bytes in front of it, or it knows that
   this number is at least the window.
6. An error that a worker finds is an error of the stream
   if the meta-blocks in front of it fit. A blocked worker
   has no result. If a distance code blocked it, its
   segment is read again when the ring in front is known.
   If literal contexts blocked it, the output in front has
   to exist as well.
7. A copy waits if it reaches in front of the segment or
   if one of its source bytes waits. The second test is
   easy to forget.
8. The list of a segment runs in its order. Overlapping
   copies run byte by byte or with the same effect.
9. If the last windows go first, the next segment starts
   when the last n bytes in front of it are complete. The
   other copies of the segment run behind the needed ones.

One serial pass is simple, and `replay_ceiling` says when
it is enough: the share of the waiting bytes times their
cost has to stay well below the serial cost divided by the
number of workers.

## Limits and negative results

The theorems cover the ordinary format without a shared
dictionary. They say nothing about the size of a stream. A
segment that avoids contexts and the distances of other
segments can lose bytes, and no theorem bounds this loss.
The same is true for a stripe, whose copies and distances
start anew.
Short codes inside of a segment are no sure gain. In the
check they made the stream of similar records shorter and
that of random distances longer.

The reader theorems take the start positions as given.
Without an index beside the stream, one worker can find
them. It reads all meta-blocks in order and needs no
output for this, as long as the contexts are flat
(`decode_parts`). The reading is then serial, and only the
copies are left for the other workers. The markers of
stripes are an index inside of the stream. For streams
without markers this note has no way to divide the reading
as well.

The model has equal workers, integer costs and free
dispatch. Memory bandwidth and cache misses have no cost
in it. The constants a, dc, rc and tau are parameters. A
statement about real speed needs a measurement of them.
