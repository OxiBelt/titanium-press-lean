# One compression run divided among jobs

A single input can be compressed by several jobs whose
results form one ordinary DEFLATE stream. The usual design
cuts the input into chunks, gives each job the preceding
32 KiB as a preset dictionary, ends every chunk with an
empty stored block and concatenates the bytes. See the
comments in [pigz](https://github.com/madler/pigz/blob/master/pigz.c).
Which other divisions are sound, and what must each one
check? This note separates four of them by the object the
jobs exchange. It proves the join for each and states what
remains a hypothesis. The model has no clock. Nothing here
predicts a speedup.

| Jobs exchange | Join | Output |
|---|---|---|
| Independent payloads | [Bit-level join](Splice.md) | Loses matches across cuts |
| Payloads that copy from earlier jobs | `chain`, `chainAll` | No filler block, cut-dependent |
| Token lists | `Tokens.stream` | Blocks may straddle cuts |
| Speculative token lists | `stitched`, `owned_serial` | Identical to the serial parse |

Each row asks more of the encoder than the one above. The
byte level is common to all of them and is treated last.

## Payloads that copy from earlier jobs

The existing [join](../RCompress/Formats/Deflate/SpliceJoin.lean)
requires the right payload to expand from an empty history.
A job that was primed with the preceding window violates
that condition by design. [SpliceChain](../RCompress/Formats/Deflate/SpliceChain.lean)
removes it. **Theorem.** `Emits.chain` appends piece lists
when the right one expands against the history followed by
the left output. `chain` reads the left payload, then reads
the right payload with the left output length added to its
history credit, and repacks both piece lists once.
`chain_sound`, `chain_complete` and `chain_possible`
characterize acceptance exactly. The joint saves one byte
or none against the two byte-padded payloads, by the same
[phase law](../RCompress/Cost/SpliceBytes.lean) as before.
`join_chain` shows that every independent join is a chained
join with the same bytes.

`stream_trim` and `chain_window` give the dictionary form.
A payload is a stream against a history exactly when it is
one against the last window of that history. A job needs
the previous 32 KiB and nothing older.

`chainAll` folds any number of payloads. **Bound.** For n
payloads `chainAll_complete` gives a stream for the whole
input whose length is at most the sum of the payload
lengths and more than that sum minus n. `chainAll_sound`
is the converse.

The reader checks distances against the amount of history
and never against its contents. A payload produced against
other bytes of the same length is accepted and expands to
different data. The completeness theorems therefore assume
the true preceding bytes, and a port must take them from
the input. Every payload is a complete stream with its own
final block. The join regenerates the final flags. A job
that emits open blocks and reports its bit length avoids
that scan, and `Emits.chain` with `Emits.stream` already
covers its output.

## Token lists

Jobs can stop before entropy coding. In
[TokenJobs](../RCompress/Formats/Deflate/TokenJobs.lean)
every job supplies a token list that expands against the
last window of the bytes before it. **Theorem.**
`Tokens.flatten` proves that the concatenated list expands
to the whole input against the full history.
`Tokens.stream` proves that any block partition of the
concatenated list, including blocks that straddle a job
boundary, serializes to one valid stream. No bit is spent
at a cut. The only trace of a cut is that no copy token
extends across it.

Legality of a copy depends on the bytes before it and not
on how those bytes were parsed. That is the entire reason
this division works. A format whose tokens refer to
earlier tokens, such as repeat offsets, needs the token
state at each cut as well.

## Speculative parses that agree with the serial parse

Can the cut disappear from the token list as well? In
[ParseMerge](../RCompress/Algorithms/ParseMerge.lean) a
`Strategy` chooses the token at a position from the
position alone. The walk from a start is then a path of
increasing positions in a functional graph.

**Theorem.** `parse_split` divides any parse at any stop
into the tokens before it and the parse from the landing
position. `merge` states that two walks that visit a
common position emit the same tokens from there on. For
any number of jobs, `stitched` and `serial` prove that
slices of the jobs' own token lists spell the serial
parse. A job starts at an arbitrary position. Its tokens
count from its meeting position, which the preceding job
also reaches.

`Linked` lists the facts a scheduler observes. Every job
visits its own meeting position and that of the next job,
and meeting positions do not decrease. `meets` derives the
two visits from equal landings after a stop. The order is
a comparison of positions. The join computes no token. A
job runs past the start of the next job to that job's
meeting position, so the bytes between a job start and
its meeting position are parsed by two jobs and one copy
is discarded.

A job does not hold the earlier input.
[ParseTrim](../RCompress/Algorithms/ParseTrim.lean)
proves window locality for the reference hash-chain
strategy. **Theorem.** `pick_trim` shows that the search
result at a position that keeps its whole window is
unchanged when all older bytes are dropped. This includes
hash collisions and the depth limit, because candidates
are visited nearest first and none beyond the window can
improve a match. `encode_tail` lifts it to the encoder. A
job given the window before position c and the input from
c computes exactly the serial strategy's parse from c.
`visit_tail` moves a visit that the job observes in its
own buffer to the serial walk.

`encode_merge` combines both results for two jobs, in the
coordinates of the second job's own buffer. `owned_eq` and
`owned_serial` do so for any number of jobs. Each job
keeps only its window and the remaining input, and the
slices of their token lists are the token list of the
single-job reference encoder.

Three limits are part of the statement.

1. The choice must depend on the position alone. Lazy
   evaluation that carries a pending match, match finders
   that skip insertions, tables in which an expired entry
   can be visited before a live one and parameters adapted
   per block all need a richer state. The same argument
   applies to any state that two walks can compare for
   equality. It was not carried out here.
2. A job holds the whole remaining input. A lookahead
   shorter than the longest match is outside the model.
3. The result is a token list. Block cuts chosen from a
   running count need not realign after a displaced start.
   Identity of the final bytes needs cuts that are a
   function of the token list, or a serial pass over it.

**Hypothesis.** A meeting position exists a few tokens
after each job start. The end of the input is always a
meeting position, so the theorems never fail. They can
degenerate to the serial parse. The small experiment
below found every meeting within 24 bytes. This
repository has no corpus measurement of that distance.

## Fragments at prefix-sum offsets

[Piece positions](../RCompress/Algorithms/JoinEffect.lean)
already follow from per-chunk summaries, and
[the open encoding](../RCompress/Formats/Deflate/AlignHead.lean)
of a prefix does not depend on what follows it. The
remaining step is physical. Jobs write into one buffer at
the same time, and two neighbours share the byte that
holds their joint.

**Theorem.** In [PackMerge](../RCompress/Core/PackMerge.lean)
`embed` writes a fragment at a bit offset of an otherwise
zero stream. `embed_eq` shows that it touches whole zero
bytes followed by the fragment at phase offset mod 8.
`pack_or` proves that the bytewise OR of two such buffers
is the sequential packing. `pack_all` extends it to
offsets that are prefix sums of the fragment lengths, and
`pack_jobs` to any completion order. `pack_joint` is the
form with one combined byte per joint, and `joint_length`
bounds the shared part by one byte.

This is a statement about lists of bytes. Concurrent
access to the shared byte, cache effects and the cost of
the prefix sum are engineering questions. Stored blocks
depend on their bit phase through padding, so their
fragments are produced after the offset is known.

## Checksums

The wrappers need no new result. [Adler-32 and CRC-32](Checksums.md)
combine partial sums from the right operand's length, and
the [register jump](../RCompress/Algorithms/CRCJump.lean)
of the [copy study](CRCCopy.md) advances a CRC over that
length with a logarithmic number of word products. A job
returns its sum and length with its payload or token list.

## Evidence and reproduction

**Experiment.** `lake test` runs
[the job checks](../Checks/Jobs.lean). For four parameter
sets it cuts a generated text at every position, lets a
second job see only the window before the cut, finds the
first common position and compares with the serial
encoder. All 964 cuts agree. In 320 the serial walk does
not pass through the cut, and the meeting is at most 24
bytes later. One of the four sets has a window longer
than its text, so its jobs drop nothing. Three runs with
69 jobs in total satisfy `Linked` and reproduce the serial
parse, with 12 meetings after the job start. Three more
runs with 74 jobs keep only their windows. Their plans
come from the jobs' own buffers, satisfy `Linked` and
reproduce the serial encoder, with 4 meetings after the
job start. A stored payload followed by a fixed
block that copies from it is refused by the independent
join and accepted by `chain`. Its credit, window and
order limits are checked, as are three chained payloads
and five fragments combined in three orders.

```bash
set -eo pipefail
lake build RCompress Audit
lake test > .lake/jobs.txt
grep -F '964 two-job cuts (320 off the serial path' .lake/jobs.txt
grep -F 'largest gap 24), 69 stitched jobs (12 moved)' .lake/jobs.txt
grep -F '74 windowed jobs (4 moved)' .lake/jobs.txt
```

The audit covers the five new modules. Their theorems
depend on `propext`, `Classical.choice` and `Quot.sound`
only.

## Handoff and negative results

Choose the division by what the output must satisfy.
Chained payloads keep jobs independent after the split
and cost a cut-dependent output. Token lists remove the
cost of the joint and require one writer, or the fragment
merge above, after all tokens exist. Speculative parses
remove the cut from the token list altogether. They
require a position-determined strategy with a window-local
index, and a writer whose cuts depend on the tokens.

Window locality does not require an index that forgets.
The reference index lists every earlier position, and the
proof shows that the old ones are harmless. Candidates
are visited nearest first. Every candidate after the
first one beyond the window is beyond it too, and none of
them changes the result. Locality can fail when an
expired entry is visited before a live one. Positions
stored modulo a ring size can make an old entry look
recent, and a sweep can depend on the stream offset.
Verify the corresponding property of a production match
finder separately, or compare complete search states at
the meeting position.

The independent join remains the only division that lets
a reader start at a cut. None of the three additions
produces restart points. A reader that decodes with
symbols for the missing window does not need them. That is
the subject of [parallel decoding](ParallelDecoding.md).
