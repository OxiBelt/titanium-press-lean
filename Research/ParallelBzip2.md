# bzip2 with many workers

The blocks of a bzip2 file do not depend on each other,
and each holds at most 900 000 bytes. Four things are
serial in the reference program all the same. The encoder
shortens runs first, and the place where a block ends
depends on the length of everything in front of it. A
block starts at any bit. The decoder learns where a block
starts from the end of the one before. And the last step
of the decoder follows one chain of rows through the
whole block. Can workers divide all four and return what
one worker returns, refused files included?

They can. For the encoder this holds for every division
of the input, for the decoder it holds for every set of
answers that workers have found in advance. Every file
that workers write with legal codes is read back. What
stays serial is a constant number of small steps per
block. In
a cost model that part gives a ceiling for the speedup at
a fixed block size, and a tree removes it. Nothing here
is a measurement, and nothing describes a particular
implementation.

| Step | Object | Main theorems |
|---|---|---|
| Shorten runs | Reports of parts | `part_state`, `workers_tokens` |
| Cut blocks | Tokens and their offsets | `block_length`, `expand_block` |
| Sort and undo it | Any sorted order | `unsort_sorted`, `column_unique` |
| Join blocks | Shifted bit strings | `join_fragments`, `streamSum_tree` |
| Find blocks | Marks of 48 bits | `blocks_ahead`, `marks_few` |
| Follow the rows | Chains between marks | `chains_serial`, `visits_once` |
| Code a block | Tables and their groups | `block_read`, `workers_back` |
| Write the output | Sums of sizes | `decode_workers`, `blocks_limit` |
| Schedule | A serial front | `blocks_rate`, `wrong_starts` |

The mark in front of a block and the search for it are
known from
[lbzip2](https://github.com/kjn/lbzip2) and from
[rapidgzip](https://github.com/mxmlnkn/rapidgzip). This
note adds proofs that the result is the serial one, and
the first step of the encoder as a prefix scan.

## The first step of the encoder

Four to 255 equal bytes become four of them and a count.
[RunTokens](../RCompress/Formats/Bzip2/RunTokens.lean)
has the serial encoder as a scan with a token in
progress. Every token knows its offset, which is the
length of the text in front of it (`chained_offset`).
**Theorem.** `expand_tokens` proves that decoding gives
the input back.

A block takes the tokens whose offset lies in its part of
M bytes. `blocks_join` proves that every token is in one
block and the order stays. `block_length` proves that a
block has at most M + 4 bytes, because only its last
token can reach beyond the part. `expand_block` proves
that every block decodes on its own.

A worker cannot know the offsets of its part of the
input, because runs cross the boundary and split at 255
bytes. [RunParts](../RCompress/Formats/Bzip2/RunParts.lean)
lets it report five numbers: byte and length of the first
run, the size of all complete runs between, byte and
length of the last run. A part with equal bytes only has
a report of its own kind. **Theorem.** `Part.join_assoc`
proves that reports combine associatively. `part_state`
proves that the report of the input in front of a place
is the state of the serial scan at that place. Any tree
of reports therefore gives every worker its state
(`part_tree`).

**Theorem.** `workers_tokens` proves that the blocks of
the workers together are the tokens of the serial
encoder. Each worker starts at any place whose token in
progress starts at or in front of its block.
`block_stop` says when it has read enough: as soon as a
token starts at the end of the block or behind it. The
number of blocks follows from the report of the whole
input (`blocks_enough`). So the file does not depend on
the number of workers or on the division of the input.

## One block and back

[Rotations](../RCompress/Formats/Bzip2/Rotations.lean)
proves the sorted rotations and their inverse from the
start. An order is `Sorted` when it has every position
once and the rotations ascend. **Theorem.**
`unsort_sorted` proves that the decoder gets the text
back for every such order. `column_unique` proves that
all of them give the same column. In periodic data some
rotations are equal, and their order is free. Then only
the number of the row that holds the text can differ, and
each of these rows is right.

`block_back` and `blocks_back` in
[BlockBack](../RCompress/Formats/Bzip2/BlockBack.lean)
put both steps together. The blocks of an encoder give
its input back, for every method of sorting.

## Blocks at any bit

A worker writes its block from bit 0 of a buffer of its
own. The position in the file is the sum of the lengths
in front of it. bzip2 fills a byte from the most
significant bit, the opposite of DEFLATE.
[Join](../RCompress/Formats/Bzip2/Join.lean) proves that
the two orders mirror each other, so the
[merge of the job study](ParallelJobs.md#fragments-at-prefix-sum-offsets)
carries over. **Theorem.** `join_fragments` says that the
shifted buffers, combined by a bitwise or in any order,
are the bytes of the serial encoder. `embedHigh_eq` says
that only the position modulo 8 changes the bytes of a
worker.

The checksum of a stream rotates by one bit for every
block. **Theorem.** `streamSum_tree` computes it from
pairs of a number of blocks and a word, in any tree. One
rotation by the number modulo 32 joins two pairs
(`spin_mod`).

## Blocks found in advance

[Stream](../RCompress/Formats/Bzip2/Stream.lean) has the
serial walk over a file: the header with the size of the
blocks, a mark, a block, another mark, the end of the
stream with its checksum, and maybe another stream. The
reader of a block is a parameter. It returns a block or a
fault.

Workers look for the mark at every bit and read the
blocks behind it. They know neither whether a block
starts there nor how large the stream allows it to be, so
they use the largest size of the format. The front walks
along the true blocks. It takes an answer if there is one
and its size is allowed, and reads the block itself
otherwise.

**Theorem.** `blocks_ahead` proves that this front
returns the serial blocks or the serial fault, for every
set of answers. `blocks_marked` is the reason why chance
marks are harmless. The front asks only at the positions
that the serial walk reaches. A worker that starts at
another one can find a perfect block there, and it still
changes nothing. The theorem needs a reader whose limit
only decides which blocks are too long.
[BlockReader](../RCompress/Formats/Bzip2/BlockReader.lean)
is a complete reader of the format, and `readBlock_fair`
proves this property for it.

`blocks_map` proves that the front never looks at the
bytes of a block. Seven numbers are enough, so its work
per block is constant. `blocks_limit` proves that a limit
for the output refuses exactly the files that are longer.
**Theorem.** `decode_workers` is the statement about the
output. Each piece is written to the sum of the sizes in
front of it, in any order, and the buffer is the output
of the serial decoder.

A file can hold wrong marks on purpose.
[Marks](../RCompress/Formats/Bzip2/Marks.lean) bounds
their number. **Theorem.** Two marks are at least 45 bits
apart (`marks_apart`), so a file of n bytes has at most
8 n / 45 of them (`marks_few`).

## Chains through the rows

The decoder sorts the last column by counting. That gives
every row a next row, and n steps from the origin spell
the block. Each step waits for memory. Several chains can
wait at the same time.

[MarkedWalk](../RCompress/Algorithms/MarkedWalk.lean)
marks any set of rows that contains the origin. A chain
starts at every marked row and stops at the next one.
**Theorem.** `chains_serial` proves for every permutation
that the pieces, joined from the origin on, are the
serial text. A block with period d returns to the origin
after d steps or fewer, and the joined turn is repeated.
`visits_once` proves that all chains together visit no
row twice, so they take at most n steps.

[Rows](../RCompress/Formats/Bzip2/Rows.lean) shows that
the next row is a permutation for every column, also for
one that no encoder has written (`rowNext_rows`).
`unsort_chains` therefore holds for damaged blocks too.

## Whole files

Between the last column and the bits of a block stand
three more codes: a move-to-front list, digits for the
runs of its front byte, and Huffman codes. They need
nothing from other blocks. A round trip needs them all
the same.

An encoder is free in four things: the order of equal
rotations, the row that it names for the text, the tables
and the table of every group of 50 symbols. `Choice` in
[BlockWrite](../RCompress/Formats/Bzip2/BlockWrite.lean)
holds these four, and `Choice.Valid` lists what the
format asks of them. **Theorem.** `block_read` proves for
every valid choice that the reader gets the block back
from its bits, whatever stands around them. Its parts are
the front of a block
([BlockHead](../RCompress/Formats/Bzip2/BlockHead.lean)),
the words of a table
([CodeWords](../RCompress/Formats/Bzip2/CodeWords.lean)),
the groups
([Groups](../RCompress/Formats/Bzip2/Groups.lean)) and the
symbols of the column
([ColumnCode](../RCompress/Formats/Bzip2/ColumnCode.lean)).

**Theorem.** `workers_back` in
[FileWrite](../RCompress/Formats/Bzip2/FileWrite.lean) is
the statement about the whole method. Workers write the
blocks of the input with any valid choices, and put the
bits to the sums of the lengths in front of them in any
order. Other workers read the file behind any marks and
hand over any part of their answers. The result is the
input. `serial_back` says the same for one writer and one
reader. A mistake in the search for good tables can
therefore cost space, but no data, as long as the tables
are valid.

A valid choice always exists.
[PlainEncoder](../RCompress/Formats/Bzip2/PlainEncoder.lean)
sorts the rotations and gives all symbols nearly the same
length. **Theorem.** `decode_encode` proves that every
input comes back from its files, for all nine sizes of a
stream and for parts from five bytes up to four less than
this size. `flat_full` proves that its tables have no
free word. The format does not ask for this, but one of
the decoders below does.

## Time in a cost model

The model is that of
[the parallel DEFLATE decoder](ParallelDecoding.md#time-in-a-cost-model),
with blocks in place of chunks. Reading or compressing a
block takes the place of decoding, one constant step of
the front that of a window, and writing the block to its
place that of resolving.

Let a serial program cost a per byte, all jobs together
c per byte and the front tau per block, and let no block
have more than S bytes. **Bound.** `blocks_rate` in
[BlockJobs](../RCompress/Cost/BlockJobs.lean) covers
every greedy schedule on p workers. If the input has at
least m full blocks per worker, the blocks are half full
on average and 2 m p tau <= c S, the speedup is at least
m/(m + 2) of p a / c. The gain per worker is a constant.

The last condition limits p, not the length of the input.
A serial front has the ceiling a S / tau
(`window_ceiling`). Sums of sizes and checksums combine
in trees, and with a tree `tree_scales` reaches the rate
p a / (c + 4 tau / S) for every p on long files.

A file that consists of one block is different. Its codes
are read in series, and `serial_ceiling` applies: if that
takes u per byte, no number of workers is faster than
a / u. The gain grows with the number of blocks.

Wrong marks cost time, not correctness. **Bound.** By
`wrong_starts` they do not make the decoder slower than
one worker if a worker takes a known block before a guess.

## Evidence and reproduction

**Experiment.** `lake test` runs
[the checks of this study](../Checks/ParallelBzip2.lean).
The first step is tested on 861 inputs: all strings of two
letters up to length 8, pairs and triples of runs around
the lengths 4, 255 and 510, and mixed runs that fill many
blocks. The text agrees with a program on arrays that
shares no definition with the model. For 9234 blocks a
worker starts at two places each, 6219 times inside a run,
and finds the serial block. Reports of three parts agree
in three trees.

All permutations of up to six rows give the serial text
for 56 529 sets of marks, and 1766 of the 2159 walks are
back at the origin early. The rotations of 875 texts were sorted with the
ties in two orders, which differ for 56 of the texts, and
every row that holds the text gives it back. For 1641
pairs of a column and an origin, sorted or not, all sets
of marks agree with a program that counts.

Four small files of the reference program and an empty
one give their texts. Their blocks were joined to streams
of several blocks. In one of these a block holds unused
selectors that spell the mark and behind it a complete
block with the right checksum. A worker reads that block
without a fault, and the front does not take it. The
reference program and two parallel ones read the joined
files as well. In 662 reads with different answers, output
limits, shortened, extended and damaged files the front
agrees with the serial walk, and 529 of these files are
refused. Invented blocks with lengths up to 900 000 test
the size that a stream allows, with 2304 sets of answers.

The writer was tested with 1148 blocks in 236 files. They
cover ties in two orders, every row that holds a short
text, two to six tables, code words of one to 20 bits,
tables with free words and groups that nothing uses. The
plain encoder wrote 897 files for 321 inputs. All of them
come back, with one reader and with answers of workers.
The same 1133 files were given to other programs once.
bzip2 1.0.8 and pbzip2 1.1.13 return the right texts.
lbzip2 2.5 refuses the tables with free words. It reads
all 897 files of the plain encoder, which has none.

```bash
set -eo pipefail
lake build RCompress Audit
lake test > .lake/bzip2.txt
grep -F 'checked 861 inputs in 9234 blocks' .lake/bzip2.txt
grep -F '56529 sets of chains (1766 short cycles)' .lake/bzip2.txt
grep -F '(529 refused, 8 right marks, 1 hidden)' .lake/bzip2.txt
grep -F '1148 blocks with chosen codes, 897 encoded files' .lake/bzip2.txt
```

The audit covers the 19 new modules. Their theorems depend
on `propext`, `Classical.choice` and `Quot.sound` only.

## Handoff

A port has to establish the following facts. Everything
else is covered by the theorems.

1. A run splits after 255 bytes, counted from the start of
   the run and not from the start of a worker's part. The
   report of a part keeps the full lengths of its first
   and its last run.
2. A token belongs to the block in whose part it starts.
   A block then has at most M + 4 bytes, and M + 4 may not
   exceed the size that the header of the stream names.
3. A worker takes its state from the reports in front of
   its start. It reads on until a token starts at the end
   of its block or behind it.
4. Rows with equal rotations may stand in any order. If
   the file has to be the same for every method of
   sorting, the encoder names the first row that holds the
   text of the block.
5. The bits of a block depend on its own bytes only. The
   buffer is shifted by the position modulo 8, and the
   byte that two neighbours share is combined with or.
6. Workers and the front use the same reader. The size of
   the stream enters it at one place, where a block turns
   out to be too long. If the answer of a worker is longer
   than the stream allows, the front reads the block again
   and finds the serial fault.
7. Answers are blocks. A worker that fails says nothing,
   and the front finds the fault itself if the serial walk
   reaches that place.
8. The checks have an order: the size of the stream, the
   output limit, a missing count at the end, the checksum.
   A block that exceeds the output limit is refused as a
   whole.
9. The origin is marked. A chain ends at the next marked
   row and not after a number of steps. If the joined
   pieces are shorter than the block, they are repeated.
10. Work behind wrong marks is lost. A worker takes a
    block that the front has reached before any other. The
    answers that nobody takes need a limit for their
    memory, and workers may start only a limited distance
    ahead. `blocks_ahead` covers every such rule.
11. An encoder may search for its tables as it likes.
    Every table has a length from 1 to 20 for each symbol,
    and its words have to fit. Every group names one of
    the two to six tables, and there are at most 18 002
    groups. An encoder should leave no word free, because
    not every decoder accepts that. A decoder has to
    accept it, because the reference program does.

## Limits and negative results

The theorems about files hold for every valid choice and
say nothing about its quality. How an encoder finds small
tables and good groups is outside this study, and so is
the size of a file. This search is local to a block and
does not depend on the number of workers. The writer is a
model on lists. It is slow, and a port has to show that
its own bits are those of a valid choice.

The reader is a transcription of the format as the
reference program reads it. There is no specification to
prove it against, and the agreement was tested on small
files. It is written for proofs and is slow. Blocks that
are marked as random need a table of gaps, which is a
parameter here, and no such file was tested.

An encoder with this rule ends its blocks at other places
than the reference program. Its files are the same for
every number of workers, but not those of the reference
program.

`visits_once` bounds the sum of all chains and not the
longest one. A file can be made in which one chain has
nearly all rows, and then more chains do not help. How
even the chains are on real data is a question for a
measurement.

The model has equal workers, integer costs and free
dispatch. It has no memory in it, although the sort of the
encoder and the walk of the decoder mostly wait for
memory. The constants a, c and tau are parameters. The
condition of `blocks_rate` needs a bound for the slowest
block, and the time of a sort depends on the data.

The input is one complete list of bytes. A reader that
receives it in pieces was not modeled.
