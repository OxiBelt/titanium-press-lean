# Research guide

Start with the [measured results and counterexamples](Findings.md) and
the [implementation handoff](Handoff.md). Use the [standards ledger](Standards.md),
[theorem source ranges](Evidence.md) and [source recheck](SourceReview.md)
to review assumptions. The [protocol](Program.md), [corpus instructions](Corpus.md)
and [journal](Journal.md) cover reproduction and investigation history.

| Question | Jump to the study family |
|---|---|
| Where are the independent oracles? | [Match and replay](#shared-match-and-replay-algorithms), [mixed issues](#exact-schedule-synthesis-for-mixed-lz-waves), [fixed DEFLATE](#deflate-and-direct-execution), [Zstandard](#joint-zstandard-parsing-and-replay) |
| How do code choices interact with physical bytes? | [DEFLATE blocks](#deflate-entropy-and-block-optimization), [learned prices](#joint-parsing-under-learned-deflate-prices), [Zstandard sequences](#zstandard-sequences-and-parsing), [Brotli encoding](#brotli-encoding-and-optimization) |
| How do wrappers and dictionaries change the answer? | [gzip headers](#gzip-header-resumption-and-extra-fields), [preset sets](#complete-zlib-decoding-with-an-application-supplied-preset-set), [Zstandard catalogues](#zstandard-dictionary-provenance-and-compiled-resolution), [Shared Brotli](#shared-brotli-dictionaries-and-groups) |
| How much state must a reader retain? | [Rolling Brotli](#brotli-continuation-memory-and-latency), [checkpoint information](#checkpoint-information-for-present-output-and-future-reads), [history growth](#online-decoder-reservations-and-exact-growth-schedules), [real packet costs](#predict-scheduled-history-costs-from-one-decode) |
| How do container profiles differ? | [Framing](#shared-brotli-containers), [packet validation](#streaming-layout-and-resource-validation), [continued channels](#scheduled-extraction-of-continued-shared-brotli-channels), [conflicting conventions](#shared-brotli-container-interpretation-and-profile-diagnostics) |

## Shared match and replay algorithms

- See the [replay handoff](Replay.md) and the [exact parse oracle](Oracle.md).
- The [copy and parsing study](DistancePruning.md) covers vector schedules, exact distance pruning and counterexamples.
- The [mixed scheduling study](MixedWaves.md) derives an exact two-mode optimizer and its break-even condition.
- The [indexed replay study](IndexedHistory.md) replaces repeated list traversals and bounds retained block history.
- The [indexed match study](IndexedMatches.md) proves collision-safe candidate coverage and a whole-parse greedy work bound.
- The [shortest-path study](Shortest.md) certifies suffix prices and exact interval pruning.
- The [adaptive index](AdaptiveIndex.md) proves a run-dependent split and reports exact chain counters and workload frontiers.
- The [rolling history study](RollingHistory.md) proves deferred ring updates, a single copy-source switch and packet invariance.
- [Optimal ring rotation](RingRotation.md) derives the minimum data-independent writes after any local or external copy and checks actual cyclic arrays.

## Bits, codebooks and checksums

- The [bitstream handoff](Bits.md) covers prefix fields, packing, bounded refill and field fusion.
- The [prefix study](PrefixCodes.md) proves both code orders, exact table planning and a specialization limit.
- The [length-limited coding study](PackageMerge.md) proves weighted optimality and reconstructs complete canonical widths from packed merge decisions.
- The [checksum study](Checksums.md) covers adaptive Adler reduction, CRC table construction and four independent lanes.
- The [refill optimizer](Refills.md) proves minimum calls, bounded read-ahead and exact suffixes in a 64-bit model.

## DEFLATE grammar, writers and streaming

- The [fixed DEFLATE handoff](Fixed.md) includes a single-block optimality proof and gzip cross-checks.
- The [dynamic DEFLATE study](Dynamic.md) proves optimal run coding under an explicit codebook menu.
- The [DEFLATE stream study](Deflate.md) composes stored and compressed blocks with exact suffix handling.
- The [bounded writer](BoundedWriter.md) proves minimal drains and packed fixed DEFLATE emission at corpus scale.
- The [DEFLATE state machine](DeflateMachine.md) covers all block types and proves tight dynamic-header limits.
- The [fused wire decoder](WireReplay.md) preserves first failures across chunks and proves a sharp 1,032-byte output bound per incoming byte.

## DEFLATE entropy and block optimization

- The [dynamic block study](DynamicBooks.md) trains optimal sparse payload trees and selects complete DEFLATE, gzip and zlib streams.
- The [header run study](HeaderRuns.md) preserves every menu minimum while reducing the command catalogue.
- The [joint header study](JointHeader.md) proves the minimum over all complete code-length alphabets for a fixed pair of data books.
- The [zero-run study](ZeroGrid.md) reduces that search to short-command tables with four cost terms per run.
- The [refitting study](HeaderRefit.md) proves descent and compares alternative seeds with the complete-tree oracle.
- The [data repricing study](Reprice.md) optimizes supported paths under arbitrary learned fees and compares full streams with a joint body oracle.
- The [price ordering study](PriceOrder.md) defers match verification and skips sorting certified prefixes with identical output.
- The [range-minimum study](RangeMinima.md) preserves full path tables with bounded aligned groups and exact query costs.
- The [on-demand study](DemandMinima.md) proves a one-sided cache-hit test, a fill bound and a comparison threshold.
- The [DEFLATE cut optimizer](BlockCuts.md) minimizes the absolute end position on a finite grid while carrying history across blocks.
- The [shared suffix study](SharedSuffix.md) proves equal bytes with one input index and one shared fixed pass per end cut.

## zlib and gzip wrappers

- The [zlib and gzip study](Wrappers.md) covers optional fields, dictionaries, checksums and member concatenation.
- The [wrapper header study](HeaderScans.md) checks bounded gzip metadata skipping, 57-bit checkpoints and zlib preset negotiation.
- The [zlib opening study](ZlibMinimum.md) proves minimum state counts and verifies five equivalent FCHECK tests.
- The [streaming wrappers](StreamingWrappers.md) preserve integrity, suffixes and cumulative gzip member budgets across packets.

## Checksum execution on compressed data

- [Periodic hashing](PeriodicHash.md) proves the complete word-cache frontier and checksummed command equivalence.
- [Symbolic CRC updates](CRCCopy.md) replace a whole backward reference by three prefix states and one coefficient application.
- [Reversible coefficient checkpoints](CRCCheckpoints.md) minimize stored words under an XOR budget.
- [Transposed CRC tables](CRCLayout.md) remove the residue index and prove a byte-budget selector.
- [Adler-32 copy updates](AdlerCopy.md) prove bounded arithmetic, prefix removal and zlib preset emission.
- [Adaptive prefix probes](PrefixProbes.md) establish tight information bounds for two legal copies.
- [Endpoint recovery](EndpointRecovery.md) proves the sharp CRC and Adler widths, table schedules and probe trade-offs.
- [Sparse checksum planning](ChecksumDemand.md) derives the least dependency set and an exact dense family.
- [Compressed-domain execution](ChecksumExecution.md) proves circular storage, preset removal and joint CRC/Adler evaluation.
- [Checksum ring conflicts](ChecksumHazards.md) proves exact capacity thresholds and deferred commits.
- [Ascending checksum cuts](ChecksumOrder.md) protect a small ring with one saved value and prove exact read savings.

## History, presets and wrapper changes

- [Compressed input inspection](Inspect.md) proves raw and wrapper summary equivalence and exact payload preservation.
- [Minimum parse history](HistoryCredit.md) proves exact resource summaries and an optimal sparse representation.
- [Wrapper transfer](WrapperTransfer.md) preserves exact raw payloads and chooses the minimum zlib window.
- [Zlib dictionary rebinding](ZlibRebind.md) reconstructs a valid preset from a separate sparse value list.
- [Dictionary identifier information](AdlerOmissions.md) proves a sharp three-byte bound and all minimum-span placements.
- [Shared selection](SparseOmission.md) uses the parse to choose dictionary omissions without transmitting positions.
- [Dictionary removal](PresetRemoval.md) translates genuinely preset-dependent zlib to gzip with sharp growth bounds.
- [Minimum prefix replacement](PrefixRefresh.md) retains the longest reusable suffix and bounds regeneration by 33025 bytes.
- [Pricing a common suffix](Sharing.md) proves byte-identical deferred selection and exact token contributions.

## DEFLATE block editing and member concatenation

- [Raw DEFLATE joins](Splice.md) proves the exact byte saving and an optimal field packing schedule across block boundaries.
- [Shortest dynamic blocks](DynamicMinimum.md) proves sharp 58-bit and 90-bit minima and all minimizing header and terminator prices.
- [Small parse cutoffs](FixedCutoffs.md) proves when fixed beats or ties every dynamic alternative on the same tokens.
- [Minimal training guard](GuardClasses.md) proves the exact 746-state summary for future queries at all bit positions.
- [Phase-independent rows](PassRows.md) factors the guard into 116 proved-minimal count rows and a phase, with a 464-byte logical word table.
- [Fixed starting position](KnownPhase.md) proves the 609-state minimum separately at every phase and realizes it as a decision table.
- [Alignment fillers](Alignment.md) minimizes alignment under any block cap and reduces arbitrary schedules to three local choices.
- [Joining schedules](JoinSchedule.md) computes exact byte, shift and insertion frontiers with polynomial state bounds.
- [Constrained dynamic fillers](DynamicFillers.md) realizes all 128 combinations of opening bits and alignment in two inserts.
- [Padding reuse](PaddingReuse.md) classifies all 255 phase and tail combinations and minimizes compatible aligned joins.
- [Byte edit certificates](ByteEdit.md) proves exactly one or two changed left bytes and emits a checked range descriptor.
- [Reusable member parsing](MemberCursor.md) checks entire gzip sequences and eliminates repeated suffix bit conversion.
- [Gzip series conversion](Meld.md) proves exact reassembly, minimum windows and sharp wrapper savings at every frontier point.
- [Marginal edit values](EditBenefits.md) prices an optional second change with eight three-bit answers and a 32-byte table.
- [Budget allocation](EditThreshold.md) proves the optimal tie mask, complete benefit curve and sufficiency and necessity of six counts.
- [Capped edit summaries](Saturated.md) characterizes all future price queries and the earliest saturation test.
- [Minimum curve storage](CurveRank.md) proves the binomial state count, exact rank and inverse, and checked intermediate products.
- [Global source edits](MemberAllocation.md) realizes the complete aligned prefix frontier with retained source ranges.
- [Aligned gzip conversion](AlignedFile.md) closes the edit frontier into complete minimum-size gzip and zlib outputs under both budgets.

## Zstandard framing and block decoding

- The [Zstandard framing study](ZstdFrames.md) covers framing syntax, skips and raw/RLE round trips.
- The [Zstandard decoder](ZstdDecoder.md) composes frames, dictionaries, entropy decoding, history and checksums.
- [Three-source replay](ZstdSources.md) handles dictionary crossings, proves exact sequence-history sufficiency and verifies bulk ring commits.
- [Byte-driven events](ByteDriver.md) preserve arbitrary packet cuts and establish the minimum skippable-frame countdown state.
- [Incremental Zstandard](ZstdStream.md) proves packet and pull equivalence, bounded release and the exact expansion envelope.
- [Typed Zstandard diagnostics](ZstdDiagnostics.md) preserves output, rejected inputs and the first fault under arbitrary packetization.

## Zstandard sequences and parsing

- The [Zstandard repeat study](RepeatStates.md) proves an exact five-state optimization for fixed parses.
- The [interleaved sequence study](SequenceWire.md) connects five-state optimization to serialized bytes.
- The [Zstandard grouping study](ZstdGroups.md) proves complete compressed-frame round trips and repeat repricing across block choices.
- The [forced-offset study](ForcedOffsets.md) proves three byte-identical implementations and derives when each comparison schedule wins.
- The [Zstandard price derivation](ZstdPrices.md) proves a sharp local 25/23 ratio and an explicit whole-frame approximation guarantee.
- The [exact sizing study](ZstdQuotient.md) minimizes the predefined cost states and proves byte-identical deferred serialization.
- The [FSE gap study](FSEGap.md) proves an exact continuation bound and a tight three-label pruning rule.
- The [exact entropy parser](ZstdExact.md) minimizes sequence bits and bounds the residual header cost against the wire oracle.
- The [staged match study](ZstdStaging.md) proves how to share pricing across literal counts with at most four pending records.

## Zstandard entropy tables and dictionaries

- The [FSE study](FSE.md) proves transmitted frequency parsing, table construction and indexed inverse lookup.
- The [literal-section study](ZstdLiterals.md) verifies Zstandard tree descriptions and one- and four-stream coding.
- The [six-table Zstandard weight encoder](WeightBank.md) achieves a tight 108-byte worst case among complete positive accuracy-five dyadic tables.
- [Trained literal sections](LiteralTrees.md) integrate tree reuse with arbitrary block-local Zstandard parsers and bound local wire regret.
- The [exchange study](TreeExchange.md) reduces up to 759 moves to 30 slots, then finds a two-block reversal.
- [Optimal tree scheduling](TreeSchedule.md) prices future reuse and verifies the chosen plan against complete legal schedules.
- [Bounded suffix queries](SuffixCeilings.md) preserve those frame bytes and certify a cache choice with no excess hold-price calls.
- The [forward literal writer](ForwardLiterals.md) verifies descending output, eight-bit numerals and four independent lanes.
- [Packed literal tables](PackedNumerals.md) classify all 1,269 reachable fields and prove tight coding bounds.
- The [sparse FSE optimizer](SparseFSE.md) minimizes serialized Huffman weights over two accuracy levels and gives a one-byte approximation.
- [Phase dominance](PhaseFrontier.md) prunes that exact search without changing frame sizes.
- [Zstandard offset alphabets](OffsetSpan.md) lifts the code-31 restriction, proves a sharp description bound and attains the maximum in a complete stream.
- [Compact FSE construction](LiveTables.md) removes dense zero positions and replaces per-state normalization by a proved endpoint recurrence.
- [Packed FSE reads](PackedCounts.md) keeps untouched suffixes in byte form and proves when four continuation groups can be consumed with one byte test.
- [Zstandard zero-run scheduling](RunScheduling.md) proves exact offline and deterministic online bounds and eliminates repeated failed byte probes.
- [Formatted Zstandard dictionaries](DictionaryWriter.md) proves serialization, a size-coupling counterexample and the six-byte minimum for Huffman trees with at least 255 positions.
- [Dictionary-backed frames](DictionaryFrames.md) reuse all sequence tables and certify periodic regeneration.

## Zstandard inspection and header planning

- [Zstandard sequence budgets](ZstdNeed.md) inverts both window readings and finds the shortest sufficient dictionary suffix.
- [Zstandard block projection](ZstdProjection.md) skips literal decoding on validated material and proves the exact body floors.
- [Zstandard size inspection](ZstdInspect.md) validates arbitrary input and skips match replay on checksum-free frames.
- [Canonical threshold rows](ZstdThreshold.md) proves the 56-bit independent field minimum and exact SIMD width decisions.
- [Width-only literal validation](ZstdWidth.md) preserves exact stream acceptance without generating literal symbols for unchecked frames.
- [Exact boundary languages](ZstdClasses.md) proves the joint minima of 36 bits for all books and 32 for direct nibbles.
- [Indexed completion counts](ZstdIndexedCounts.md) executes full-size joint keys with a proved lookup bound and storage crossover.
- [Reachable count intervals](ZstdCountSlices.md) removes empty budgets and evaluates the last two rank levels arithmetically.
- [Direct count construction](ZstdBuildCounts.md) builds the small layout from its own earlier writes and proves exact query totals.
- [Variable count widths](ZstdNarrowCounts.md) packs each band at its minimum stride and verifies unaligned reads.
- [Flat book keys](ZstdFlatCounts.md) implements the byte directory and restores the exact validation engine.
- [Packed count bounds](ZstdCountBounds.md) certifies successful construction, both byte totals and the sharp five-byte payload limit.
- [Active Huffman alphabets](ZstdActiveKeys.md) finds the sharp 138-leaf ceiling for fixed 32-bit validation keys.
- [Mixed validation keys](ZstdMixedKeys.md) solves the prefix capacity problem and compares four layouts per workload.
- [Window descriptor inversion](ZstdGrid.md) proves exact rounding, HTTP feasibility and the nine-test tree bound.
- [Zstandard header frontiers](ZstdHeaderMenu.md) solves the byte and window problem for every permitted subset of header forms.
- [Frame retargeting](ZstdRetarget.md) emits exact frontier headers over an intact body and trailer with a checked and a trusted route.
- [Fused validation and planning](ZstdCapture.md) captures exact window demand during rolling replay and incremental hashing.
- [Checksum-guided dispatch](ZstdDispatch.md) avoids replay when width validation suffices, with exact plan equivalence.
- [HTTP window migration](ZstdHTTPMigration.md) proves exact header-only feasibility and records a dictionary boundary interoperability difference.

## Independent schedules and Zstandard series

- [Serial peak scheduling](SeriesPeak.md) proves a general frontier selector, a two-cap specialization and a counterexample.
- [Zstandard series frontiers](ZstdSeriesBills.md) proves the optional-size two-cap rule and guards its use with per-frame policy.
- [Zstandard series collection](ZstdCollector.md) validates concatenated frames once per frame and preserves skippable wire ranges.
- [Complete archive emission](ZstdArchive.md) constructs every efficient point and preserves all skippable and block ranges.
- [Marginal window savings](SeriesSweep.md) computes exact two-choice frontiers with a proved comparison bound.
- [Zstandard byte steps](ZstdSavings.md) classifies local savings and combines the two-cap method with the exact sweep.
- [Extremal Zstandard series](ZstdRising.md) constructs actual files attaining the n+1 frontier bound through the HTTP cap.

## Zstandard internal field normalization

- [Zstandard count normalization](ZstdSequenceCounts.md) proves a two-byte shortest rewrite and isolates the numeric-zero interpretation.
- [Shortest literal headers](ZstdLiteralAliases.md) preserves the packed extent and bounds savings by two bytes.
- [Optimal block field rewrites](ZstdBlockPatch.md) preserves all decoder tracks and failures with up to three bytes saved.
- [Full-series field normalization](ZstdNormalization.md) preserves decoding, including rejection, without decompressing during rewriting.
- [Fractional limits for field normalization](ZstdRewriteLimits.md) bounds savings per series under both count rules.
- [Sharp Zstandard rewrite limits](ZstdRewriteSharp.md) realizes the limiting fractions with complete frames and explicit formulas.
- [Seven-byte savings detector](ZstdBlockBypass.md) proves a byte-identical bypass and finds no savings on 55 existing files.
- [Forecast probe lower bounds](ZstdForecastLower.md) proves seven reads can be necessary even for a binary answer.
- [Optimal six-byte reuse decision](ZstdSixQueries.md) proves the savings and the need for a certified cut.

## Brotli grammar and coding

- The [Brotli prefix study](BrotliCodes.md) covers zero-bit leaves and cumulative run coding.
- The [static dictionary and context study](BrotliDictionary.md) proves the exact 12-bit context bound.
- The [Brotli command study](BrotliCommands.md) covers length and distance inverses, switching and fused context maps.
- The [Brotli replay study](BrotliReplay.md) verifies all copy sources and termination with empty transformed words.
- The [Brotli stream study](BrotliStreams.md) verifies multi-block decoding and stored and singleton writers.
- [Brotli block type compliance](BrotliSwitchRule.md) rejects consecutive equal types and proves a safe early test for one-shot parsing.
- [Brotli width runs](BrotliRuns.md) gives an exact one-comparison price rule, a seven-bit greedy bound and a minimum 28-bit flat byte code.
- [Minimum Brotli prefix headers](BrotliBooks.md) jointly optimizes repeat spelling, auxiliary code lengths, skips and simple syntax.
- [Shared auxiliary tables](BrotliFactors.md) reduces the exact prefix search and prices wire size against width-decoder work.
- [Collapsed width decoding](BrotliCollapse.md) eliminates singleton command loops and replaces the implied trie with a fixed field.
- [Large-window distance limits](BrotliCutoff.md) fuses symbol validation with book parsing and defines the optional narrower decoder profile.

## Brotli encoding and optimization

- The [Brotli tiling study](BrotliTiles.md) proves a 12-period inverse, exact exceptions and a speculative whole-stream decoder.
- [Flat Brotli literals](BrotliFlat.md) derives every flat header minimum and verifies a general final-insertion writer with bounded bit packing.
- [Brotli literal training](BrotliTraining.md) proves payload optimality, prices depth alternatives and supplies an exact header-plus-payload oracle.
- [Unused Brotli leaves](BrotliHoles.md) proves a real byte book must activate an unobserved symbol and studies bounded support extension.
- [Header price bounds](BrotliDual.md) uses a verified Kraft relaxation to skip searches while preserving every selected byte.
- [Indexed Brotli encoding](BrotliPhrases.md) verifies arbitrary local LZ parses, three trained books, all ordinary distance settings and bounded packet emission.
- [Brotli recent-distance scheduling](BrotliRecent.md) proves an eight-history bound, 24 reachable subsets and six spellings per real copy.
- [Optimal fixed-book schedules](BrotliSchedule.md) gives an exact recent-distance optimizer, a byte-level counterexample to greedy selection and monotone repricing.
- [Early packet release](BrotliRegions.md) proves safe history boundaries, sharp dispatch bounds and a family forcing late decisions on actual Brotli wires.
- [Repeated-distance runs](BrotliBursts.md) shares four costs across eight starting histories and proves a sharp five-copy threshold for candidate queries.
- [Six ticket comparisons](BrotliTickets.md) proves a sharp decision bound, a shared four-or-five-symbol table and a three-copy threshold.
- [Eager Brotli payload delivery](BrotliRaw.md) proves safe byte cuts for raw and metadata blocks, avoiding quadratic input retries.

## Brotli continuation, memory and latency

- The [resumption study](BrotliResume.md) proves arbitrary byte-split invariance and the stability of partially available output.
- The [cut study](BrotliCuts.md) synthesizes the earliest legal output split with a bounded checkpoint search.
- [Growing Brotli history](BrotliHistory.md) covers arbitrary copy pulls, a tight eviction lower bound and the complete capacity versus call-count frontier.
- [Rolling Brotli decoding](BrotliRolling.md) verifies every input partition with growing history, previews and byte-cut lower bounds for ordinary streams.
- [Brotli output quotas](BrotliQuota.md) defers validated copies, proves the write limit and bounds output fragmentation over arbitrary input partitions.
- [Interruptible Brotli insertions](BrotliLiterals.md) carries literal contexts through every pause and caps the ready output array at the chosen quota.
- [Sharp Brotli header limits](BrotliHeaderLimit.md) proves maximum bit consumption for three profiles and constructs complete streams that attain each bound.
- [Bounded pending input](BrotliInput.md) proves when a paused Brotli decoder can reject all futures and reaches the final bit of the largest headers.
- [Staged Brotli coding headers](BrotliStaged.md) proves a strict saving in aggregate retained input for sufficiently deep cuts and limits tree-sized retries.
- [Adaptive field cuts](BrotliFields.md) bounds stalled coding input to 23 bits and proves how to minimize a dispatch bound under a chosen read limit.
- [Brotli header continuations](BrotliCheckpoints.md) integrates field cuts into the full decoder, with at most 222 unread bits at the 24-bit setting and a proved retry budget.

## Brotli reference addresses and mode changes

- [Brotli address preservation](BrotliAddresses.md) characterizes every safe window change for a fixed reference trace.
- [Brotli window query states](BrotliWindowClasses.md) proves exact class counts, merge equivalence and earliest saturation.
- [Brotli command tracing](BrotliCommandTrace.md) recovers the exact address bound during ordinary decoding without storing a trace.
- [First alignment repair](FirstAlignment.md) proves exact prefix costs and independent two-byte source lanes for header substitution.
- [Brotli stream substitution](BrotliRephase.md) composes address preservation and one alignment repair across all meta-block forms.
- [Brotli profile extraction](BrotliScan.md) proves exact admission and byte-preserving minimum-window rewriting from arbitrary input.
- [Brotli header choices](BrotliWindowFront.md) proves the four-point frontier over declaration, wire size and prefix writes.
- [Brotli distance-book transport](BookPort.md) proves the exact intersection, reverse edit and sharp eight-bit charge.
- [Cross-mode Brotli headers](BrotliControlBridge.md) proves a sharp 2,048-bit coding-header change with an interoperable stream.
- [Brotli meta-block transport](BrotliModeRows.md) connects address stability, control edits and exact padding at every boundary.
- [Reversible Brotli streams](BrotliModeStream.md) proves byte-exact conversion back across modes and admissible windows.
- [Phase and size effects](BrotliModePrice.md) proves the linear and balanced price algorithms and a sharp bound for every block count.
- [Price classes for legal streams](BrotliModeRank.md) counts every realizable WBITS size pattern and supplies a dense numbering.
- [Cross-mode window selection](BrotliModeMenu.md) proves a two-entry size and declaration frontier with a sharp one-byte tradeoff.

## Shared Brotli dictionaries and groups

- The [Shared Brotli study](SharedDictionary.md) covers dictionary files, large windows and a cross-decoder discrepancy.
- The [split-reference study](SharedSplit.md) derives compatible repeats and exact two-command fusion costs.
- The [dictionary routing study](SharedRouting.md) proves indexed context selection, size bounds and per-workload trade-offs.
- [Shared suffix and window constraints](BrotliSourceBudget.md) proves a compact 188-bit admission summary and minimum suffix lookup.
- [Window and dictionary frontier](BrotliTrade.md) derives the exact contiguous interval and a conservation law.
- [Preserving Shared Brotli copies](BrotliKeepSuffix.md) proves suffix execution, file patching and complete paired decoding.
- [Tracing without a site list](BrotliObserve.md) proves an arbitrary fold over decoded references and extracts the exact suffix constraints.
- [Paired Shared Brotli edits](BrotliPaired.md) selects and writes optimal suffix and window changes for validated file pairs.
- [Sharpness on full Shared Brotli files](BrotliTradeSharp.md) constructs programs requiring all 15 ordinary or 53 extended points.
- [Exact shared dictionary cuts](SharedGaps.md) proves disjoint positive window gaps and a six-bit intersection state.
- [Inverse suffix selection](SharedCutTest.md) tests a prescribed cut and recovers its minimum window.
- [Shared dictionary groups](SharedIntersection.md) proves a composable cut test and a closed form for the maximum common cut.
- [Minimum shared-cut storage](SharedGroupWidth.md) proves the 62-bit final and 68-bit extensible state bounds.
- [Concurrent and sequential groups](SharedGroupPrices.md) proves distinct exact frontiers and identifies the only peak plateau.
- [One dictionary for multiple streams](SharedGroupWriter.md) validates and emits full file groups in order with individual credits.
- [Complete-file group witnesses](SharedGroupWitness.md) realizes conflicting client cuts and schedule-dependent selection.
- [A 68-bit lower bound on actual files](SharedWireMinimum.md) proves optimal retained state before a second stream arrives.

## Shared Brotli containers

- The [container syntax study](ContainerWire.md) verifies the framing grammar and documents incompatible footer clauses.
- The [layout study](ContainerLayout.md) proves resource ordering, directory correspondence, self-sizing footers and exact padding.
- The [HighwayHash study](Highway.md) checks the frozen 256-bit profile and verifies speculative streaming updates.
- The [resource study](ContainerSources.md) proves dictionary causality, multipart checksums and a minimal repeat-policy mask.
- The [container execution study](ContainerExecution.md) composes continued decoding, archive extraction and exact credit thresholds.

## Container indexing and budget checks

- [Reverse recovery of an ordinary length](BackwardLength.md) proves the known positive-digit rule and an eight-byte promised-input shortcut.
- [Reading the last 28 bytes](ContainerFooterIndex.md) proves exact recognition and uniqueness of a final footer chunk.
- [The minimum suffix for footer access](ContainerFooterMinimum.md) proves sharp bounds of 27 and 28 with complete file witnesses.
- [Direct directory access](ContainerDirectoryJump.md) verifies an indexed seek with bounded non-directory input.
- [Content spans from copied headers](ContainerListing.md) proves ordered interval and output-charge equivalence.
- [Directory-based early rejection](ContainerGuard.md) safely applies a promised-input shortcut on the rejection path of an untrusted file.
- [The 617-byte directory bound](ContainerEntryLimits.md) derives the sharp interval for entries with usable header copies.
- [Bounded directory probes](ContainerEntryProbes.md) verifies three reading strategies and quantifies the cost of duplicated input.
- [Directory scan stopping rule](ContainerDebit.md) proves the exact visited prefix and remaining credit.
- [Bounded directory preflight](ContainerIndexGuard.md) proves equivalence of the early prefix scan on complete archives.
- [A 38-byte charge probe](ContainerChargePrefix.md) skips dictionary references and checksums on the budget path.
- [A charge-only archive guard](ContainerHintGuard.md) proves full extraction equivalence and measures the cost of weaker early rejection.
- [Minimal directory charge prefixes](ContainerChargeMinimum.md) proves the 38-byte general and 27-byte raw-only thresholds.
- [Reusing surplus sample bytes](ContainerChargeCache.md) proves no repeated input charge and exact successful scan volume.

## Corrections and standards

- [Standards and errata audit](VerifiedErrata.md) checks all five verified records, proves a sharp Brotli repetition threshold and derives the HTTP window gate.

## Experimental DEFLATE length aliases and compatibility

- [Length-258 compatibility](DeflateLengthAlias.md) isolates the extra spelling and characterizes all new item accepts.
- [Dynamic alias prices](DeflateAliasPrices.md) derives sharp nine-bit savings and nineteen-bit penalties for fixed books.
- [Huffman body minimization](DeflateAliasBody.md) proves exact body cost, bit consumption and bounded replay under the compatibility rule.
- [Complete alternate DEFLATE streams](DeflateAliasStream.md) proves mixed-block parsing, token and output bounds, and strict-language inclusion.
- [Alternate DEFLATE inside gzip and zlib](DeflateAliasWrappers.md) preserves wrapper integrity, credit and preset rules.
- [Strict DEFLATE conversion](DeflateStrictTransfer.md) proves a menu-wide optimum across alignment changes and nonexpansion of ordinary inputs.
- [DEFLATE leaf repair](DeflateDonor.md) constructs legal strict trees and proves a sharp nine-bit split guarantee.
- [DEFLATE donor charges](DeflateDonorPrice.md) proves availability, exact prices and a family forcing unbounded absolute payload growth.
- [Minimum DEFLATE donor](DeflateDonorBest.md) ranks at most 569 repairs and optimizes complete headers for the chosen edit family.
- [Two training cases](DeflateAliasTraining.md) optimize all dynamic payload books and all compatible spellings for a fixed parse.
- [Independent DEFLATE alias oracles](DeflateAliasOracle.md) compare all schedules and small Kraft-complete trees against the optimized trainer.
- [Unused prefix leaves](PrefixUnusedCost.md) proves a sharp minimum-frequency penalty and the singleton exception.
- [No mixed global payload minima](DeflateNoMix.md) proves strict domination, characterizes fixed-book ties and exhibits a one-bit loss.
- [DEFLATE two-book comparison](DeflateTwoBooks.md) proves exact conditional wire costs, strict byte ties and an additive 157-byte guarantee.
- [DEFLATE header query order](DeflateHeaderGate.md) proves an exact one-call test and pointwise optimal ordering for the two-book writer.
- [Mandatory run starts](DeflateWidthLower.md) derive a per-book header floor with fewer exact searches on the synthetic grid.
- [Zero-run representation](DeflateRunFloor.md) strengthens the header floor and proves a one-training shortcut for identical inputs.
- [Short width runs](DeflateShortRuns.md) strengthen the price certificate and reduce corpus header queries to one per file.

## DEFLATE run optimization by arithmetic

- [Four-count DEFLATE run grammar](DeflateRunCounts.md) proves exact price-set equality and bounded constructive expansion.
- [Zero-repeat exchange](DeflateRepeatExchange.md) proves a sharp four-or-three count bound with a constant-operation bulk edit.
- [Bounded repeat arithmetic](DeflateCountLine.md) reduces a two-variable price problem to three corners and a single formula.
- [Six-row width optimizer](DeflateFixedLong.md) proves exact minima for any fixed count of long zero commands.
- [Long-command bracketing](DeflateLongBracket.md) proves a sharp 31-zero cutoff using the prefix capacity of the header tree.
- [Seven-candidate DEFLATE run solver](DeflateRunArithmetic.md) proves exact price and failure agreement for arbitrary run lengths.
- [Arithmetic DEFLATE headers](DeflateArithmeticHeader.md) integrate delayed run emission and prove a sharp 1,113-attempt bound.
- [Early width feasibility](DeflateEarlyWidth.md) cuts the sharp arithmetic pass limit from 1,113 to 318 with the same ordered candidates.
- [All-alphabet arithmetic pricing](DeflatePriceProfile.md) preserves exact metadata selection and the minimum complete header cost.
- [Two endpoint observations](DeflateHeaderEndpoints.md) recover every price for code 18 with a proof for all zero-run lengths.
- [One exceptional run](DeflateOneException.md) uses the mandatory end marker to limit second endpoint calculations.
- [Endpoint table integration](DeflateEndpointTable.md) preserves the exact arithmetic writer bytes and bounds zero-run solver requests.
- [Zero-run price differences](DeflatePriceSlopes.md) prove concavity and three simultaneous bounds on the first increment.
- [A sharp 26-bit price increment](DeflateSlopeMaximum.md) uses run separation and a complete cross-alphabet witness.
- [Forty-bit header cost records](DeflatePricePacking.md) rank an explicit envelope, prove both inverses and recover all query answers.
- [Packed all-alphabet optimizer](DeflatePackedBank.md) proves byte identity with a 320-byte price bank and at most 25 tail probes.
- [Trained gzip and zlib choices](DeflateTrainedFrames.md) preserve wrapper semantics, test preset dependencies and prove exact strict rejection on savings.

## Prefix-code bounds, support changes and parse sensitivity

- [Independent slot-price certificates](PrefixSlotPrice.md) derive lower bounds even from overfull reference books.
- [Depth-15 support penalty](DeflateSlotPenalty.md) exhibits an exact 2k-bit price difference from one extra symbol.
- [Unbounded fixed-token saving](DeflateUnbounded.md) proves that one alternate match changes both optimal payload and complete-block costs without a constant bound.
- [Literal-end repair](DeflateLiteralRepair.md) proves a single-token change limits the previous growth to two bytes for the constructed family.

## Constructing complete length-limited books by slot price

- [Slot-price depth selection](PrefixBidDepth.md) computes independent capped lengths and proves the exact tie at a one-step crossing.
- [First feasible prefix price](PrefixBidSearch.md) proves a logarithmic probe bound and equivalent shift-based depth calculation.
- [Tie resolution](PrefixTieMix.md) obtains a Kraft-feasible book with loss below the largest individual frequency.
- [Capacity filling](PrefixCapacityPass.md) proves a single ordered pass closes the gap and strictly improves every incomplete result.
- [Approximate DEFLATE training](PrefixApproximation.md) composes two sparse error bounds and measures the complete header and payload tradeoff.
- [Sharp additive loss](PrefixBidSharp.md) constructs a family with exact gap equal to maximum frequency minus depth.
- [Reverse one-leaf search](PrefixReverse.md) gives the minimum edit charge by one test per leaf of an overfull reference.
- [Two-sided prefix construction](PrefixTwoSides.md) closes the entire adverse family and retains a distinct five-bit counterexample.
- [Dyadic tie selection](PrefixPriceProjection.md) proves optimal residual capacity by descending stakes and by a bounded histogram.

## Sharing exact DEFLATE metadata searches

- [Donor equivalence classes](DeflateDonorGrouping.md) price one leader per run multiset and preserve the exact optimum in the edit family.
- [Positive-width price functions](DeflateSevenProbes.md) reduce arbitrarily many runs of one width to seven additive counters.
- [Six measurements for real headers](DeflateSixQueries.md) distinguish bounded width classes despite a seven-query lower bound without a size limit.
- [An adaptive six-query minimum](DeflateTariffMinimum.md) uses 22 real codebooks to rule out all five-query policies.
- [Weighted vector numbering](WeightedCompositionRanks.md) gives exact ranks, inverses, capacity and cached lookup bounds.
- [Separator-aware run numbering](DeflateStatisticPacking.md) removes unattainable coordinates and recovers every positive-width price in thirty bits.
- [Thirty bits are necessary](DeflateStatisticMinimum.md) realizes at least 541,789,769 distinct width-nine responses inside legal headers.
- [A 181-bit joint key](DeflatePackedJointPrices.md) shares one budget across fifteen positive response vectors and all zero-run lengths.
- [Sparse pricing](DeflateSparsePrices.md) proves the same 181-bit key with at most 150 table reads, and an exact modeled break-even condition.
- [Kraft-aware sparse rank limits](DeflatePhysicalReads.md) sharpen the bound to 140 reads with an explicit complete header attaining it.
- [Joint donor classes](DeflateDonorClasses.md) preserve the exact edit-family minimum and combine the repair with strict gzip and zlib output.
- [Six interior classes](DeflateFlankClasses.md) group donor locations by the two run fragments and correct the last run for appended widths.
- [Donor prepartitioning](DeflateDonorPartition.md) shrinks the candidate list before joint ranking while preserving minimum charges.

## Optimizing strict DEFLATE trees by legal transpositions

- [Overlapping run edits](DeflatePairCorrection.md) correct a swapped pair in constant local work under fixed metadata prices.
- [Strict tree transpositions](DeflateExchangePrice.md) price both payload and header and certify the best single exchange under frozen metadata prices.
- [Monotone exchange scan](DeflateExchangeWindow.md) preserves the best single swap score with at most 17 candidates per width on average.
- [Bounded exchange training](DeflateExchangeTraining.md) certifies a non-growing raw stream and compares per-input cost frontiers for four search budgets.

## Gzip header resumption and extra fields

- [How much state survives two header checks?](GzipHeaderCRCState.md) proves the exact 16, 24 and 32-bit observation widths and constructs reachable gzip prefixes.
- [Shortest distinguishing gzip completions](GzipHeaderPairBound.md) exhibits more than 2^49 live residuals and chooses a provably shortest suffix between unequal constructed points.
- [An optimal-width packet header reader](GzipHeaderResumption.md) fits live header validation in 50 bits and refines whole-member parsing at arbitrary packet cuts.
- [Structured extra fields and checked metadata writes](GzipExtraWriter.md) proves sequence parsing, sharp capacity bounds and preservation of structured member metadata.
- [Which bytes must a subfield index read?](GzipExtraIndex.md) proves the exact byte probes for obtaining every identifier and payload length.
- [Optimal descriptor reads at fixed transfer width](GzipSubfieldIntervals.md) separates freely positioned intervals from reads constrained to aligned blocks.
- [All alignment prices in one descriptor pass](GzipAlignedSubfields.md) replaces repeated scans with a gap sum or a short difference array, with sharp phase bounds.
- [Three probes for validation and a sharp size threshold](GzipSubfieldValidation.md) separates syntactic acceptance from full descriptor recovery and bounds the savings of competing certificates.
- [Attaining the 63-read validation gap](GzipValidationBounds.md) constructs maximum-density regions admitting smaller validation certificates.
- [An unavoidable penalty for adaptive validators](GzipValidationCharge.md) proves that a strict saving on one valid layout forces a loss of at least 508 probes on another.
- [Counting all forced landing sites](GzipValidationLandings.md) raises the interior lower bound from 509 to 765 distinct byte positions.
- [Exact loss along an improving probe trace](GzipValidationTradeoff.md) proves a 764-probe minimum for indistinguishable legal alternatives and constructs a matching reader at every relevant length.
- [Every indispensable probe on the chain template](GzipValidationTemplate.md) establishes the exact observation set of every improving reader on the 256-record example.
- [What a late mismatch costs on a valid region](GzipValidationWorst.md) forces a 765-probe penalty somewhere on the full decision tree of any template-improving reader.
- [A matching minimax reader by reusing two answers](GzipValidationReuse.md) attains a uniform loss of 765 on all valid alternatives while saving one probe on the required template.
- [A lower bound with the exterior supplied for free](GzipValidationPrefix.md) compares adaptive query prefixes using only reads strictly inside the possible jump.
- [Changing an adaptive path inside a valid region](GzipValidationSwitch.md) turns a skipped high byte into a compulsory read after at least 765 interior observations.
- [Separating the remaining record charges](GzipValidationExterior.md) proves an additive accounting rule for high-byte observations before and at a long jump.
- [The exact minimax cost of any validation gain](GzipValidationMinimax.md) eliminates the gain-template assumption and characterizes all feasible size and loss pairs.

## Minimizing and scheduling gzip header readers

- [Recovering the pending-length checksum state](GzipHeaderPending.md) proves full CRC observability across a 256-byte gap and exhibits a collision at 768 bytes.
- [Deriving a scanner from legal header suffixes](GzipHeaderStates.md) connects a phase-specific continuation language to wire parsing and packet resumption.
- [Exactly when a running CRC can shrink](GzipHeaderQuotient.md) distinguishes full-state phases from a final fixed countdown that needs only a projected half.
- [Dense numbering of distinguished header states](GzipHeaderNumbering.md) uses disjoint phase ranges and a CRC projection to reduce the live codebook to 566,291,572,919,328 indices.
- [The exact live gzip header population](GzipHeaderMinimum.md) gives a prefix of at most 13 bytes for each of the 566,291,572,919,328 required states.
- [Jointly optimal header checkpoints](GzipHeaderPacking.md) packs ordered lanes at their counting bound and proves the 117-lane transition.
- [Requesting the longest safe header fragment](GzipHeaderPolling.md) minimizes requests under a packet cap and a uniform allowance for read-ahead.

## Shared Brotli packet lengths and framing

- [A packet reader for Shared Brotli lengths](ContainerVarintReader.md) recognizes bounded base-128 fields and returns the original bytes, including redundant groups.
- [Exactly 57 bits for a pending varint](ContainerVarintMinimum.md) counts all partial fields and separates every pair with the same one-byte continuation.
- [A moving sentinel for the 57-bit register](ContainerVarintStep.md) uses the highest set bit as the next insertion point and validates externally supplied checkpoints.
- [Associative reduction of varint lanes](ContainerVarintLanes.md) combines speculative input bytes without consuming data beyond the terminating field.
- [Minimum binary depth for termination detection](ContainerVarintDepth.md) matches all three structural lower bounds for a nine-lane recognition tree.
- [Pareto schedules for speculative length reads](ContainerVarintPareto.md) optimizes staged grouping for each histogram and allowed overread separately.
- [Bounded chunk delivery at any packet cut](ContainerChunkFeed.md) enforces a payload cap after the length and keeps the original header bytes.
- [Delivering chunk series without an intermediate list](ContainerChunkFold.md) fuses repeated scanning with an ordered state update and exact absolute offsets.
- [Packetized frame syntax with a reusable sink](ContainerFrameFeed.md) combines incremental signature and flag checks with ordered chunk delivery and a final callback.
- [Five states for the resource order language](ContainerOrderState.md) removes the event list and proves the exact state count for order acceptance alone.
- [Minimizing compact and extended order states](ContainerOrderMinimum.md) adds resource presence while keeping only four or six distinct continuation classes.
- [One-pass footer and repeat tracking](ContainerFooterState.md) drops the stored footer position when the location stream has distinct offsets.

## Shared Brotli directory validation and placement

- [Reconcile directory rows on either side of the index](ContainerDirectoryMerge.md) folds extracted headers into pending observations or unmet directory promises.
- [The exact peak of unmatched directory rows](ContainerDirectoryResiduals.md) prices row comparisons, proves mismatch irreversibility and derives the balanced-placement criterion.
- [The least self-consistent size from threshold events](ContainerSizeSweep.md) solves a monotone size equation exactly, even when several roots exist.
- [Directory spans as moving address events](ContainerDirectoryPrice.md) accounts for later entries, repeated metadata and the outer length varint.
- [A minimum directory among all legal spellings](ContainerDirectoryMinimum.md) checks the least price for writability and proves that failure rules out every valid candidate.
- [Merge eight ordered threshold columns](ContainerThresholdMerge.md) uses physical pointer order for a linear comparison bound at a fixed insertion gap.
- [Writing a directory at a selected physical gap](ContainerDirectoryWriter.md) checks the emitted frame, directory copies and pointer under explicit order and writability assumptions.

## Shared work across directory placements

- [One monotone sweep across delayed events](ContainerActivationClock.md) separates threshold eligibility from the query at which its charge takes effect.
- [A finite release calendar for directory prices](ContainerActivationCalendar.md) replaces a chain of future payment functions with one running total and an indexed array.
- [Sharp work bounds for the release calendar](ContainerActivationTraffic.md) counts each removed threshold once and bounds unsuccessful probes across queries.
- [Remove thresholds already reflected at zero shift](ContainerPositiveCrossings.md) separates fixed address widths from the events that can still grow as a directory moves.
- [Release addresses at the exact source cut](ContainerAddressStamps.md) represents directory movement by one stamp per copied row and at most one more for repeated metadata.
- [Merge release-stamped price columns](ContainerClockMerge.md) combines ordered radix streams and the calendar with a linear comparison bound.
- [Compute all placed directory spans together](ContainerAllPlacements.md) produces one price per physical gap and preserves every fixed-gap selection and refusal.

## Selecting Shared Brotli directory positions

- [Position geometry](ContainerPlacementCosts.md) recovers three observable costs from sizes and cumulative header weights.
- [A four-byte shift with a five-byte saving](ContainerPlacementCascade.md) exhibits a directory that finishes sooner when moved later.
- [Legal insertion positions](ContainerOrderGaps.md) reduce repeated ordering checks to a shared scan and two neighboring events.
- [Suffix extrema](ContainerPlacementLimits.md) test displacement and payload feasibility without rechecking every address at every cut.
- [Two metadata scans](ContainerPlacementCursor.md) compute each cut's position, queue weights, neighbors and largest shifted pointer.
- [Exact placement costs](ContainerCandidatePrices.md) combine numerical feasibility, order and all three candidate objectives.
- [Indexed candidate vector](ContainerPlacementVector.md) proves exact coverage and order of physically admissible placements.
- [Directional comparisons](ContainerTradeOrder.md) reduce strict dominance to oriented lexicographic tests and preserve tied placements.
- [Streaming dominance queries](ContainerTradeStream.md) share one eligible minimum across increasing queue limits.
- [Ordered Pareto scan](ContainerTradeScan.md) returns exactly the nondominated target rows in input order, even with external competitors.
- [Joint Pareto selection](ContainerTradeDuality.md) unites both sides of a queue minimum and preserves the exact list, with ties.
- [Tight linear comparison charges](ContainerTradeWork.md) prove the two-list upper bounds and matching families for all positive side lengths.
- [Linear Pareto filtering](ContainerPlacementWings.md) obtains the two ordered lists directly from header weights and proves global equality.
- [Exact placement planner](ContainerPlacementPlanner.md) returns every efficient cut and serializes a retained one without rerunning price search.

## Streaming layout and resource validation

- [Packet layout validation](PacketLayout.md) combines compact or extended order checking, the directory queue, the first repeat and the final footer.
- [Permanent layout failure](ContainerEarlyLayout.md) stops irreparable inputs before all chunk callbacks while preserving inspection.
- [Validated consumer fusion](ContainerValidatedSink.md) interleaves structure and arbitrary resource operations with exact success and failure semantics.
- [Packet extraction](ContainerPacketExecution.md) proves archive, remaining credit and body-cap semantics without a required frame list.
- [Two exact packet thresholds](ContainerPacketCredit.md) determine acceptance, decoded charge, largest body and exact refund under any cuts.
- [Boundary checkpoints](ContainerFramePauses.md) separate private state recovery from final consumer approval.
- [An exact in-flight decomposition](ContainerActiveChunk.md) reconstructs the completed transcript and the one unfinished word.
- [Pre-close credit conservation](ContainerBacklogCredit.md) identifies the resource and layout states of the delivered prefix.
- [Directory buffers at a pause](ContainerDirectoryBuffers.md) bound both row count and copied byte mass, with a sharp incomplete-file example.
- [Simultaneous retention bounds](ContainerPacketRetention.md) charge current word, directory rows and decoded bank at the same pause.

## Information required for delayed directories

- [Equal-length address families](ContainerAddressFamily.md) encode independent gaps without introducing decoded payload.
- [Directory suffix separation](ContainerDirectorySeparation.md) distinguishes all equal-length histories while preserving frame syntax for every crossing.
- [Separation at zero credit](ContainerZeroCreditSeparation.md) transfers the directory argument through the complete extraction semantics.
- [An exact checkpoint minimum](ContainerPrefixMinimum.md) counts the saved states required to decide arbitrary suffixes on equal-length prefixes.
- [Byte-exact gap checkpoints](ContainerGapPacking.md) recover indices from received words and distinguish noncanonical padding with identical rows.
- [Batched checkpoint digits](ContainerOffsetBatch.md) combine exact prefix records by rank arithmetic and certify fixed-width shifts.
- [Variable-length resource histories](ContainerTileFamily.md) allow arbitrary padding and two visibility flags at a common encoded extent.
- [Dense mixed-length ranks](ContainerTileCounting.md) count all padding and visibility choices using a four-number recurrence.
- [Distinguishing histories by trailing directories](ContainerTileSeparation.md) shows why a list of resource addresses alone cannot decide a later directory.
- [Exact checkpoint capacity at zero output](ContainerTileMinimum.md) separates even histories that cost nothing in decoded payload bytes.
- [Appendable checkpoints at the counting bound](ContainerTileRank.md) ranks reversed histories to update a compact index with no replay of preceding tiles.
- [Reaching the exact one-word limit](ContainerTileRegister.md) shifts the count window backward to fit the entire 103-byte checkpoint domain.
- [Invert the lagged count window](ContainerTileUnpack.md) restores a compact checkpoint with four 64-bit count lanes and an index.
- [Bounding rank width with one finite certificate](ContainerTileDensity.md) bounds the checkpoint size at every extent from two recurrence values.
- [Jumping to an arbitrary count with four coefficients](ContainerTileDoubling.md) replaces linear replay of individual extent changes with one composition per binary digit.
- [Outward rounding for binary count jumps](ContainerTileRounding.md) encloses every shifted count using small coefficients and a shared exponent.
- [A fixed arithmetic reservation within two bits](ContainerTileEstimate.md) bounds every serializable tile family instance using one multiplication and a power-of-two division.
- [A sixteen-cell certificate for joining extents](ContainerTileProducts.md) controls the correction for tiles crossing a proposed block boundary.
- [Certifying the block correction at large exponents](ContainerTilePowers.md) computes the intercept in a log-width bound while keeping the huge powers symbolic.
- [Two affine constraints on the exact rank width](ContainerTilePlane.md) combines a long recurrence jump with the correction for boundary crossings.
- [An exact rank width in one integer quotient](ContainerTileExact.md) computes the family minimum for all 63-bit extents using three 64-bit constants.
- [An exact division-free capacity query](ContainerTileShift.md) replaces the quotient with two independent wide products and two upper-half extractions.
- [Inverting checkpoint budgets](ContainerTileBudget.md) proves an exact extent cutoff and the Pareto choices for repeated decisions.
- [Checkpointing canonical byte prefixes](ContainerTileCodec.md) bridges the rank construction to the frame parser and to continuation acceptance on wire bytes.
- [A direct scanner with an exact tile budget](ContainerTileScanner.md) recognizes the compact language and folds arbitrary consumers without a general chunk parser.
- [Fusing canonical scans and rank updates](ContainerTileFusion.md) stores the one-word index without first building a frame or tile list.
- [Distinguishing extents through the final pointer](ContainerTileExtent.md) proves rejection even when histories differ only in trailing padding.
- [The exact cost of an unknown extent](ContainerTileAggregate.md) places all extents up to a bound in one dense disjoint union of ranks.
- [Exact width for the mixed-length index](ContainerTileAggregateWidth.md) recovers cumulative capacity using the fixed-extent quotient and three exceptions.
- [Recover the mixed index from the live window](ContainerTileMixed.md) folds the unknown extent into a 65-bit value without a second scan.
- [Predict the mixed extent from two leading bits](ContainerTilePredict.md) narrows each 65-bit code to two adjacent extents using a shift and a short exception mask.
- [Restoring a mixed index from one window](ContainerTileLookup.md) uses the same count state for the last extent decision and the first inverse step.
- [The exact count-window cache frontier](ContainerTileAnchors.md) optimizes worst-case initialization work under asymmetric forward and backward charges.
- [An indexed inverse with reusable count windows](ContainerTileAnchored.md) instantiates the cache frontier with a verified array and two directional recurrence loops.
- [Ranking histories across partial byte packets](ContainerTilePackets.md) consumes canonical prefixes at arbitrary byte boundaries with early overflow refusal.
- [A complete numbering of live packet cuts](ContainerTileCutCount.md) combines incomplete introductions, tile boundaries and three partial resource phases.
- [How many states does the packet ranker need?](ContainerTileCutMinimum.md) proves an exact 66-bit requirement and constructs shortest witnesses for all distinct live prefixes.
- [Direct restoration from a 66-bit checkpoint](ContainerTileCutRegister.md) restores the incomplete phase and all live rank lanes without replaying the old bytes.

## Exact-size padding and history normalization

- [Every gap in shortest-field padding sizes](ContainerPaddingSize.md) proves exactly which physical lengths need a redundant varint group in one padding chunk.
- [An exact padding frontier under payload caps](ContainerPaddingBudget.md) characterizes every one-chunk spelling at a given span and buffering limit.
- [Replacing equal spans of padding](ContainerPaddingReplacement.md) preserves packet extraction under any continuation when both spellings satisfy the chunk limit.
- [Coalesce the one-byte stress language](ContainerPaddingCoalesce.md) writes one padding chunk per positive gap while keeping every later extraction result.
- [The coalesced writer retains the exact minimum](ContainerPaddingMinimum.md) transfers the variable-extent checkpoint lower bound to histories using one pad per gap.

## Bounded checkpoint blocks and independent restarts

- [Minimum-count cuts for long rank histories](ContainerTileSchedule.md) splits in order at whole tiles and proves a count bound from the maximum unused extent.
- [A bit codec for bounded rank intervals](ContainerTileBlockCodec.md) encodes a series of bounded groups and leaves trailing bits available to the caller.
- [Use the next tile to shorten the preceding rank](ContainerTileBlockTrade.md) narrows each block alphabet without a new marker and proves canonical decoding.
- [Exact bit lengths for independent restart runs](ContainerRestartLengths.md) counts the possible bit lengths of a chain of rank blocks and proves a tight field-size bound.
- [Joint count and span tags](ContainerRestartTags.md) numbers the restart directory at minimum cardinality when both block count and run length are requested.
- [A directory for independent rank runs](ContainerRestartCodec.md) writes exact count and price tags before rank payloads and proves local access by a prefix sum.
- [A fixed payload and two opening fees](ContainerRestartFees.md) turns rank restart placement into an ordered cut problem with an exact price and a counterexample to regular spacing.
- [Optimal runs by an exact cut recurrence](ContainerRestartPlan.md) minimizes the measured wire bits, including the directory, over all subdivisions of the given blocks.
- [One ordered queue per opening fee](ContainerRestartQueues.md) reduces minimum selection to two heads while preserving full candidate coverage.
- [Maintain the candidates with two FIFO lists](ContainerRestartFIFO.md) checks a queue implementation that expires only its oldest entry and reverses delayed insertions when needed.
- [Linear queue work and reconstruction](ContainerRestartWork.md) charges reversals explicitly and replaces repeated prefix slicing with one backward pass.
- [Prepare two prices once per policy](ContainerPreparedRestart.md) hoists recurrence widths out of queue updates and composes grouping, planning and rank I/O.
- [Pricing the policy and run count](ContainerRestartEnvelope.md) adds a checked fixed-width configuration header to the internal checkpoint format.
- [The complete framed restart frontier](ContainerRestartMenu.md) retains nondominated profiles using total rank bits, group count and restart depth.

## Streaming comparison inside the directory

- [Reconcile directory rows as they arrive](ContainerDirectoryKeys.md) holds only unmatched source rows or unmatched advertised rows at complete-row boundaries.
- [Compare copied headers while reading the row](ContainerDirectoryScanner.md) specializes the byte scanner to the next pending entry and keeps only new promises as data.
- [Select the next scanner from the last result](ContainerRowSeries.md) allows a whole sequence of rows to be consumed without a temporary parsed entry list.
- [Consume a directory without assembling its body](ContainerDirectoryFeed.md) hands the repeat pointer to the state-dependent entry series and discharges the final row obligation.
- [A hard byte boundary for a streaming consumer](ContainerActionScan.md) finalizes a subparser at its declared length and preserves the complete outer suffix.
- [Route directory and padding bytes before assembly](ContainerPayloadRoute.md) checks padding online and hands directory rows directly to the live comparator.
- [Streamed actions preserve archive execution](ContainerArchiveDispatch.md) combines body routing with the real order, footer, directory and resource transitions.
- [Erase the old queue from active chunk state](ContainerFusedArchive.md) keeps the full packet interface while replacing the generic selector by a smaller explicit machine.
- [Peak header storage at every directory byte](ContainerFusedRetention.md) includes unfinished copies, exact comparison and input that never reaches a valid directory boundary.
- [Reject impossible future directory rows](ContainerHeaderAdmission.md) recognizes exactly the promised row lists realizable by a syntactic chunk suffix under the payload cap.

## Completed lengths and packet storage

- [A complete length spelling in one 64-bit word](ContainerVarintTerminal.md) derives the exact terminal range and eliminates a variable-length echo buffer.
- [One word for partial, complete and failed fields](ContainerVarintUnion.md) proves which register patterns correspond to legitimate parser states.
- [Updating the combined field register in place](ContainerVarintRelay.md) refines the independent scanner on arbitrary packets, overflow and unread suffixes.
- [Carrying the field register into the chunk body](ContainerPackedDispatch.md) eliminates active copies of length octets while preserving raw header equality.
- [Packed archive reading under both admission policies](ContainerPackedArchive.md) carries the register refinement through whole downloads and partial packets.

## Joint archive pressure and directory placement

- [Joint pressure at byte boundaries](ContainerArchiveProfile.md) measures coincident active-body and directory bytes under two streaming readers.
- [The last byte changes the peak](ContainerSegmentPeak.md) derives exact open-right and closed costs for counted segments.
- [A scalar peak formula for each accepted body](ContainerBodyPeak.md) uses the actual incoming and outgoing layout states and the chunk type.
- [The full packed chunk envelope](ContainerPackedPeak.md) accounts for the entire length spelling and committed state.
- [Isolating byte savings from fixed register costs](ContainerRawPeak.md) gives the buffered reader its own exact peak and separates two sources of savings.
- [Peak budgets without byte replay](ContainerPeakReplay.md) prices an entire parsed frame for the two decoders and a fixed-field control.
- [When both peak reductions are simultaneously tight](ContainerPeakOrder.md) characterizes exact equality by one critical visit in the layout walk.
- [Filling every legal directory size with four-byte headers](ContainerDirectoryFill.md) synthesizes exact-length directories with the fewest rows in the specified family.
- [A framed directory witness at every large cap](ContainerDirectoryWitness.md) adds empty raw resources, a fully extended field and a short footer.
- [Zero-credit witnesses with exact admission thresholds](ContainerWitnessArchive.md) establishes successful extraction for the exact-size wire family.
- [Tight archive savings at every body cap from eight](ContainerMaximumSavings.md) attains both storage bounds with the same admitted archive.
- [The minimum cap for an indexed file](ContainerSparseDirectory.md) derives three-byte and eight-byte thresholds from required resource and row grammar.
- [A tighter maximum without directories](ContainerSparsePeak.md) bounds the differential by the unavoidable two bytes above the relevant backlog.
- [Exact greatest reductions over all body caps](ContainerSavingsEnvelope.md) gives the piecewise optimum, feasibility cutoff and a witness constructor.
- [A composable summary for both sides of a directory](ContainerPeakSummary.md) measures a run of chunks with three associative aggregate values.
- [Composing pressure through an inserted directory](ContainerPeakComposition.md) eliminates the full layout walk given two directional summaries and the charged directory and footer.
- [Why the header-only frontier loses placements](ContainerArchiveProfileOrder.md) derives the packed pressure coordinate and checks a weaker pruning rule.
- [A 42-byte certificate against queue-first pruning](ContainerPeakCounterexample.md) proves the counterexample with three empty resources and no changed content.
- [Fusing pressure into the placement cursors](ContainerPeakColumns.md) adds one scalar per direction and proves exact agreement with independent repricing.
- [Direct emission from the packed peak frontier](ContainerPeakPlanner.md) proves the optimal set against single-placement observations and exact live packet budgets.
- [A larger search domain for inserted metadata](ContainerPlacedSpelling.md) defines arbitrary encoded directory and footer choices without changing source chunks.
- [One spelling covers all rivals at a fixed gap](ContainerSpellingDominance.md) proves size, arrival and pressure dominance under every ledger, with exact tie behavior.
- [The exact placement frontier across metadata spellings](ContainerSpellingFrontier.md) compares the optimized plan with every legal directory and final footer encoding.

## Address and continuation semantics for archive selection

- [How dictionary references survive relocation](ContainerPositionTransfer.md) establishes decoder and resolver invariance under strictly increasing address changes.
- [Transporting multipart resources without changing their contents](ContainerResourceTransfer.md) preserves resource and note creation, visibility and the active draft.
- [Whole-execution relocation with residual credit](ContainerRunTransfer.md) preserves successful outputs, resource metadata and refusal under consistent relabeling.
- [Which gaps break a continued decoder](ContainerChannelCuts.md) proves an exact execution equation and explains the role of intervening padding.
- [Directory placement and actual packet semantics](ContainerGapSemantics.md) applies position and continuation proofs to emitted archive bytes.
- [One pointer threshold for all positive insertions](ContainerSourceLimit.md) replaces repeated reference rewrites with a source-wide scalar calculation.
- [Every executable target-preserving placement](ContainerSemanticGaps.md) classifies all structurally eligible gaps with one positional limit and a backwards Boolean scan.
- [The target-preserving execution frontier](ContainerSafeFrontier.md) synthesizes the exact plan against explicit successful reads of arbitrary metadata spellings.
- [Two successful archives with different visible bytes](ContainerAddressAlias.md) proves a stale pointer can resolve to the wrong hidden resource.
- [Checked archive planning and emission](ContainerArchiveSelection.md) packages validated source execution, safe gap selection, exact pressure and reader recovery.

## LZ replay and parsing across token boundaries

- [A common byte program for cross-token replay](WaveByteProgram.md) separates token validation from byte-level dependencies and grouped execution.
- [When one snapshot gather suffices](WaveSymbolicLanes.md) compiles the operations into literals, history addresses and internal lane references.
- [Parallel lane resolution by table doubling](WavePointerDoubling.md) turns any legal short issue into independent gathers using powers of the dependency map.
- [Exact shuffle depth and the sharp width limit](WaveSeparation.md) converts synchronization to a numerical predecessor test with a tight uniform-family solution.
- [Executing a partition across token boundaries](WaveExecution.md) composes arbitrary mixed-depth issues into a checked decoder.
- [Skipping the longest universally resolved prefix](WaveDoublingWork.md) proves an exact shortcut and a matching worst-case lookup count.

## Exact schedule synthesis for mixed LZ waves

- [A monotone lower endpoint for every legal start](WaveLimits.md) reduces the set of legal cuts to one prefix maximum per mode.
- [An exhaustive oracle for weighted issues](WaveOracle.md) enumerates all allowed ordered partitions and checks each piece by descriptor substitution.
- [Moving the last issue to its earliest legal start](WavePrefix.md) eliminates all other final cut positions for nonnegative per-mode prices.
- [Exact weighted scheduling with one start per mode](WaveRecurrence.md) builds minimum-fee schedules with a stored price and a shared traceback per prefix.
- [What a schedule cost must preserve](WaveOrder.md) lifts last-issue pruning to ordered updates and gives a width-dependent counterexample.
- [Exact Pareto recurrence for issue menus](WaveFrontier.md) keeps the incomparable price set with one executable traceback per price.
- [A nondominated schedule that no weighted sum selects](WaveProfiles.md) retains separate total-stage and peak-stage families and derives a peak-stage capacity bound.
- [Bounding the number of retained prices](WaveCapacity.md) constructs a minimum-issue fallback with only the needed final depth.
- [Concentrating a fixed number of stages](WaveStagePotential.md) proves an exact capacity formula over all allocations to a fixed number of issues.
- [Where additional stages stop reducing issue count](WaveStageEnvelope.md) derives strict improvement of the lower bound up to the minimum-issue cutoff.
- [A legal schedule at every useful stage budget](WaveStageWitness.md) constructs unit-distance witnesses matching the analytical issue bound.
- [Three descriptors for a whole unit chain](WaveStageGroups.md) stores the witness with at most two mode changes regardless of length.
- [The exact unit-chain Pareto set without a DP table](WaveStageSpectrum.md) derives every surviving cost and answers constrained queries in constant descriptor space.
- [Exact frontier when depth is a peak](WaveDepthSpectrum.md) solves peak-constrained scheduling on unit chains and bounds it on every admitted trace.
- [Bounded relative predecessor updates](WaveRollingLimits.md) clips each predecessor level to a width-dependent lookback and removes all absolute positions from the update rule.
- [A pair that needs the oldest permitted lookup](WaveRelativeWitness.md) reaches the lag cutoff and changes actual full-width admission.
- [Physical slots for relative lookups](WaveRelativeIndex.md) refines recent-position histories to a bounded circular array whose next write has a precise age.
- [The exact observable alphabet of a cached jump](WaveLagAlphabet.md) proves a minimal independent fixed-width representation for future second-hop queries.
- [Why a smaller alphabet may save no cell bits](WaveDyadicStorage.md) derives an exact closed form for all dyadic-width history payloads.
- [A verified bank of circular jump columns](WaveCompactRings.md) combines different history horizons and fixed-width element types in one update.
- [Updating wave lengths without absolute counters](WaveBoundaryScan.md) expresses every legal start as a bounded relative reach.
- [A resumable boundary engine with bounded state](WaveBoundaryEngine.md) exposes a packet state for all modes and distinguishes memory invariants from valid-input equations.
- [Fusing the relative sweep with schedule reconstruction](WaveScheduleTable.md) reproduces every weighted and Pareto traceback from one pass over the operations.
- [Exact historical request and weighted extension budgets](WaveModeTraffic.md) measures dependency lookup work separately from trying each mode.
- [An exact price window without traceback](WavePriceWindow.md) retains only the latest W prices for a width-W scheduler.
- [Recovering discounts from wrapped prices](WaveNormalizedPrices.md) bounds each difference by the proposed mode fee and verifies wrapping subtraction.
- [A streaming estimator with bounded residue cells](WavePriceCells.md) recovers the exact minimum price without retaining full prefix prices.
- [Skipping redundant price lookups](WaveModePruning.md) selects record reach lengths under fee order before reading the price cache.
- [When the price scan pays for itself](WaveModeScan.md) certifies the filtered residue estimator and measures the value of skipping queries.
- [Pricing token packets without an expanded list](WavePackets.md) fuses validated per-token expansion with the bounded scheduler state.
- [Changing distances without losing schedules](WaveAncestorShortcuts.md) derives a transitive criterion for shortcutting byte dependencies and rejects distance-only ordering.
- [Jumping by bounded multiples of a match distance](WavePeriodicRemap.md) derives the longest safe whole-period shortcut under an additional distance ceiling.
- [Periodic distance replacement preserves every wave plan](WaveShortcutEquivalence.md) combines byte semantics with the full predecessor relation.
- [A width-limited planning alphabet](WaveShortcutIndices.md) establishes a safe equivalence for indices used only by the schedule planner.
- [How much periodic history matters](WaveShortcutLimit.md) derives the smallest planning ceiling per match and a sharp universal allowance.
- [When farther shortcuts preserve the ordering of chains](WaveChainOrder.md) derives a sufficient test for comparing two rewrites of the same program.
- [Periodic jumps preserve ancestor order](WavePeriodicOrder.md) certifies monotonic improvement of available schedules when the ceiling rises.
- [Whole-period choices for individual lanes](WaveRebaseFamily.md) characterizes the full independent family at a hard history limit.
- [One maximal program covers every schedule](WaveRebaseOptimum.md) collapses the full independent lane family to a single schedule language.
- [Joint operand and issue oracle](WaveRebaseOracle.md) tests the single-program reduction against two nested exact enumerators.
- [Searching the history threshold](WaveBudgetSearch.md) locates the least history that can meet a schedule budget.
- [History classes of one match](WaveCeilingClasses.md) identifies every distinct clipped view and each exact interval of equivalent history limits.
- [Minimum history for a whole scheduler view](WaveCeilingIntervals.md) intersects exact token classes and proves a tight logical history bound.
- [Bisection with equal-view intervals](WaveCeilingSearch.md) skips provably equivalent caps and records a counterexample to pointwise probe savings.
- [Walking every distinct history class](WaveHistoryEvents.md) enumerates disjoint classes in order without a table of all candidate caps.
- [A sharp width-only class bound](WaveHistoryBreakpoints.md) shrinks search to at most one useful history position per lane.
- [An isolated match has uniform scheduling capacity](WaveUniformCeiling.md) reduces every legal isolated partition to mode capacities and exhibits a crossing failure.
- [All width classes can change an optimal fee](WaveHistorySpectrum.md) constructs an exact one-mode solution and a strict price family.
- [A probe-free inverse for isolated copies](WaveQuotientPrices.md) uses two integer ceilings to solve the minimum history query directly.
- [Exact ranks and a sharp square-root bound](WaveQuotientRanks.md) counts all distinct fees below a history limit with no scan of the intervening caps.
- [Direct access to a price record](WaveQuotientIndex.md) inverts the rank formula and generates only the surviving pairs in order.
- [The exact isolated history and issue frontier](WaveQuotientFrontier.md) proves the indexed list correct for actual address demand and issue count.
- [Only adjacent frontier equality matters](WaveHistoryFrontier.md) characterizes efficient history and schedule prices by testing membership in the previous antichain.
- [A complete mixed-token history sweep](WaveHistorySweep.md) emits exact Pareto labels for any admissible scheduler metric with decidable price equality.
- [Bounded adjacent price storage](WaveHistorySpace.md) refines the history sweep into a fold retaining only prior prices for comparisons.
- [A weighted query with a width-only probe bound](WaveShortcutPlan.md) combines mandatory distances, useful limits and class skipping under an external history ceiling.
- [An executable minimum-history witness](WaveVerifiedChoice.md) recovers and certifies a least-demand plan with a minimum fee at that demand.
- [Checked history-aware replay](WaveCheckedChoice.md) distinguishes preflight refusal and policy failure and supplies a universal fallback budget.
- [Minimal constant-distance operand runs](WaveShortcutBands.md) compresses a maximal operand stream into an increasing ramp and constant tail.
- [Division-free generation of operand runs](WaveRunGeneration.md) feeds constant-distance runs directly to an arbitrary fold.
- [Run generation fused with the price scan](WaveBandFolding.md) turns full-stream pricing into an exact token fold across packet boundaries.
- [Checked replay with token-only price probes](WaveBandProbes.md) removes expanded operand lists from the search path while preserving the chosen tasks.
- [Counting command work across changing ceilings](WaveProbeTrace.md) derives the exact sequence of price probes and the number of generated runs.
- [One cached dispatch threshold per match](WaveSetupChoice.md) minimizes additive setup cost and preserves arbitrary byte consumers.
- [One uncertain run price for an entire workload](WaveSetupEnvelope.md) reduces the worst regret of an assignment to two endpoint evaluations.
- [Single-traversal pruning with interchangeable witnesses](WavePreorderPruning.md) keeps one witness per efficient equivalence class with a sharp comparison bound.
- [Pareto mixtures of address generators](WaveSetupPareto.md) keeps all efficient endpoint regrets and a concrete per-copy decision for each.
- [Certified minimax setup assignment](WaveSetupRobust.md) selects a least-worst-regret policy and proves pointwise coverage throughout the fee interval.
- [An exponential frontier on copy streams](WaveSetupExplosion.md) realizes binary endpoint penalties with legal distance-four copies.
- [An implicit frontier for complete symmetric weights](WaveSetupBalance.md) represents a potentially exponential frontier by one sum and reconstructs any desired point.
- [Sharp greedy error on incomplete weights](WaveSetupApproximation.md) quantifies incomplete coverage and a family approaching twice optimal regret.
- [Balancing symmetric setup regret](WaveSetupListSchedule.md) combines the compact selector with a tight list-scheduling bound on arbitrary symmetric costs.
- [Task reconstruction directly from tokens](WaveBandWitness.md) feeds the rolling weighted and Pareto solvers directly from generated operands.
- [Bounded issue assembly and retained history](WaveBoundedIssue.md) limits pending operands and retained bytes at every successful prefix.
- [All certified schedules complete the output fold](WaveIssueFold.md) proves exact sink output and retained suffix across arbitrary issue and match boundaries.
- [Exact visible output after every operand](WaveIssuePrefix.md) characterizes both the consumer value and the history at every intermediate point.
- [The exact pending-byte latency bound](WaveIssueLatency.md) characterizes the maximum lag by the longest scheduled issue and proves sharpness.
- [Issue clipping with physical fee recovery](WaveDelayMenu.md) enforces an exact lag limit without assuming width-independent fees.
- [Joint history, fee and observed latency selection](WaveDelaySearch.md) chooses real executable modes under three independent constraints.
- [Checked run replay into an arbitrary consumer](WaveBandExecution.md) connects minimum-demand scheduling and sink latency to token-native execution.

## Direct issue carry and joint parse research

- [A scalar carry for direct cross-token issues](DirectCarry.md) reduces zero-forwarding issue legality to one local comparison per operand.
- [Exact continuation order for direct carries](DirectOrder.md) proves lexicographic dominance and constructs short distinguishing suffixes.
- [Optimal direct packing with an executable witness](DirectGreedy.md) proves optimal issue count across arbitrary literal and copy boundaries.
- [Tied schedules can differ on the next byte](DirectWitness.md) identifies the best ending occupancy and certifies the task witness for every continuation.
- [One transfer for a constant-distance run](DirectJump.md) computes issue count and terminal carry from one quotient and remainder.
- [A whole-copy jump across a live issue](DirectPeriodJump.md) skips the entire periodic ramp without erasing dependencies entering the match.
- [A tight one-copy optimism bound](DirectPeriodEnvelope.md) proves an additive continuation bound for a tempting but inexact uniform estimate.
- [Direct issue pricing in one token pass](DirectTokenJump.md) computes exact issue count and ending carry in one transfer per original token.
- [A direct history query in token time](DirectPolicy.md) solves the unit-fee decision over all independent programs in logarithmically many token passes.
- [A checked direct reader without path tables](DirectReplay.md) combines token-only history selection, greedy task construction and a bounded byte consumer.
- [Two numbers price every incoming occupancy](DirectReverseCarry.md) summarizes a suffix by its closed-start optimum and the exact threshold for saving one issue.
- [A canonical suffix order](DirectReverseOrder.md) reduces a universal comparison at every incoming occupancy to two scalars.
- [When one partial wave saves one charge](DirectResidueShift.md) proves the exact residual test needed by the inverse transfer.
- [One backward transfer for a whole match](DirectReverseJump.md) updates an entire continuation function in constant arithmetic work per copy.
- [Canonical suffix labels for whole parses](DirectReverseTokens.md) makes backward token pricing equivalent to forward replay costs for every incoming state.
- [Constant-time joins of priced token regions](DirectReversePackets.md) prices an interior replacement from a forward carry and a backward summary.

## Exact joint encoder and decoder search

- [Joint encoder labels with coding context](DirectLabels.md) preserves coding and direct-schedule information across alternative legal representations.
- [An independent specification for joint search](DirectObjective.md) defines the exact two-price frontier over token paths, codes, operand programs and legal direct issues.
- [An exact four-way product oracle](DirectOracle.md) enumerates every admitted code, operand and issue choice on every parse before dominance filtering.
- [Eliminating two dimensions of the joint oracle](DirectAssignments.md) reduces each parse and code assignment to a canonical direct continuation before closing prices.
- [Exact label decomposition on a bounded graph](DirectPaths.md) links coding, cap feasibility and continuation prices to independent indexed graph routes.
- [Expanding only surviving successors](DirectExpansion.md) propagates suffix domination through actual coding alternatives on the candidate graph.
- [A certified backward recurrence](DirectRows.md) proves parser-row correctness and bounds the exact range of successor lookups.
- [A shared backward table for joint parsing](DirectTable.md) stores each suffix antichain once and proves exact equivalence to the four-way product at the graph root.
- [Rolling suffix storage for the joint parser](DirectRing.md) refines the backward dynamic program to circular storage with certified slot reuse.
- [The exact row horizon of a candidate graph](DirectGraphHorizon.md) finds the minimum complete age range by inspecting interval endpoints.
- [Restricting the source graph before match search](DirectHistoryGraph.md) pushes the history cap into the match window and the maximum number of candidate visits.
- [One workload from source to Pareto witnesses](DirectPackedSearch.md) packages exact bit and issue search with preset history, window clipping, indexed depth and bounded row storage.
- [Bounds on joint parser rows and witnesses](DirectSearchSpace.md) bounds retained label counts by two independent injective projections.
- [Joint parser output through a bounded sink](DirectParserReplay.md) regenerates direct tasks and checks exact checksum folding from every selected label.
- [Additive coding costs in the joint search](DirectFixedTariff.md) specializes the right-to-left coding contract to any additive nonnegative token charge.
- [Two capacity tests for match substitution](DirectGraphEnvelope.md) compares equal-length distances before combining them with any coding continuations.
- [Two charge levels and clipped occupancy slopes](DirectTransferShape.md) derives the exact shape of a whole-match transfer over incoming occupancies.
- [Two samples decide universal transfer dominance](DirectTwoSamples.md) replaces a sweep over all incoming occupancies by two endpoint queries.
- [Universal dominance and literal obstructions](DirectTransferEquivalence.md) identifies successful matches by suffix profiles and failed substitutions by literal continuations.
- [Every rejection has a legal same-source witness](DirectTransferWitness.md) turns the failure of carry dominance into legal parses with different minimum issue counts.
- [When a coding offer can replace a match](DirectMatchOrder.md) combines universal scheduler dominance and right-to-left coding simulation.
- [Filter matches before suffix lookup](DirectMatchFilter.md) uses a decidable coding test and the exact transfer order to limit edge expansion.
- [Discarding whole match intervals](DirectSpanFilter.md) certifies length ranges using distance price, interval containment and two capacity comparisons.
- [Bounding the work of interval filtering](DirectSpanCost.md) proves nonincreasing expanded edge count and compares filtering with avoided label extensions.
- [A circular parser with certified match filters](DirectFilteredTable.md) integrates reduced edge selectors into the backward search without changing the price frontier.
- [A concrete fixed DEFLATE frontier loss](DirectMatchWitness.md) proves an 11-bit penalty at a two-issue budget when a standalone pruning theorem is applied outside its assumptions.

## DEFLATE and direct execution

- [Fixed DEFLATE with a joint replay objective](DeflateFusedParse.md) specializes shared token and schedule search to actual fixed DEFLATE bit charges, with original, token and span selectors.
- [Exact bit paths for selected DEFLATE blocks](DeflateJointWire.md) binds parser witnesses to independent fixed stream syntax, suffix reads and observed byte output.
- [Optimal bit prices across all fixed-block spellings](DeflateJointBits.md) establishes joint efficiency against independent physical block and scheduling witnesses.
- [Optimal stored-byte and issue frontiers](DeflateJointBytes.md) prunes once more after byte rounding and certifies the minimum across every fixed-stream spelling.
- [The least fixed block under a replay ceiling](DeflateJointBudget.md) returns a minimum-byte fixed block from a supplied issue budget and proves early infeasibility.
- [Gzip and zlib vectors from joint fixed parsing](DeflateJointVectors.md) wraps selected blocks with optional gzip fields or zlib presets and preserves round trips.
- [Bounds on retained fixed-price distances](DeflateJointPruning.md) limits the number of surviving alternatives at one length before consulting suffix rows.
- [Disjoint comparison groups by match length](DeflateJointLengths.md) preserves exact witness order when pruning each length group independently.
- [Exact dominance above a sharp saturation threshold](DeflateJointSaturation.md) reduces direct substitution to clipped distance order and fixed bit charge at sufficient history.
- [A logarithmic bound from the fixed distance alphabet](DeflateJointBandLimit.md) computes extra bits arithmetically and bounds survivors by issue-width classes.
- [One array update per offered distance](DeflateJointBuckets.md) constructs a covering set directly by price and clipped-distance class.
- [Indexing matches by their longest length](DeflateJointEdgeScan.md) stores each available distance once at its activation length.
- [One descending sweep of match lengths](DeflateJointActivation.md) maintains a shared representative array by activating each eligible distance once.
- [A certified descending selector](DeflateJointSelector.md) proves that the activation bank covers every eligible match in the real indexed graph.
- [Work bounds for the length sweep](DeflateJointScanBound.md) counts activations exactly and bounds emission by price slots per length.
- [Remove the remaining boundary overlap](DeflateJointOverlap.md) uses the far-cell fee to discard redundant short-distance keys before emission.
- [Compact emission with unchanged activations](DeflateJointCompact.md) removes overlapping price classes at emission and preserves the complete graph opportunity set.
- [Joint DEFLATE search with a guarded length sweep](DeflateJointBandSearch.md) integrates the active distance bank with an exact unsaturated fallback.

## Joint Zstandard parsing and replay

- [Deferred literal pricing for Zstandard](ZstdJointSplit.md) charges offsets and match lengths immediately while retaining the open literal count.
- [Closing deferred literal counts on whole paths](ZstdJointLiterals.md) reproduces the original FSE quotient tally with a token-native right fold.
- [A token-native exact bit tariff](ZstdJointTariff.md) turns the split sequence state into a deterministic encoder contract for the joint graph.
- [Joint predefined-FSE and issue search](ZstdJointBitSearch.md) combines exact explicit sequence pricing with the shared direct continuation parser.
- [Packing the pending predefined coding key](ZstdJointClasses.md) bounds and packs the unfinished literal context in 21 bits for a single block.
- [Pruning explicit offsets in the predefined profile](ZstdJointOffsets.md) reduces the universal coding test to one scalar offset comparison on equal lengths.
- [Comparing unequal pending literal states](ZstdPendingPrices.md) compares pending tariffs over all possible literal prefixes with an FSE continuation penalty.
- [A safe unequal-key continuation order](ZstdPendingOrder.md) proves that earlier literals and matches preserve the stronger pending comparison.
- [A parser interface for unequal coding states](JointContextDominance.md) admits a position-dependent preorder on viable continuations with explicit simulation obligations.
- [Context simulation in a circular parser](JointContextRing.md) lifts coordinate-dependent coding simulation to exact circular storage and terminal frontiers.
- [Fewer delayed coding states during search](ZstdPendingSearch.md) applies the certified pending comparison while building suffix rows on the restricted match graph.
- [Constant segments of a delayed literal run](ZstdPendingBands.md) bounds a prefix partition by 36 shifted upper limits plus zero.
- [Two sets of shifted endpoints suffice](ZstdPendingIndex.md) replaces a full prefix scan with at most 73 price comparisons.
- [Sharp constant-time ledger decisions](ZstdPendingGuard.md) settles wide charge separations before constructing any index.
- [Which ordered comparisons run during pruning](WavePreferenceTrace.md) extracts a replayable sequence including early returns.
- [Adaptive comparison can lose on early exit](ZstdPendingHybrid.md) limits every call to min(i+1,73) probes and constructs a 36 versus two reversal.
- [Merge shifted limits in one pass](ZstdPendingMerge.md) removes the repeated-zero failure and every other duplicate.
- [A probe bound against early-exiting scans](ZstdPendingEffort.md) proves pointwise non-regression in price probes across all cutoffs.
- [Test the decoder continuation before delayed prices](ZstdPendingSchedule.md) preserves exact witnesses and proves a row aggregate bound, with comparison traces at two widths.
- [A cutoff frontier for each parser workload](ZstdPendingPolicy.md) prices merges separately and covers all cutoffs with 74 samples.
- [How much does a single cutoff lose](ZstdPendingOptimum.md) solves the weighted per-horizon rule exactly on a fixed trace and preserves witnesses.
- [Which bytes must be literals](WaveLiteralSupport.md) derives exact byte support under overlap, with an explicit preset-history failure.
- [An exact literal fee without per-label byte values](ZstdStoredLiterals.md) separates raw payload from a saturating header counter using one source-wide predicate.
- [Why a fee band cannot replace its counter](ZstdHeaderDistinction.md) proves an exact state lower bound even with early additive credits.
- [Only the proposed replacement’s rises matter](ZstdHeaderHorizons.md) certifies at most four probes per fee across any future horizon.
- [Signed worst-case header differences](ZstdHeaderMargins.md) computes the exact surcharge and an attaining prefix in at most four samples.
- [One silent class and the live rises](ZstdHeaderResiduals.md) bounds normalized continuation classes by 1+3h for horizon h and gives a constant-size equality check.
- [The last visible increase is a complete index](ZstdPairedRises.md) recovers a pair of equal rises from one distance and proves exact distinction.
- [Direct indices for all three header meters](ZstdExactKeys.md) uses one optional distance per count and classifies equivalence in both directions.
- [Exact finite-horizon header counts](ZstdExactClasses.md) enumerates all reachable indices and proves state separation under arbitrary early credits.
- [Replace the count after every advance](ZstdResidualTransition.md) updates normalized charges from a canonical representative with no original count.
- [A joint ledger for physical Zstandard sections](ZstdStoredTariff.md) combines deferred sequence pricing with exact closed-pool fees before rounding.
- [From scaled charges to actual section bytes](ZstdStoredPrice.md) proves flooring the fine price recovers exactly the two emitted sections.
- [Exact payload and direct-issue tradeoffs](ZstdStoredSearch.md) projects the fine optimum to bytes for arbitrary complete solvers and supplies a capped-counter baseline.
- [An independent physical product oracle](ZstdStoredOracle.md) enumerates complete token, history and issue choices and measures emitted bytes.
- [Two counters with different horizons](ZstdResidualLedger.md) reduces the available sequence horizon by the minimum match length and charges both headers during each backward step.
- [Search with two minimal header indices](ZstdResidualSolver.md) feeds exact incremental header charges to the joint optimizer and preserves its byte optimum.
- [Transfer explicit-offset filtering](ZstdResidualFilter.md) uses the original span selector while preserving both header indices and all efficient physical prices.
- [A 49-bit residual coding key](ZstdResidualProfile.md) gives a reversible fixed-field baseline with the current position supplied by the row.
- [Row alignment and coding space](ZstdResidualSpace.md) bounds a state-equality Pareto row using both horizon-dependent indices.
- [The largest Cartesian row](ZstdResidualMaximum.md) derives a sharp 47-bit limit for the independent field space.
- [A 47-bit position-specific layout](ZstdResidualRadix.md) joins both exact alphabets and the delayed state using two runtime radices.
- [Correlations in a live coding state](ZstdLayoutFacts.md) links a pending count, sequence status and both header indices to one bounded expansion.
- [Reverse the long distances](ZstdCountFold.md) folds a sequence index into at most 11,307 slots and relates the literal index to pool size.
- [A family of bounded coding regions](ZstdLayoutRegion.md) chooses five special regions and equal-width groups of positive literal distances.
- [A reversible rank in each coding region](ZstdGroupRank.md) assigns consecutive integers to every four-field rectangle, including its slack.
- [Thirty-seven regions inside forty bits](ZstdGroupSpace.md) proves the total volume, arithmetic headroom and disjoint global address ranges.
- [Which uniform partitions fit five bytes](ZstdLayoutCatalog.md) certifies the entire positive width range and a minimum of 36 groups.
- [Recover the omitted coding fields](ZstdDenseEncoding.md) proves that comparing packed addresses suffices for state equality within a row.
- [Read the region by binary lifting](ZstdDenseRead.md) uses a row-independent start table and exactly one predicate test per search bit.
- [Mixed-radix parallel region probes](ZstdParallelAddress.md) proves equivalence with scalar binary lifting and records the exact lane count in each round.
- [How much a complete mask can tell the next round](ZstdAdaptiveCapacity.md) bounds the branch count even with repeated or unordered lane probes.
- [Synthesize lane schedules under three budgets](ZstdProbeSynthesis.md) optimizes capacity for given rounds, lane cap and total comparison work.
- [An upper bound even for adaptive threshold trees](ZstdAdaptiveLower.md) charges only executed probes and lets the complete mask determine the next batch.
- [Exact threshold-query budgets](ZstdAddressOptimum.md) matches the adaptive lower bound by compiling synthesized schedules to decision trees.
- [A reversible five-byte coding state](ZstdPackedPosition.md) combines the dependent-field rank, address search and reconstruction for every legal suffix.
- [Five octets in a fixed internal order](ZstdKeyOctets.md) converts any 40-bit word to five little-endian bytes with both round trips.
- [Contiguous records or five byte columns](ZstdKeyColumns.md) proves equal payload lengths and exact indexed reads for two concrete ByteArray layouts.
- [Reject by byte planes in any complete order](ZstdKeySelect.md) intersects survivor masks without changing the ordered match list.
- [Pricing early exits and lane padding](ZstdKeyEffort.md) equates survivor counts with scalar comparisons and bounds ideal compaction losses.
- [All byte-plane permutations](ZstdKeyOrders.md) provides a proved complete oracle of 120 five-plane schedules.
- [Only first occurrences are needed](ZstdKeyNormalize.md) reduces arbitrary complete lists to the finite oracle with no increase in additive costs.
- [Workload-specific plane frontiers](ZstdKeyFrontier.md) finds all efficient costs for two additive active-length tariffs, even over arbitrarily long complete orders.
- [Most selective first can lose](ZstdKeyGreedy.md) refutes a greedy plane-choice heuristic and proves incomparable read and batch optima.
- [Find actual parser states in byte columns](ZstdPackingStudies.md) proves state-identity lookup on live rows and compares all orders for sampled workloads.
- [A box of incoming price contexts](ZstdPriceContext.md) compares unequal residual states over conservative budgets for literals, matches and the unfinished length.
- [Three maxima in at most 81 samples](ZstdPriceFactors.md) finds independent worst-case literal, sequence and delayed-length differences.
- [The worst independent triple is executable](ZstdPriceMaxima.md) reduces the universal three-parameter test to one signed sum and matching status.
- [Advance a key before evaluating a context](ZstdPriceShift.md) proves the exact continuation fee after a literal or copy deposit.
- [Close one delayed length and open another](ZstdPricePrepend.md) simulates a copy update while retaining the special terminal entropy case.
- [Lift incoming price comparisons through the graph](ZstdPriceDominance.md) derives transition safety from viable suffixes, aligned positions and representable matches.
- [Physical lookup laws inside the circular solver](ZstdContextSolver.md) combines compact prices, predecessor preservation, candidate filtering and actual replay.
- [Pricing the actual parser rows](ZstdContextProfile.md) proves equivalence on restricted candidate graphs and measures additions as well as savings.
- [Admit real Zstandard block offers](ZstdPhysicalBlock.md) transfers every selected expansion to a valid two-section interpretation and a separate block-size check.
- [Removing dependencies can reuse every issue cut](WavePlainIssues.md) bounds a raw or repeated supplied output by any equal-length direct replay.
- [Emit a shrinking payload or a plain block](ZstdPhysicalMenu.md) adds the raw or repeated-byte winner and filters the compressed choices by transmitted size.
- [A physical block frontier with both escapes](ZstdAdmittedFrontier.md) includes all plain partitions and every admitted explicit compressed payload in the price specification.
- [Bounded round trips for the admitted frontier](ZstdFrameSearch.md) wraps a chosen action in a six-byte unknown-size frame and proves full physical price coverage for this envelope.
- [Concatenation and independent frame vectors](ZstdFrameVectors.md) proves series composition and records replayable standard-format byte strings.
- [When a payload reversal survives plain escape](ZstdModelGap.md) links arbitrary legal paths to the older byte-price theorem and derives a seven-byte source constraint.
- [A smaller joint header allowance](ZstdHeaderEnvelope.md) charges simultaneous literal and sequence counts and postpones each loss threshold.
- [A byte allowance at every issue budget](ZstdIssueRegret.md) extends the per-path header bound to any complete variable-bit frontier without increasing output issues.
- [No frame loss through 38 bytes](ZstdFrameRegret.md) translates the pointwise estimate through Pareto pruning and frame headers.
- [Three prices on the first threshold fixture](ZstdEscapeWitness.md) finds a 279-bit parse meeting the simultaneous lower bounds on bytes and issues.
- [The first unavoidable loss is at 39 bytes](ZstdEarliestLoss.md) excludes every bit-optimum tie choice and exhibits the actual shorter frame at equal issue count.
- [Which triples can be a closed prefix](ZstdPrefixShape.md) derives necessary joint constraints on literal, match and trailing literal counts.
- [Every permitted triple has a legal witness](ZstdPrefixWitness.md) proves sufficiency through the block limit on the all-zero source.
- [Compare only feasible incoming shapes](ZstdFeasiblePrices.md) separates a literal-only payment from all contexts still needing another entropy state.
- [Preserve the smaller relation through a copy](ZstdFeasibleSteps.md) proves extension even after deleting the old terminal constraints.
- [Three positive copy-count probes](ZstdCountEvents.md) moves match counts downward without breaking a feasible triple or losing a worse fee difference.
- [Two opposing literal thresholds](ZstdCountCeilings.md) increases the literal count to a competing header boundary or the source limit.
- [A joint basis for feasible price failures](ZstdFeasibleBasis.md) reduces each witness to at most five literal, three copy and 73 delayed-length positions.
- [At most 81 active factor entries](ZstdSharedSamples.md) shares literal, sequence and delayed-length charges across the constrained grid.
- [Project away two context dimensions](ZstdFeasibleMaximum.md) replaces the conditioned product by at most five pairs of maxima.
- [Bound the extra filtering work](ZstdSampleBound.md) distinguishes factor evaluation, eligibility tests and transient list sizes.
- [Collapse the copy projection](ZstdContextLimits.md) reduces each literal candidate to one signed amount with a strict trailing-length limit.
- [A single pass over strict thresholds](ZstdTrailingSweep.md) checks every applicable pair with an ordered merge and one running maximum.
- [Price a sorted sweep and retain the crossover](ZstdOrderedContext.md) bounds the component counts and records losses on short contexts.
- [A sound price for stopping on any row](ZstdSuppliedPrefix.md) completes a suffix with its real source prefix as literal tokens.
- [A new suffix close with identical root prices](ZstdPrepaidMachine.md) substitutes only the terminal operation and preserves every matched machine record.
- [Transport the selector and complete answer](ZstdPrefixSelector.md) reuses filtered offsets and returns the original physical contract after the search.
- [A common order for four comparison algorithms](ZstdPrefixRelaxation.md) tests decoder feasibility first and allows any certified implementation of the constrained rule.
- [Run the feasible order throughout the ring](ZstdPrefixSearch.md) projects the correlated solver back to the direct price oracle and proves equality across methods.
- [Direct wire output from the refined solver](ZstdPrefixFrontiers.md) uses the common provider to recover bounded frame decoding and physical Pareto equality.
- [Choose how to check the prefix](ZstdPrefixPolicy.md) proves dispatch invariance and measures small savings from tighter feasibility on real solver calls.
- [Reverse constraints for Zstandard repeat history](ZstdRepeatRequirement.md) models a suffix by an optional conjunction of three slot equalities.
- [A closed inverse for each repeat operation](ZstdRepeatInverse.md) propagates partial slot requirements backward in constant field work.
- [Exact backward semantics for offset values](ZstdDemandStep.md) links the operation-level inverse to the existing declarative transition and alias set.
- [Two models decide history inclusion](ZstdDemandOrder.md) gives an exact finite inclusion test over an unbounded history domain.
- [Carry both literal statuses backward](ZstdBoundaryPair.md) represents one fixed suffix assignment by a pair of optional slot constraints.

## Finite reverse repeat histories

- [One triple recovers both repeat cases](ZstdBoundaryPacking.md) represents both incoming requirements by a positive case and four possible relations.
- [Remove redundant repeat tags](ZstdCanonicalLinks.md) equates normalized keys exactly with the two accepted history sets.
- [The incremented predecessor need never be stored](ZstdRepeatFields.md) proves a domain-preserving update despite the predecessor distance plus one.
- [A 53-bit canonical requirement](ZstdRepeatRecord.md) reserves zero for contradictions without an additional flag.
- [A forced coordinate for each surviving tag](ZstdBoundarySpace.md) removes relation tags that cannot follow an actual offset operation.
- [Count reverse states in the requested alphabet](ZstdDemandAlphabet.md) constructs a covering list without introducing the incremented predecessor into the alphabet.
- [Every listed domain is different](ZstdDemandDistinct.md) proves exact membership and semantic separation given a distinct distance list.
- [Three copies can generate every eligible record](ZstdCompleteDomains.md) constructs a tagged suffix of at most six tokens and twelve output bytes.
- [The catalog covers exactly the compiler states](ZstdOffsetPreimage.md) matches the cubic upper bound with a constructive inverse and discovers shorter witnesses.
- [Count the constraints produced by a copy](ZstdFieldPotential.md) bounds the number of bound coordinates by the number of copy tokens.
- [When an identity link costs an extra token](ZstdIdentityDebt.md) derives a structural obstruction to adding the last fixed coordinate.
- [Three lower bounds for a required history](ZstdDemandMinimum.md) counts extra tokens and output span in addition to copy requests.
- [Two lower fields without extra literals](ZstdLowerBuilder.md) constructs a fresh requirement using only the coordinates it must bind.
- [Install the last bound field](ZstdLastSubstitution.md) finishes the short seed using one matched distance and retains exactly its normalized tag.
- [A shortest generator for each repeat requirement](ZstdDemandSynthesis.md) chooses the last operation to meet all three lower bounds at once.
- [Exact simultaneous repeat-demand budgets](ZstdShortestDemand.md) turns the attained minima into a capacity criterion for arbitrary budgets.
- [Exactly which records need the fourth token](ZstdDemandCurve.md) counts the deficit at three tokens by choosing the middle slot first.
- [A forward grammar for reverse domains](ZstdOffsetRealization.md) connects the compiled requirement to the original offset semantics over whole paths.
- [At most twenty requirements fit one history](ZstdFixedRepeatCover.md) bounds the compatible candidate set independently of distance alphabet size.
- [Exact fixed-history domain counts](ZstdFixedRepeatMaximum.md) removes redundant swaps and proves a constant range of twelve through twenty matches.
- [Separate token distances and offset values](ZstdRepeatShift.md) proves an exact bridge between tagged token runs and forward offset assignments.

## Zstandard parse and offset assignment products

- [Run the actual retagged sequences](ZstdChoiceGrammar.md) recovers decoded bytes and terminal repeats independently of the original explicit spelling.
- [Price the chosen offset value](ZstdChoiceTally.md) preserves the deferred state while substituting the actual tag into the entropy charge.
- [The actual repeat-aware payload length](ZstdChoiceLedger.md) proves a scaled tariff for legal assignments and validates the new outgoing repeat state.
- [One reverse step for repeat-aware pricing](ZstdChoiceMachine.md) synchronizes the stored repeat constraint, entropy class, outstanding charges and remaining position.
- [Offer all viable offset tags in reverse](ZstdChoiceOffers.md) bounds the choices per token and defers the actual entering history test to block start.
- [Reconstruct every tagged solver witness](ZstdChoiceCorrect.md) separates generated suffix encodings from admissible complete wire paths.
- [Every valid spelling survives the reverse search](ZstdChoiceComplete.md) proves the converse using actual intermediate repeat histories before committing to the block start.
- [Deliver a selected repeat-aware path](ZstdChoiceExecution.md) exposes true section bytes, final repeat history and a direct execution witness.
- [Joint optimality over forward assignments](ZstdChoiceSize.md) rephrases physical search independently of the reverse history representation.
- [An oracle with all four independent choices](ZstdChoiceOracle.md) enumerates legal paths, forward assignments, readdressed byte programs and issue partitions.
- [Search parses and repeat values together](ZstdChoiceSearch.md) uses the weighted joint parser for nondeterministic repeat choices.
- [Bound live rows by the active distance alphabet](ZstdChoiceFrontier.md) combines repeat constraints with sequence states and decoder room.
- [Admit the best physical repeat blocks](ZstdChoiceBlocks.md) cuts off payloads that cannot improve the plain block under the direct schedule model.
- [Lift repeat assignments to standard frames](ZstdChoiceFrames.md) adds the fixed six-byte envelope, transport profile and output credit.
- [Replay concatenated repeat frames](ZstdChoiceVectors.md) checks offset tags and exact bytes against an independent decoder.
- [Embed the explicit-offset frame frontier](ZstdChoiceTradeoffs.md) preserves an explicit parse and its issue schedule inside the larger assignment grammar.

## Sharp bounds and counterexamples for offset pricing

- [A sharp floor for predefined sequence updates](ZstdCommandFloor.md) derives thirteen bits for every additional command and an attaining table cycle.
- [Attain the minimum on real histories](ZstdCommandWitness.md) turns the cost cycle into executable forward commands and a sharp section bound.
- [Invert the sequence lower bound](ZstdCommandBudget.md) uses three constant-time arithmetic tests to reject unattainable command counts.
- [One command cannot save a byte on short blocks](ZstdSingleChoice.md) separates changes to the offset bits from changes to the payload length.
- [No frame frontier change through nine bytes](ZstdEarlyParity.md) proves that repeat aliases cannot change efficient prices on short inputs.
- [Certify the ten-byte repeat witness](ZstdTenBytes.md) identifies the unique optimal parse and reduces its best direct execution to a width parameter.
- [Ten bytes is the first possible repeat frontier change](ZstdSmallestGain.md) gives an exact threshold for every positive width in the modeled grammar.
- [Retain every efficient explicit parse](ZstdAfterSelection.md) preserves all token witnesses sharing any minimum explicit-offset price.
- [Reprice every surviving parse and alias](ZstdRepricedSet.md) compares joint search against an exhaustive second stage with no tie loss.
- [A strict loss even after preserving all ties](ZstdOffsetTradeWitness.md) exhibits a frame point excluded by every efficient explicit parse.
- [Find the cheapest alias across an entire history envelope](ZstdAnchorAlias.md) reduces a local five-history minimum to comparisons on three distances.
- [Bound a complete offset trace](ZstdAnchorPrice.md) passes the local comparison through the varying offset tariff.
- [Recognize exactly when an anchor step is tight](ZstdAnchorTight.md) handles cost ties without assuming the chosen offset value is unique.
- [Certify a globally optimal offset trace in one scan](ZstdAnchorAttainment.md) proves a local obstruction exactly characterizes simultaneous attainment.
- [Count the request lists that certify](ZstdAnchorFrequency.md) derives an exact counting law for the prediction scan.
- [Translate the offset obstruction into token adjacency](ZstdAnchorAdjacency.md) equates exact projected offset pricing with the absence of adjacent equal-distance copies.
- [Separate hypothetical offsets from length pricing](ZstdAnchorWeights.md) proves the cost shift before serialization or history validation.
- [Bound the actual stored payload](ZstdAnchorPayload.md) connects the history relaxation to the original Zstandard writer.
- [Certify byte ties without solving the remaining histories](ZstdAnchorEvidence.md) recovers an exact encoding after some failures of the bit test.
- [Construct a linear prediction deficit](ZstdAnchorRegret.md) shows how independent offset choices can be persistently incompatible.
- [Realize two bytes of slack per request cycle](ZstdAnchorRelaxation.md) lifts the prediction deficit through a valid fixed parse to actual writer output.
- [Complete the byte certificate with a five-state fallback](ZstdAnchorPlanning.md) chooses a size-minimal assignment with unconstrained terminal history.
- [Screen parses by strictly better feasible prices](ZstdAnchorScreen.md) retains every jointly efficient parse even when its explicit price is dominated.
- [Recover the exact frontier after screening](ZstdAnchorCensus.md) proves equivalence to complete joint search and the independent price domain.

## Eliminating equal-distance copy boundaries

- [Account for the missing zero-literal command](ZstdMergeLiteral.md) bounds the net literal-column saving after reserving the prefix penalty.
- [Bound the price of the combined match length](ZstdMergeMatch.md) checks 2,809 band pairs and lifts the result to all legal length sums.
- [Nine net bits of credit at a copy merge](ZstdMergeTransfer.md) combines all three column charges with a reserve for the preceding entropy context.
- [Compose savings across changing entropy states](ZstdMergeSaving.md) reserves the cost of earlier commands while accumulating nine bits per deletion.
- [Preserve merge credit through preceding commands](ZstdMergePrepend.md) converts accumulated bit credit to a guaranteed section byte saving.
- [Attain the nine-bit saving on a legal parse](ZstdMergeSharp.md) exhibits the exact prefix effect and both free-end minima on a common source.
- [Fold adjacent equal-distance copies](ZstdMergeCopies.md) proves expansion preservation with an explicit output-length premise.
- [Preserve the complete decoder plan set](ZstdMergeProgram.md) injects every old rebasing and schedule into the fused representation.
- [Characterize the merge fixed points](ZstdMergeBinding.md) identifies certified offset traces and exact changes in command counts.
- [Transfer entropy savings through the token fold](ZstdMergeGroups.md) handles pending literals and an arbitrary entering anchor.
- [Emit a strictly smaller payload for every obstruction](ZstdMergeCharge.md) converts the predicted saving to a legal offset assignment and wire offer.
- [Count merge comparisons and retained commands](ZstdMergeMeasure.md) accounts for linear local work and preserves a workload with no opportunity to merge.
- [Exclude every obstructed optimum](ZstdMergeFrontier.md) proves equal frontiers using one deterministic trace per normal parse.
- [Coalescing stays inside the bounded match graph](ZstdMergeGrammar.md) carries the price reduction into every search depth and clipped history graph.
- [Enumerate the bounded frontier with deterministic tags](ZstdMergeOracle.md) recovers both schedule and group-offer witnesses without offset branching.
- [Recover selected prices from tokens alone](ZstdMergePlanner.md) separates the planner contract from the deterministic wire writer.
- [Recover the selected terminal repeat state](ZstdMergeEndpoint.md) uses the stronger bit-level objective to identify the actual endpoint.
- [Optimal tags can change bytes while preserving history](ZstdMergeAmbiguity.md) separates equal price, endpoint and byte identity using a short wire witness.
- [Select physical blocks from token-only plans](ZstdMergeBlocks.md) pairs deterministic offsets and direct plans with the least plain block.
- [Emit and verify complete token-only frames](ZstdMergeFrames.md) closes the selected token plans under the standard frame relation and output credit.
- [Verify deterministic frame sequences](ZstdMergeVectors.md) checks repeated history resets and exact output credit across the concatenation.

## A bounded reverse tariff for predefined Zstandard tables

- [Forget older distances in the predicted tariff](ZstdDeferredPrior.md) isolates the anchor effect of zero, one or two distinct earlier distances.
- [Model one unpaid offset charge](ZstdDeferredEntry.md) separates the effects of history, leading literals and command position.
- [Apply the offset effect of a literal run once](ZstdDeferredLiteral.md) proves idempotence of the leading-literal update.
- [Settle or extend one offset on a reverse copy](ZstdDeferredCopy.md) updates one entry without branching on candidate offset assignments.
- [Characterize exactly which offset entries survive](ZstdDeferredRelease.md) proves that unresolved histories only gain known predecessors.
- [Order the unresolved introductions](ZstdDeferredOrder.md) proves the pending list fits in three entries once its order is established.
- [Collect settled charges in one reverse pass](ZstdDeferredLedger.md) fuses retained entries and the sum of all payments.
- [Bound the complete reverse offset scan](ZstdDeferredBound.md) limits a pending offset ledger to three entries at every prefix of the computation.
- [Prove the exact pending-entry work maximum](ZstdDeferredSharp.md) sharpens the linear bound and exhibits three individually observable charges.
- [Close the reverse scan against the forward tariff](ZstdDeferredAccount.md) proves exact payment with arbitrary initial history and pending literal count.
- [Subtract the original offset charge safely](ZstdDeferredTerminal.md) proves each compact transition can finance the offset substitution.
- [Exchange the explicit and predicted charges](ZstdDeferredEquation.md) connects a forward quotient fold and the reverse settlement identity through byte projection.
- [Check three complete price formulations](ZstdDeferredBaseline.md) bounds every valid tag list by a directly recomputed predicted price.
- [Compose the offset ledger with the compact machine](ZstdDeferredPosition.md) preserves the length and header state while substituting a bounded pending list.
- [Settle one pricing record under many entering histories](ZstdDeferredState.md) separates the history-independent reverse record from root settlement.
- [Price a token incrementally without offset branching](ZstdDeferredTariff.md) links the deterministic machine to the predicted charge, emission and direct replay.
- [Run the offset scan on the circular joint parser](ZstdDeferredMachine.md) obtains the entire internal price frontier with one encoding per token path.
- [Rule out every unrealizable fine-price winner](ZstdDeferredPrices.md) proves the optimistic search cannot select an obstructed token path.
- [Recover every normal-parse byte price](ZstdDeferredReduction.md) carries the finer internal comparison through division and final Pareto selection.
- [Match the complete assignment and schedule product](ZstdDeferredAdmission.md) proves Pareto equality with the independent physical grammar at each permitted search depth.
- [Emit complete frames from the deterministic ring search](ZstdDeferredRecovery.md) constructs a certified token-only planner with exact credit behavior.
- [Reuse the reverse table across entering histories](ZstdDeferredPlanner.md) separates root settlement from a single history-independent build.
- [Emit frames after shared table preparation](ZstdDeferredWire.md) extends shared settlement to ordered token witnesses and block choices.
- [Separate local tag tests from whole-search work](ZstdDeferredCost.md) counts deterministic and branching proposals, retained rows and comparison bounds.
- [A quadratic lower bound from surviving labels](WaveFrontierOutputCost.md) derives a comparison floor for the earlier list frontier and records a scaling problem.

## Sparse order-preserving frontier selection

- [Partition preference tests by a compatible key](WavePreferenceKey.md) preserves the affected bucket and leaves every unrelated bucket unchanged.
- [Tag input occurrences without changing the order](WavePreferenceTicket.md) keeps each source ordinal outside the preference relation.
- [Project a complete frontier onto any bucket](WavePreferenceSlice.md) establishes order preservation and exact bucket membership.
- [Build sparse local frontiers](WavePreferenceTable.md) constructs only occupied buckets and proves each lookup returns its specified survivors.
- [Reconstruct the exact global order](WavePreferenceRestore.md) identifies survivors by ordinal without comparing token payloads.
- [Make sparse selection interchangeable with the list scan](WavePreferenceSelect.md) permits arbitrary compatible codes, moduli and length cutoffs.
- [Bound preference calls under sparse routing](WavePreferenceGrouping.md) counts full comparisons independently of table and restoration costs.
- [Bound calls and reconstruction by bucket occupancy](WavePreferenceGroups.md) exhibits the effect of collisions on two different operations.
- [Group every row of the joint parser](WaveGroupedStep.md) preserves the full table under state-dependent hashing.
- [Preserve the circular solver with sparse selection](WaveGroupedRing.md) keeps the original slot allocation, row order and final answer.
- [Route Zstandard candidates by state projections](ZstdGroupedCode.md) contrasts header, offset and combined keys under the same parser recurrence.
- [Use sparse selection in the deterministic frame planner](ZstdGroupedPlanner.md) transfers the ring proof to actual Zstandard frames and exact replay.
- [Certify a per-proposal overhead threshold](ZstdGroupedStudy.md) gives an integer break-even condition under two independent comparison weights.
- [Measure sparse comparisons across the complete search](ZstdGroupedStress.md) retains the large rows as a stress case with per-workload overhead certificates.

## Lossless and price-preserving state representations

- [Describe the pending ledger with three targets and five flags](ZstdDeferredBank.md) removes repeated prior fields while retaining the order of known distances.
- [Update the compact pattern directly](ZstdDeferredTransition.md) matches every carried record of the full pending-list update.
- [Recover every reached ledger from its pattern](ZstdDeferredFold.md) lifts compact updates through the entire reverse fold.
- [Synthesize a short witness for every pattern](ZstdDeferredWitness.md) realizes all flag combinations and orientations in the reverse fold.
- [Embed compact witnesses in legal byte histories](ZstdDeferredAlphabet.md) bounds the suffix at nineteen output bytes and separates the single-block condition.
- [Reserve zero for unused distance slots](ZstdDeferredKey.md) bounds the packed fields by the active search allowance.
- [Pack the offset ledger into one bounded integer](ZstdDeferredPack.md) uses three distance digits and five independent flags.
- [Verify a canonical seven-byte offset record](ZstdDeferredWidth.md) checks every reachable internal cache entry at the full block window.
- [Recover every viable pending state from 56 bits](ZstdDeferredProjection.md) proves an equality test for live states under a common search allowance.
- [Enumerate the exact compact ledger language](ZstdDeferredCatalog.md) checks membership by distinct target selection and available flags.
- [Derive the capacity by distance count](ZstdDeferredCount.md) counts every flag and ordered selection without allocating the large catalog.
- [Certify distinct compact entries](ZstdDeferredUnique.md) proves disjointness of ordered distance and flag combinations.
- [Prove 56 bits necessary and sufficient](ZstdDeferredMinimum.md) establishes a lossless fixed-width threshold for recoverable pending lists.
- [Bound a live frontier by the exact pattern catalog](ZstdDeferredRows.md) separates the complete state count from the sparsity of individual search positions.
- [Isolate the price-sensitive orientation case](ZstdPriceOrientation.md) permits a smaller state when only future charges are observed.
- [Normalize the third price and pay forced shifts](ZstdPriceQuotient.md) drops the third literal and orientation flags from the remaining cost problem.
- [Isolate the terminal exception interval](ZstdPriceTerminal.md) moves a five-bit update outside ordinary pending charges whenever possible.
- [Combine two charge-preserving reductions](ZstdPriceNormal.md) canonicalizes the remaining price observation, including paid terms.
- [Recover reduced patterns from three flags](ZstdPricePattern.md) proves the remaining three distances and three flags suffice after price settlement.
- [Pack the price observation in 54 bits](ZstdPricePacked.md) reconstructs the reduced price state, with already paid cost accounted separately.
- [Preserve deferred prices at every token transition](ZstdPriceSimulation.md) makes settlement part of the reverse recurrence.
- [Compose reduced records over complete paths](ZstdPriceReverse.md) establishes an invariant against all incoming histories and literal counts.
- [Close the smaller machine at an identical scaled price](ZstdPriceMachine.md) retains complete charge equality while permitting different intermediate totals.
- [Transfer the complete internal price frontier](ZstdPriceAnswer.md) permits changes of representative while preserving minimum costs.
- [Certify reduced planning against the complete oracle](ZstdPricePlanner.md) projects price-only states back to legal token and frame choices.
- [Route reduced states through the grouped circular table](ZstdPriceSelection.md) combines stable buckets and history-price reduction.
- [Measure the price reduction on growing search rows](ZstdPriceStress.md) reports per-workload counts and the exact margin for additional normalization costs.
- [Select an exact offset planner per workload](ZstdPriceFrames.md) provides an implementation handoff for the deterministic price machines and their common frame contract.

## Learned DEFLATE prices and direct replay

- [Price active DEFLATE distances by transmitted bits](DeflateLearnedCharge.md) includes the learned width and the distance band's extra field.
- [Spend the low-price Kraft budget](DeflateDistanceCapacity.md) exploits the first four zero-extra distance symbols.
- [Find a missing learned distance price](DeflateDistanceHole.md) rules out any tree supporting charges one through six at once.
- [Index every supported learned distance cost](DeflateDistanceOrdinal.md) uses a guaranteed gap to reduce the address range to 27 ordered slots.
- [Bound the learned price alphabet by 27](DeflateDistanceMaximum.md) establishes a ceiling for distinct distance charges in arbitrary fitting books.
- [Fill every learned price slot in a complete tree](DeflateDistanceWitness.md) turns the 27-price bound into a sharp theorem with a transmitted header.
- [Emit a supplied dynamic book and supported path](DeflateLearnedBlock.md) separates transmission, training and path selection.
- [Use every distance price in a legal dynamic block](DeflateDistanceHistory.md) supplies both byte history and the full transmitted codebooks.
- [Cross-check the complete learned tree in both wrappers](DeflateDistanceVectors.md) lifts supported dynamic paths to gzip members and zlib streams with optional history.
- [Reproduce the extreme distance tree search](DeflateDistanceSearch.md) keeps the finite synthesis procedure and records its restrictions.

## Joint parsing under learned DEFLATE prices

- [Price a dynamic block with a fixed learned book](DeflateLearnedTariff.md) gives a source-wide cutoff for unrepresentable parses.
- [Recover the supported joint frontier](DeflateLearnedSupport.md) connects a final price cutoff with an independent parse oracle.
- [Restrict offers before encoding a path](LZRestrictedTariff.md) preserves arbitrary coding states and tag witnesses.
- [Decide support with one bounded charge](DeflateLearnedLocal.md) compares a local sentinel against direct symbol occupancy.
- [Prove early and late support tests equivalent on prices](DeflateLearnedEarly.md) characterizes empty and realizable learned frontiers.
- [Move a downward-closed test across pruning](LZDownwardSelection.md) keeps ordered witnesses even when several tied entries exist.
- [Bound the cost of pruning a filtered list](LZDownwardComparisons.md) counts both directions of the short-circuit preference test.
- [Commute token guards with proposal generation](LZPriceGate.md) preserves the enumeration order of edges, suffixes and coding options.
- [Lift local filtering through a dependent table](LZGatedTable.md) states a certificate on reachable rows only.
- [Certify the support cutoff at every suffix](DeflateLearnedThreshold.md) separates dictionary length from the bytes charged to a block.
- [Preserve exact witness order at block closure](DeflateLearnedStability.md) proves ordered equality across the late and early solvers.
- [Check edge eligibility before visiting suffix rows](LZGuardedEdges.md) removes failed edges before the suffix walk.
- [Select matches only among supported edges](LZGuardedSelector.md) removes an unnecessary coverage obligation for silent edges.
- [Run conditional edge selection in a suffix ring](LZGuardedRing.md) distinguishes list equality from efficient price equality.
- [Separate support checks from suffix visits](DeflateLearnedWork.md) bounds three work measures and records the price of extra checks.
- [Find the break-even support cost](DeflateLearnedBreakEven.md) bounds the extra lookup charge for each workload separately.
- [Encode eligibility in the price itself](DeflateLearnedQuote.md) separates missing fields from positive charges in a 2,454-bit layout.
- [Read three packed arrays in 307 bytes](DeflateLearnedPacked.md) proves unaligned extraction of learned prices.
- [Pack precharged symbols in 165 bytes](DeflateLearnedSymbols.md) shares an unaligned boundary across both copy fields.
- [Recover prices from 158 bytes of widths](DeflateLearnedNibbles.md) proves single-byte access to each canonical width.
- [Choose a price layout by workload](DeflateLearnedLayouts.md) derives an exact four-coordinate frontier for three readers.
- [Hoist each supported fee out of the suffix walk](DeflateLearnedFused.md) unifies testing and pricing for all three readers.
- [Execute the learned parser with captured prices](DeflateLearnedRing.md) proves ordered equality for packed layouts at every ring step.
- [Test suffix occupancy before probing a fee](DeflateLearnedProbes.md) separates price requests, row pointers and label visits.
- [Track relative suffix occupancy in a rolling bitmap](LZSuffixBitmap.md) stores a single bit per history position.
- [Bound live suffix metadata by 258 bits](DeflateLearnedBitmap.md) uses the graph horizon to justify every one-based age.
- [Stop at an absorbing empty suffix ring](DeflateLearnedEmpty.md) gives a failure certificate for early return.
- [Decide possible token sizes from two alphabets](DeflateLearnedEnabled.md) uses the starts of the thirty distance bands to avoid a complete scan.
- [Prove a least uniform radius for supported sizes](DeflateLearnedHorizon.md) bounds the suffix age before consulting source matches.
- [Intersect length support with live suffixes](DeflateLearnedMask.md) avoids probing rows that cannot receive a proposal.
- [Bypass expansion on a failed intersection](DeflateLearnedExpiry.md) moves the mask test before candidate enumeration.
- [Relate a shortened ring to the complete suffix trace](DeflateLearnedTerminal.md) retains every relevant age while discarding inactive positions.
- [Stop at the first empty learned horizon](DeflateLearnedBound.md) combines book-specific retention, row skipping and early failure.
- [Test a whole interval of suffix ages](LZCoverMasks.md) distinguishes a one-row exclusion from a safe multirow jump.
- [Build reusable skip masks by doubling](LZMaskLadder.md) uses one extra shift and OR per level.
- [Choose the largest safe power-of-two jump](LZDyadicJump.md) proves a factor-two bound for a first-hit policy.
- [Recover the longest certified gap](LZExactJump.md) adds the accepted powers in descending order.
- [Leave stale entries behind inactive bits](LZStampedRows.md) ties circular addressing to an absolute row counter.
- [Advance a sparse ring without writing blanks](LZBlankRanges.md) replaces repeated empty updates by one clipped shift.
- [Prove mixed sparse history updates](LZSparseHistory.md) covers arbitrary alternation of real rows and certified blank ranges.
- [Skip real parser rows without touching stale witnesses](DeflateLearnedSkipping.md) transfers interval certificates to the full ordered reference trace.
- [Cut off obvious cases before searching the ladder](LZJumpPolicy.md) offers a verified interface for selecting any safe interval.
- [Protect the terminal row and certify final gaps](DeflateLearnedLast.md) settles skipping at both ends of the backward search.
- [Account for every backward search position](DeflateLearnedWalk.md) bounds calls, jumps and ordinary rows with a single invariant.
- [Close twelve sparse parser variants against the baseline](DeflateLearnedSweep.md) certifies every table and schedule combination to the ordered solution list.

## Optimal shared suffix checks

- [Characterize what a suffix gate must observe](LZProbeCertificates.md) identifies exactly which facts determine all active edges.
- [Price the least evidence in hindsight](LZProbeMinimum.md) gives a closed-form optimum over all valid certificates.
- [Bound the cost of choosing the first test](LZProbeRegret.md) separates maximum extra work from its total over a workload.
- [Derive causal query paths from decision trees](LZProbeTranscript.md) makes the lower bound apply to arbitrary adaptive deterministic probes.
- [Find the last new question](LZProbeLast.md) retains a lower-bound witness under arbitrary repeated probes.
- [Force the cost of one wrong first decision](LZProbeAdversary.md) needs only a single true input bit to witness the lower bound.
- [Realize both baseline orders as decision trees](LZProbeStrategies.md) certifies outputs and observation paths separately.
- [Prove exact minimax regret for shared occupancy](LZProbeMinimax.md) balances one shared probe against n individual tests.
- [Synthesize decisions from finite truth tables](LZProbeTrees.md) stops only when all remaining outputs agree.
- [Enumerate every probe assignment once](LZProbeCube.md) prevents accidental frequency bias in aggregate scores.
- [Remove arbitrary repeated and redundant observations](LZProbeCoverage.md) preserves or reduces the inspected set on every assignment at once.
- [Bound every synthesized path and all its prices](LZProbeSavings.md) makes no-repeat coverage a cost guarantee.
- [Optimize peak and aggregate probe regret together](LZProbeTrade.md) retains separate efficient trees for each empirical workload.
- [Find the best aggregate price at the minimax peak](LZProbeOptimal.md) proves exact efficient membership for all deterministic competitors.
- [Check occupancy at the first positive fee](LZProbeScan.md) stops a fee pass early when no suffix is available.
- [Reduce adaptive probing to the all-false path](LZProbeInclusion.md) proves that one of two simple strategies uses only keys inspected by the original tree.
- [Prove that two forms suffice for deterministic gates](LZProbeNormal.md) reduces arbitrary adaptive decisions to one header strategy or a fee permutation.
- [Enumerate exactly the allowed fee orders](LZProbePermute.md) chooses one next edge and removes it from the remainder.
- [Count the factorial search without duplicates](LZProbeFactorial.md) quantifies the remaining obstacle after decision-tree elimination.
- [Synthesize from one occupancy test and all scan orders](LZProbeMenu.md) turns the structural reduction into an executable exact optimization.
- [Equate the reduced and full probe frontiers](LZProbeReduced.md) bounds preference comparisons independently of scoring.
- [Recover the exact prefix through first success](LZProbePrefix.md) separates the position-dependent part of a fee scan.
- [Compute prices from the first successful position](LZProbePrefixCost.md) proves the three exact costs of a permuted scan.
- [Identify which inputs influence edge order](LZProbePenalty.md) isolates a fixed premium and a first-success penalty.
- [Project a workload onto its order-sensitive samples](LZProbeWorkloads.md) preserves both cost dimensions under nonnegative prices.
- [Prepend a probe to a ranked suffix](LZProbeTransfer.md) updates the peak and sum using only unresolved samples.
- [Merge efficient suffix orders exactly](LZProbeRankStep.md) proves one Pareto step for the remaining-key recurrence.
- [Bound the recursive rank frontier](LZProbeRankRecursion.md) keeps a witness for each efficient peak without a fixed winner.
- [Recover pending samples from the remaining keys](LZProbeRemainder.md) removes prefix order from the state definition.
- [Enumerate unique remaining sets](LZProbeSubsets.md) uses canonical subsequences to avoid permutations of subproblem keys.
- [Tabulate by the number of remaining edges](LZProbeTabulation.md) reuses only the preceding layer of answer lists.
- [Count subproblem transitions independently of lookup](LZProbeCellCount.md) proves n×2^(n−1) child lookups for positive n.
- [Order dependencies by clearing one bit](LZProbeAddress.md) assigns a direct increasing table order to every subset.
- [Build a direct array of rank frontiers](LZProbeArray.md) uses one array address per child lookup.
- [Transfer transition counts to direct addresses](LZProbePopulations.md) matches numeric and list-based subset populations.
- [Bound the work of direct subset merging](LZProbeOperations.md) separates computed rows, candidate generation and stored answers.
- [Convert rank frontiers back into exact policies](LZProbeExecution.md) lifts retained scan orders and includes the shared-first alternative.
- [Recover every efficient query price by subset search](LZProbeDispatch.md) links the executable direct table to arbitrary deterministic trees.
- [Interpret Boolean probe plans on real proposals](DeflateLearnedCensus.md) instantiates shared occupancy at a common physical length.
- [Bound execution even on unseen query vectors](LZProbeDepth.md) proves no repetitions for the direct solver's witnesses.
- [Deploy certified strategies on groups of six edges](DeflateLearnedPolicy.md) ties training objectives to real proposals while preserving every witnessed choice.
- [Factor scheduling choices by shared coding fee](DeflateLearnedRepeatFees.md) preserves the physical distance while identifying shared price keys.
- [Reuse one cached price for all copies in a band](DeflateLearnedFeeIndex.md) lifts a shared price table to the ordered candidate list.
- [Fan out decisions from distinct fees to physical edges](DeflateLearnedBandPolicy.md) checks the shared suffix once at the price-key level.

## Physical learned-block optimization and rounding

- [Relate learned witnesses to actual block syntax](DeflateLearnedSpelling.md) separates the stored byte count from the sequence of consumed bits.
- [Price all supported block and execution pairs](DeflateLearnedProduct.md) uses actual code lengths and independent legal issue partitions.
- [Verify a Cartesian oracle for learned prices](DeflateLearnedWitness.md) combines independent source enumeration and legal schedule enumeration.
- [Recover the physical byte frontier after rounding](DeflateLearnedBytes.md) establishes a second pruning step after final byte alignment.
- [Exhibit a four-byte rounding loss](DeflateLearnedRounding.md) certifies an actual transmitted header, two streams and a complete product.
- [Prove a sharp minimum of four combined bytes](DeflateLearnedMinimal.md) rules out any such displacement on shorter unseeded input.
- [Reach the three-byte minimum with a preset](DeflateLearnedSeeded.md) exposes the interaction between history allowance and rounding.
- [Bound the loss in direct issues](DeflateLearnedIssueGap.md) derives a count ceiling at fixed output length and width.
- [Attain the full seven-bit difference](DeflateLearnedSeven.md) shows how header alignment can erase the maximum possible bit saving.
- [Decide exactly when rounding displaces a winner](DeflateLearnedByteChoices.md) identifies strictly shorter schedules inside the same byte bucket.

## Sharp equal-byte schedules for overlapping copies

- [Construct an eight-price run family](DeflateLearnedRunHeader.md) fixes two legal headers to align the entire trade-off within one byte.
- [Classify every legal run parse by copy count](DeflateLearnedRunWeight.md) proves exact bit accounting without a giant product enumeration.
- [Charge each ten-byte direct dependency chain](DeflateLearnedRunIssues.md) obtains a lower bound on all physical schedules at each bit price.
- [Determine the wide-issue cost from the first token](DeflateLearnedRunPlacement.md) isolates the one-issue difference between two placements.
- [Attain every cost with a legal direct program](DeflateLearnedRunOptima.md) closes the lower bound by constructing actual schedules and compressed bytes.
- [Recover eight bit prices and the stored-size frontier](DeflateLearnedRunFront.md) separates physical token choices from the exact prices they realize.
- [Prove an eight-point capacity per byte count](DeflateLearnedRunBuckets.md) makes the maximum rounding collapse independent of the codec.
- [Attain maximum issue loss at fixed output size](DeflateLearnedRunSharp.md) joins the shortest bit cost, largest padding difference and maximum direct issue spread.
- [Account for unusable lanes inside a dependency chain](DeflateLearnedRunLanes.md) explains the strict width penalty of a distance-one copy.
- [Combine seed and lane lower bounds](DeflateLearnedRunFloor.md) gives the least integer satisfying both independent scheduling constraints.
- [Fill partial issues between successive copies](DeflateLearnedRunSpread.md) places remaining literals while retaining the exact same copy count.
- [Construct valid interleaved streams](DeflateLearnedRunSequence.md) supplies an executable spelling for each point and width.
- [Meet the exact issue floor at any positive width](DeflateLearnedRunMinimum.md) joins the interleaving formula to an independent physical lower bound.
- [Bound the extra issue cost of saving one bit](DeflateLearnedRunGrowth.md) proves a sharp interval for every adjacent copy count.
- [Classify the complete run frontier at all widths](DeflateLearnedRunAllWidths.md) proves the scalar exception and the exact eight-price regime.
- [Attain the issue-gap ceiling for every nonscalar width](DeflateLearnedRunAllGaps.md) shows how a seven-bit saving can require the maximum additional work.
- [Decide bit, byte and issue caps without search](DeflateLearnedRunBudget.md) turns the characterized frontier into direct integer tests.
- [Replay sharp equal-byte examples through wrappers](DeflateLearnedVectors.md) connects seeded streams to zlib and fresh ones to gzip and zlib.

## Sharp bounds and parallel selection under learned distance prices

- [Derive exact replacement for two supported distances](DeflateLearnedReplace.md) combines the trained price and the incoming lane capacity.
- [Exhibit a false replacement below saturation](DeflateLearnedUnsaturated.md) shows how removing two valid copies loses an attainable byte and issue price.
- [Disprove nearest-only matching beyond the width](DeflateLearnedPriceDip.md) isolates a strict byte penalty even with a saturated history.
- [Bound every independent distance set by 27](DeflateLearnedOrder.md) uses the canonical alphabet restriction on real supported prices.
- [Assign comparable matches to a width-sensitive key](DeflateLearnedAntichain.md) constructs a bounded representative array without assuming monotone learned prices.
- [Count the active near-band starts](DeflateLearnedStarts.md) certifies each constant-width regime using exact table endpoints.
- [Attain the exact width envelope](DeflateLearnedEnvelope.md) meets the short-key bound with a far match at distance 24,576.
- [Find the first width needing 27 slots](DeflateLearnedTransitions.md) proves a sharp saturation threshold at 8,194.
- [Force each selected fee in every valid cover](DeflateLearnedForced.md) allows arbitrary substitute distances inside the constructed match set.
- [Realize the sharp set at one history position](DeflateLearnedGeometry.md) constructs a dictionary with a provable interval of legal references.
- [Force the lower bound in the indexed parser](DeflateLearnedProfiles.md) quantifies over every valid selector for the restricted tariff.

## Learned distance tables and bidirectional scans

- [Test dominance from a single direction](DeflateSkylineOrder.md) replaces pairwise two-coordinate checks with directional exclusions.
- [Keep one covering representative per compact key](DeflateSkylineBank.md) gives a bounded incremental table for a fixed length.
- [Compact occupied slots in increasing key order](DeflateSkylineSorted.md) prepares an ordered intermediate list for exact pruning.
- [Combine fee minima and lane maxima](DeflateSkylineAlgebra.md) builds an associative summary for directional elimination.
- [Carry lane and price extrema in opposite directions](DeflateSkylineScan.md) filters the occupied list with one forward and one backward dependency.
- [Prove the directional tests keep exactly the winners](DeflateSkylineFilter.md) gives an independent specification for the compacted list.
- [Recover the full learned distance frontier](DeflateSkylineFrontier.md) composes per-key coverage with exact survivor selection.
- [Pass boundaries through independent scan segments](DeflateSkylineSplit.md) verifies the parallel composition rule with padded leaves.
- [Verify a five-level parallel selector](DeflateSkylineNetwork.md) covers up to 32 padded positions and preserves scalar output exactly.
- [Count the work and depth of the padded network](DeflateSkylineCost.md) bounds the uniform scan in an abstract comparison model.
- [Activate each span at its longest match](DeflateSkylineCalendar.md) reuses a single distance table on the way down through lengths.
- [Characterize calendar tokens in the graph](DeflateSkylineGraph.md) retains supported literals and precisely the selected distances per length.
- [Prove support and replacement coverage for every edge](DeflateSkylinePicker.md) discharges the two obligations of a guarded joint selector.
- [Dispatch safely across the history threshold](DeflateSkylineSolver.md) integrates learned match reduction with exact spelling and issue prices.
- [Realize the minimal per-length capacity in the actual solver](DeflateSkylineMaximum.md) closes the upper and lower bounds on the same graph interface.
- [Detect exact invalidation at the written slot](DeflateSkylineChanges.md) checks the old and new values only at the addressed key.
- [Bound refreshes by actual slot changes](DeflateSkylineCache.md) stores an optional ordered frontier with a credit invariant.
- [Refresh on demand across match lengths](DeflateSkylineRefresh.md) preserves the full activation state and ordered token output.
- [Bound scans by the smaller of spans and supported lengths](DeflateSkylineRefreshCost.md) gives separate bounds for refresh, update and token counts.
- [Reuse frontier scans in a complete joint parse](DeflateSkylineCachedSolver.md) preserves ordered solutions across both scalar and tree readouts.
- [Verify cached pricing against the full wire and schedule product](DeflateSkylinePhysical.md) closes both objectives and the replay contract through the optimized path.

## Coupled header and payload optimization

- [What a width command can buy](DeflateCommandLimits.md) bounds slots and costs before choosing either data tree.
- [The cost of crossing two marked widths](DeflateMarkedWidths.md) derives a 19-bit floor for the width program.
- [Two unit leaves exhaust a tree](DeflateTwoLeaves.md) uses a three-index Kraft proof with arbitrary depth.
- [Every single-literal dynamic block costs at least 92 bits](DeflateCoupledFloor.md) includes header and payload prices in the same inequality.
- [Reconstruct a payload-optimal literal book](DeflatePairShape.md) fixes every width even when HLIT is extended.
- [Isolate the two positive width commands](DeflatePairSplit.md) factors separated marks and retains the entire suffix.
- [Charge the two zero strings separately](DeflatePairCapacity.md) locates the exact 16-bit boundary.
- [Two zeros require two direct zero commands](DeflateDirectZeros.md) rules out repetition shortcuts for a residual of length two.
- [Lower bounds for a two-bit body](DeflatePairMetadata.md) proves the 92-bit position restriction and a stronger obstruction at 253.
- [A six-bit body beats every two-bit body](DeflateCoupledWitness.md) certifies a strict five-bit improvement that crosses a byte boundary.
- [Construct all shortest one-byte headers](DeflateShortHeaders.md) supplies 24 complete scripts attaining the candidate boundary.
- [Classify the 92-bit optimum](DeflateShortestPositions.md) proves necessity and attainability at exactly 24 byte values.
- [An exact second price near the last literal](DeflateLateLiterals.md) locates six more bit optima and a 15-value byte optimum.
- [Preserve the one-byte gap through wrappers](DeflateShortDecoding.md) tracks exact suffixes and member overhead.
- [Replay 47 boundary blocks in three formats](DeflateShortVectors.md) exports the exact raw and wrapped spellings.

## The twelve-byte boundary

- [Account for the short zero counter](DeflateDetailedCensus.md) keeps the three extra bits of command 17 in the capacity proof.
- [Optimize the four relaxed prices exactly](DeflateRefinedRent.md) compares a balanced tree with all four possible shallow leaves.
- [Four budgets leave two long zero commands](DeflateCapacityCases.md) bounds non-long slots and distinguishes two exceptional cases.
- [Locate long zero runs without replaying every slot](DeflateGapGeometry.md) charges disjoint gaps around two marked positive entries.
- [Reserve the distance suffix before placing a literal](DeflateMarkedZone.md) reduces non-long capacity through index 256 to sixteen.
- [One positive seed forces one contiguous segment](DeflateSingleSegment.md) derives shape from command semantics and previous width.
- [Bound a uniform literal segment by sixteen](DeflateUniformSupport.md) combines the single-seed argument with full Kraft mass.
- [Map physical headers to four budgets](DeflateHeightBands.md) derives the leaf lower bounds and price ceilings from the wire.
- [Exclude 176 literal values and cap every short book](DeflateBudgetBand.md) establishes a lower bound independent of which headers an encoder tries.
- [Place fifteen equal-width literals and one end marker](DeflateSparseCatalogue.md) uses five sparse headers to realize 65 early and middle positions.
- [Exactly eighty bytes admit a twelve-byte spelling](DeflateReachableBytes.md) proves both directions over arbitrary complete dynamic headers.
- [Four code-length tables cover every pair of unit leaves](DeflateUniversalPairs.md) routes by gap length and active repeat code.
- [Bound every payload-optimal fallback by 100 bits](DeflatePairCosts.md) tabulates the exact costs of the four-table construction.
- [A byte-optimal dynamic encoder with at most three excess bits](DeflateByteOptimum.md) attains the exact stored length on every one-byte input.
- [Export 256 byte optima with exact wrapper costs](DeflateByteVectors.md) checks suffix preservation and common-wrapper comparisons.

## Header storage versus reach

- [At most fifteen qualifying bytes per header](DeflateMenuCapacity.md) bounds the union of an arbitrary list of dynamic books.
- [Six headers are necessary and sufficient](DeflateMinimumMenu.md) turns an exact position count into a dictionary-size lower bound.
- [Optimal coverage at every header budget](DeflateMenuAssignment.md) attains min(80,15n) with prefixes of a single list.

## Aligned four-bit DEFLATE

- [Fifteen-symbol alphabets with a compact spelling](DeflateCompactWindows.md) connects the coverage frontier to reusable windows over consecutive values.
- [Byte-align the payload with five code-length tables](DeflateNibblePalette.md) chooses legal metadata lengths to control the bit phase.
- [Certify all 242 aligned headers](DeflateNibbleHeader.md) checks the width vectors separately from the header length.
- [Verify the complete width-four data books](DeflateNibbleBooks.md) proves precisely which literal indices are live.
- [Canonical codes by subtraction](DeflateNibbleWord.md) replaces the codebook lookup with an exact relative index.
- [Reverse each four-bit code before combining a pair](DeflateNibblePack.md) proves a bijection for all sixteen codes in each position.
- [Group arbitrary independent symbol pairs](DeflateNibbleLanes.md) proves scalar and abstract lane equivalence with an explicit terminal path.
- [Emit aligned pairs without a general bit writer](DeflateNibbleBody.md) proves byte-for-byte equality on every admitted source.
- [Prove exact stream behavior around the output limit](DeflateNibbleBlock.md) handles extra input and one-byte optimality.

## Header synthesis and exact dispatch

- [Factor common whole-byte metadata](DeflateNibbleCache.md) cuts the packed header data from 3,030 to 1,439 bytes.
- [Find arithmetic progressions in header tails](DeflateNibbleDelta.md) replaces 232 individual payload constants by seven families and retains ten exceptions.
- [Prove affine synthesis against the actual lead bits](DeflateNibbleAffine.md) establishes equality for all 242 dynamic headers.
- [Read every lead from a 163-byte image](DeflateNibbleSeeds.md) includes constants and range descriptors in the storage model.
- [Search fixed probes over the first eleven bytes](DeflateNibbleInverse.md) identifies three adjacent positions sufficient for classification.
- [Invert the three-byte projection](DeflateNibbleClass.md) derives the origin directly from bytes 7, 8 and 9.
- [Three forced positions for a fixed classifier](DeflateNibbleIndex.md) gives an exact necessary and sufficient set of fixed offsets.
- [An adaptive two-read classifier](DeflateNibbleDecision.md) separates origin identification from full header comparison.
- [Why the middle byte must be read first](DeflateNibbleRoot.md) uses incompatible collision pairs to force the root.
- [Pointwise optimality with a two-read cap](DeflateNibbleOptimal.md) proves an individual lower bound for all 242 paths.
- [Classify under different workload distributions](DeflateNibbleDistribution.md) compares a fixed triple, an adaptive pair and a biased shortcut.
- [Validate the whole lead after classification](DeflateNibbleGate.md) proves recognition equivalent to a genuine template prefix.

## Exact pair decoding

- [Accept every legal terminal half-byte](DeflateNibblePrefix.md) lifts a byte grammar to complete streams under arbitrary history and window.
- [Invert decoding by appending one end byte](DeflateNibbleSuffix.md) uses a completion argument to avoid a second bit-parser inversion.
- [Bound a tail-recursive pair reader](DeflateNibbleScan.md) charges at most one payload inspection per pair plus a terminal check.
- [Preserve all prior output and the exact byte suffix](DeflateNibbleSuccess.md) proves successful scanning for the byte grammar including nonzero padding.
- [Prove a grammar witness for every successful scan](DeflateNibbleInversion.md) supplies the inverse required for rejection equivalence.
- [Preserve the entire complete-profile stream decoder](DeflateNibbleDecode.md) proves equivalence on success and rejection for every input.

## Window selection and end-to-end experiments

- [Write the lead and pairs directly into an array](DeflateNibbleStore.md) proves a precise output allocation and round trip.
- [Reduce a block to its interval of eligible starts](DeflateWindowFeasibility.md) proves the endpoint update and chunk merge rules.
- [Two endpoint prices suffice](DeflateWindowEndpoints.md) proves the restricted minimum with two comparisons of the residuals.
- [Choose an admissible window with minimum output size](DeflateWindowChoice.md) returns an explicit miss when the interval is empty.
- [Compose automatic admission and direct emission](DeflateWindowEncoder.md) provides a checked option-valued compression candidate.
- [Sharp thresholds against stored and fixed literals](DeflateWindowBreakEven.md) gives universal crossing points and their witnesses.
- [One reduction for exact literal writer prices](DeflateWindowSummary.md) combines length, high-literal count and feasible start interval.
- [Route literal blocks before materialization](DeflateWindowPortfolio.md) prices stored, fixed and paired writes from a single source summary.
- [Prove exact byte selection in the literal portfolio](DeflateWindowMinimum.md) compares the chosen wire with all admitted alternatives.
- [A literal-only minimum can miss a four-byte match](DeflateWindowWorkloads.md) keeps workload-specific costs and a strict counterexample.
- [Preserve full wrapper decoding on arbitrary input](DeflateNibbleWrap.md) substitutes the paired reader inside gzip and zlib.
- [Replay all origins and all zlib flag combinations](DeflateNibbleVectors.md) ties exact header synthesis to independent wrapper checks.

## Exact cost of payload-first optimization

- [Restart the zero-gap census at real changes](DeflatePairCounts.md) counts command capacity without admitting a fictitious previous zero.
- [A four-bit premium for three busy leaves](DeflatePairTax.md) tightens the price when each live category occurs at least twice.
- [Six residual patterns below 100 bits](DeflateResidualBounds.md) rules out every combination of a previous-value repeat and a small zero command at this budget.
- [A repeat needs a zero seed in its own gap](DeflateMissingSeed.md) rejects twelve false candidates from merged capacity.
- [Prove the exact gap-program lower bound](DeflateGapPrice.md) prices arbitrary complete headers with a two-bit payload.
- [Certify the minimum against a second exact optimizer](DeflatePairMinimum.md) proves equality in length even when the programs disagree on bits.
- [Locate all 52 compulsory byte losses](DeflatePairPenalty.md) distinguishes an unavoidable payload sacrifice from a different bit tie.

## Zstandard literal pairs and exact payload admission

- [A movable sixteen-symbol Zstandard alphabet](ZstdPairAlphabet.md) derives 241 complete books and the exact direct-description cutoff.
- [Recovering the code by subtracting the origin](ZstdPairOrdinals.md) eliminates the symbol lookup on a validated interval.
- [Why the physical byte is x plus sixteen times y](ZstdPairBitOrder.md) resolves pair order and both end-marker forms.
- [A single-stream writer with an exact byte formula](ZstdPairFinish.md) equates the pair recursion to the independent Huffman stream.
- [Writing from forward input into descending output addresses](ZstdPairSource.md) avoids a reversed copy of the literal source.
- [A forward physical scan with a descending destination](ZstdPairRead.md) decodes two literal bytes per interior byte.
- [A witness for every accepting pair stream](ZstdPairInversion.md) proves canonical re-encoding even on arbitrary input.
- [Full reader equality on malformed payloads](ZstdPairEquality.md) permits substituting the specialized reader at a verified dispatch point.
- [One byte decides single-stream payload validity](ZstdPairAdmission.md) reduces admission at a known length to one terminal-byte probe.
- [The four-stream byte premium by residue](ZstdPairFourSize.md) prices the jump table and all four stop markers before encoding.
- [Writing all four lanes from predicted extents](ZstdPairFourWriter.md) removes data-dependent jump calculation for flat books.
- [Decoding with three predicted cuts](ZstdPairFourReader.md) uses equality with the general reader to preserve every rejection.
- [Early literal availability versus issue rounds](ZstdPairCritical.md) separates two benefits often ascribed to physical splitting.
- [Expanding each physical byte without a bit cursor](ZstdPairIndependent.md) removes the serial Huffman traversal inside the flat-book specialization.
- [An optimal width-parametric issue schedule](ZstdPairStriping.md) proves scalar equivalence and the capacity lower bound for regrouped bytes.
- [Separating structural cuts from payload legality](ZstdPairExtents.md) determines four disjoint ranges without inspecting the interior.
- [Reducing the four slices to four end conditions](ZstdPairEnds.md) factors the success predicate without retaining decoded lists.
- [Direct marker offsets for all four lanes](ZstdPairOffsets.md) removes temporary slicing from the admission path.
- [Exact admission with ten indexed bytes](ZstdPairProbe.md) checks four-stream entropy payloads without reconstructing output.
- [Ten independently falsifiable byte positions](ZstdPairRequired.md) identifies a rejecting substitution for every required field byte.
- [The exact byte certificate for four-stream admission](ZstdPairOptimal.md) proves a lower bound that applies on each accepting input.
- [Recognize the codebook once and reuse the dispatch](ZstdPairDispatch.md) proves specialization safe even for arbitrary prior books.
- [Full literal-section substitution](ZstdPairSection.md) preserves output, inherited tree, unread bytes and failure.

## Two-state entropy prices for Zstandard Huffman descriptions

- [The two terminal cells of a weight stream](ZstdDuoStart.md) orders both starting states at the base of backward FSE encoding.
- [A telescoping inequality for alternating FSE](ZstdDuoGap.md) rules out terminal search as a way to save update bits on a fixed table.
- [A one-byte spread for all legal terminal choices](ZstdDuoRound.md) bounds variation after rounding a two-state weight payload.
- [A replacement theorem for complete compressed descriptions](ZstdDuoForm.md) repairs arbitrary count and payload spellings without losing feasibility.
- [A sharp terminal counterexample in an eight-byte book](ZstdDuoSharp.md) proves that a legal alternative costs nine bytes for the same table and literals.
- [Pricing one inverse transition by rank](ZstdDuoRank.md) replaces bit construction with a state and a width lookup.
- [Forecasting two-state payloads without storing their bits](ZstdDuoCursor.md) preserves both final state numbers as well as the bit count.
- [Separating symbol support from the size cap](ZstdDuoEligible.md) rejects invalid distributions before inverse-state pricing.
- [Exact price or a proof of no spelling](ZstdDuoQuote.md) gives a total contract for the compressed-header oracle.
- [All direct-weight spellings at one price](ZstdDirectChoice.md) handles the unused half byte without restricting the competitor set.
- [A common contract for direct and FSE methods](ZstdWeightMethods.md) covers every spelling admitted by the independent weight grammar.
- [Select by price and emit the winning description](ZstdWeightMenu.md) proves optimality within an arbitrary finite method menu.
- [Enumerating signed normalized counts without missing holes](ZstdWeightEnumeration.md) gives exact generation under a remaining-mass and slot bound.
- [Counting the full distribution space with two rows](ZstdWeightCensus.md) avoids materializing the methods needed only for the census.
- [Why exhaustive emission is a specification tool](ZstdWeightSearchBudget.md) gives a proved coarse upper bound and an exact experimental scale.
- [A complete menu at a chosen slot limit](ZstdWeightExhaustive.md) interprets search depth as a precise restriction on the independent grammar.
- [An exact oracle for any fixed complete Zstandard book](ZstdWeightUniversal.md) proves a minimum over every admitted direct and compressed weight description.
- [The exact cost of a balanced binary fallback](ZstdWeightBalanced.md) derives a usable 36-byte upper bound for every movable alphabet.
- [A two-slot writer for all 241 origins](ZstdWeightBinaryMenu.md) gives an unconditional small-menu optimum and exact readback with any suffix.

## An exact reduction of the signed weight-table search

- [The bit price of a reserved FSE unit](ZstdTailCharge.md) extracts a monotone lower bound from the truncated count code.
- [Counting the cost of reserved cells](ZstdTailDebt.md) isolates the part of an unused suffix that affects the spread.
- [An unavoidable fee for any legal count tail](ZstdTailFloor.md) establishes the extra bit and slot needed by positive residual mass.
- [A compact family of unused-symbol suffixes](ZstdTailArrange.md) reduces the free layout to the position of at most one positive count.
- [Merging unused positive counts without paying more](ZstdTailMerge.md) proves that some compact placement dominates every legal suffix on bits and slots.
- [Putting the two visible counts back](ZstdTailPrefix.md) preserves nonincrease through the count prefix and byte rounding.
- [Project the spread before constructing the table](ZstdSpreadProjection.md) retains exactly the symbol distinctions needed for binary weights.
- [Why conserving only total mass fails](ZstdSpreadReservations.md) shows that the reserved-cell count must also be tracked in this reduction.
- [Reusing inverse indices after suffix replacement](ZstdSpreadSource.md) preserves the entire ordered list of source states for each visible symbol.
- [Transporting the full two-state trace](ZstdSpreadEdges.md) proves that the original update bits remain legal after the exchange.
- [Reuse the same compressed payload after a count rewrite](ZstdSpreadReplay.md) preserves all binary decoding witnesses in both directions.
- [A legal no-growth replacement of a compressed weight field](ZstdSpreadReplacement.md) combines the count reduction with payload transport and count validity.
- [The minimum representative of a reservation class](ZstdSpreadRepresentative.md) selects the cheapest placement and proves a simultaneous fee and slot bound.
- [One tail per signed head and reservation count](ZstdSpreadMenu.md) constructs a complete replacement menu for binary weights containing one.
- [An unrestricted description minimum for binary weights](ZstdSpreadMinimum.md) eliminates the trillions-entry enumeration without narrowing the rival grammar.
- [A kernel-checked catalogue of 23,821 methods](ZstdSpreadSize.md) counts the reduced search including direct transmission.
- [One FSE update per additional origin](ZstdWeightSweep.md) shares the common fifteen-one suffix across the entire target family.
- [One admission test and a zero-support bit](ZstdWeightEligibility.md) removes repeated scans for weight support across the sweep.
- [A complete price row with exact failures](ZstdWeightRow.md) converts two-state cursor forecasts into comparable tagged byte lengths.
- [A streaming minimum with a method witness](ZstdWeightBest.md) retains an admissible minimum without storing a list of bids.
- [A vector of 241 independent minimum witnesses](ZstdWeightLedger.md) transposes the method search without changing any pointwise decision.
- [All 241 shortest flat-book headers](ZstdWeightWinners.md) makes the exact witness and its byte price available by origin.
- [Deleting the leading weight without increasing bytes](ZstdWeightTrim.md) transforms an arbitrary legal rival, even with noncanonical terminal states.
- [The optimum is nondecreasing with the alphabet origin](ZstdWeightMonotone.md) orders every pair of flat-book minima without comparing their winning tables.
- [A fourteen-byte upper certificate for the whole family](ZstdWeightCeiling.md) derives a uniform bound independent of the table chosen by the search.
- [Selecting the cheapest feasible fresh origin by extrema](ZstdWeightOrigin.md) removes a search over overlapping literal alphabets.
- [Ten endpoint witnesses using only eight distributions](ZstdEightBands.md) certifies a compact fallback with one table selection by interval.
- [Shortening the word while fixing the distribution](ZstdEightInherit.md) extends a table-specific quote to earlier origins.
- [A compact writer with unconditional readback and upper bounds](ZstdEightWriter.md) requires no distribution search in the block loop.
- [Replace a method uniformly over all origins](ZstdEightProjection.md) keeps simultaneous coverage when moving from an arbitrary menu to the reduced one.
- [An eight-method cover and a conditional lower bound](ZstdEightCover.md) distinguishes achieving the targets from proving minimal menu size.
- [A finite checker for the eight-anchor premise](ZstdEightSeparation.md) tests the remaining cardinality hypothesis against the reduced menu.
- [Ten lower tests suffice for all 241 price equalities](ZstdEightEndpoints.md) reduces a global optimality claim to checks at left endpoints.
- [A universal update floor for power-of-two count tables](ZstdPowerFloor.md) bounds compressed header bytes even for sparse signed competitors.
- [An attained baseline across the entire power family](ZstdPowerOptimal.md) includes direct nibbles, reserved values, holes and arbitrary terminal choices.
- [Saving at least 2,299 bytes over 241 book descriptions](ZstdPowerSeparation.md) establishes a strict advantage independent of the large search.
- [What is established for the compact header](ZstdPowerLimits.md) compares three distinct claims about the same writer.

## Integrating paired books with Zstandard blocks and frames

- [A closed size formula for the complete literal region](ZstdTemplateSize.md) shows that the compact tree cannot force a larger literal length field.
- [Fresh and inherited paired sections](ZstdTemplateWrite.md) proves the complete literal-section grammar for both tree transitions.
- [Price the whole literal section before building it](ZstdTemplateOffer.md) moves the candidate's output construction behind a strict improvement test.
- [Prioritize exact tree reuse when compatible](ZstdTemplateReuse.md) bounds the book charge avoided by an inherited literal section.
- [Try the installed tree and then the earliest fresh origin](ZstdTemplatePolicy.md) gives a complete selector for the paired plan family.
- [Adding paired literals to an arbitrary base scheme](ZstdTemplateScheme.md) preserves the existing scheme contract and never raises its local price.
- [Lifting pair selection through arbitrary sequence sources](ZstdTemplateFrames.md) places the policy in a complete Zstandard frame with an HTTP-compatible window.
- [Checking the left ends of the selected tables](ZstdTemplateStarts.md) completes the endpoint information for the actual compact writer.
- [Exact book bytes from a range lookup](ZstdTemplateConstant.md) removes FSE state evolution from calculating the compact writer's price.
- [Exact aggregate savings and the least paired plan](ZstdTemplateMinimum.md) proves the local optimum against every eligible plan with the same prior tree.
- [Substitute the range price through the full frame](ZstdTemplateBypass.md) preserves the entire wire while removing the per-offer tree forecast.
- [A section-level guarantee against alternative stream layouts](ZstdTemplateRivals.md) compares complete fresh offers, including their length fields.
- [Optional preflight on resident literal data](ZstdTemplateGuard.md) rejects invalid flat payloads before constructing decoded output.
- [Substituting paired reads under sequence decoding](ZstdTemplateBlock.md) preserves the block transfer and the bounded-history recursion.
- [Keeping the HTTP and dictionary policies intact](ZstdTemplateFrameRead.md) proves frame-output equivalence with the specialized block reader.
- [Equality for all complete and malformed frame series](ZstdTemplateSeries.md) substitutes the reader across concatenated frames without changing the language.
- [Exact entry thresholds for sections and blocks](ZstdTemplateCutoffs.md) locates where the tree and sequence-count charges stop dominating.
- [Finishing a compressed block with no sequences](ZstdTemplateZeroSequences.md) accounts for the final control byte and the outer header.
- [A complete no-match block transition](ZstdTemplateLiteralBlock.md) proves the exact output and new entropy state for either window policy.
- [An installation that benefits the next block](ZstdTemplatePair.md) exposes the full price of carrying the first book into a second literal block.
- [A block-size tie can waste fourteen bytes](ZstdTemplateTie.md) exhibits two complete frames with the same 76-byte output.
- [Counting the price of local decisions](ZstdTemplateWorkload.md) derives the precise joint crossover below the four-stream threshold.
- [Four two-block schedules reduce to one extra comparison](ZstdTemplateLookahead.md) proves the exact maximum cost of immediate installation decisions in a fixed-book model.
- [Interoperability vectors for paired literal frames](ZstdTemplateVectors.md) exports 259 complete Zstandard frames and their independent plaintext files.

## Optimal scheduling and bounded lookahead for Zstandard book reuse

- [A fixed-block schedule independent of its solver](ZstdScheduleGrammar.md) defines all legal state paths and charges, including unprofitable choices.
- [A table can be worth only its own installation price](ZstdScheduleCredit.md) bounds the cost of replaying a route under a different predecessor.
- [Representing every state price with a common fallback](ZstdScheduleRelative.md) bounds the useful per-origin advantage by fourteen.
- [Only positive free-reuse gains need proposals](ZstdScheduleActive.md) separates using a stored book from paying for a new installation.
- [One shared proposal covers every incoming table](ZstdScheduleCommon.md) reduces installations to a single maximum over active origins.
- [Updating only the origins with a positive reuse gain](ZstdScheduleUpdate.md) lifts one shared maximum into all effective predecessor values.
- [Why some legal actions require no work](ZstdScheduleDominance.md) proves the pruning rule for every possible continuation.
- [Induction for the shared and private tickets](ZstdScheduleSolve.md) constructs exact continuation values for every state at once.
- [From maximum savings to a minimum byte count](ZstdScheduleMinimum.md) returns an optimal path under every initial origin.
- [Unambiguous sparse reconstruction](ZstdScheduleMarks.md) proves ordering, range and uniqueness of the path price.
- [Only active rows are physically patched](ZstdSchedulePatch.md) proves the lookup semantics of bounded array writes.
- [A shared fallback and a 241-row array](ZstdScheduleArray.md) realizes the functional recurrence with one backwards fold.
- [Exact logical edits and bounded reconstruction](ZstdScheduleWork.md) distinguishes private slot writes from the cost of initialization and replay.
- [An exact enumerator independent of pruning](ZstdScheduleOracle.md) keeps every permitted action even when reuse is unprofitable.
- [At most sixteen possible origins on a nonempty block](ZstdScheduleInterval.md) replaces 241 support checks by an exact closed interval.
- [From abstract jobs to exact block charges](ZstdScheduleBytes.md) proves a sixteen-edit cap for every physical chunk, including empty input.
- [Realizing every scheduled action as a block transfer](ZstdScheduleTransfer.md) links the absent or installed origin to the full decoder tracks.
- [Counting down to the next coded block](ZstdScheduleRender.md) keeps one last flag and avoids repeated suffix-length traversals.
- [Every route realizes its exact body cost](ZstdScheduleReplay.md) couples decoded bytes and serialized size in the same induction.
- [A minimum-price plan inside a legal frame](ZstdScheduleFrame.md) adds the fixed six-byte header and proves exact budget behavior.
- [Minimality against actual block spellings](ZstdSchedulePhysical.md) eliminates the price abstraction from the rival definition.
- [The scheduler recovers the entire fourteen-byte gap](ZstdScheduleTie.md) proves the optimal marks and actual emitted bytes for the local tie example.
- [An end-to-end writer for fixed regular cuts](ZstdScheduleInput.md) covers empty input, clipped requests and concatenated independent frames.
- [Retaining an installed book across plain blocks](ZstdScheduleVectors.md) cross-checks 255 scheduled frames and series through independent readers.

## Bounded Zstandard lookahead with a tight additive guarantee

- [Splitting a route at any block boundary](ZstdScheduleLink.md) composes independent countdown logs and extracts the true exit state.
- [The exact cost envelope of one early commitment](ZstdScheduleBoundary.md) extends the two-block loss bound to arbitrary prefix and suffix lengths.
- [Producing the same block list with local countdowns](ZstdScheduleStitch.md) proves byte-preserving composition without future suffix lengths.
- [An incremental packet interface with one carried origin](ZstdSchedulePacket.md) needs only a nonempty batch, its predecessor and the final-batch indication.
- [A sharp fourteen bytes per internal boundary](ZstdScheduleAdditive.md) gives a size guarantee independent of batch widths and source lengths.
- [Dividing the block list into bounded nonempty batches](ZstdScheduleDivision.md) controls how often a commitment can cost bytes.
- [A bounded-lookahead frame with an explicit byte guarantee](ZstdScheduleBuffered.md) translates block horizon and byte width into an end-to-end bound.
- [Equal-width batches that never install a table](ZstdScheduleSpacers.md) constructs an adversary for every positive commitment horizon.
- [One installation realizes the entire horizon gap](ZstdScheduleSaturation.md) proves that the per-boundary factor cannot be reduced for this batching policy.
- [Uniform source cuts attain the byte bound](ZstdScheduleTight.md) lifts the adverse sequence to actual encoded frame lengths.
- [How many bytes and edits must one batch accommodate](ZstdScheduleHorizon.md) bounds the logical input, winning marks and candidate writes without assuming native layout.
- [Six workload frontiers for frame bytes, input retention and slot writes](ZstdScheduleFrontier.md) preserves the tradeoffs among 84 settings per workload without a common winner.

## Minimax scheduling under unknown Zstandard continuations

- [Doubling lookahead can cost fourteen extra bytes](ZstdNestedRegression.md) gives a counterexample even when the longer batches are unions of the shorter ones.
- [Two continuations force opposite exit choices](ZstdExitFork.md) proves an adversarial lower bound independent of tie-breaking.
- [The directed cost of changing a boundary table](ZstdExitToll.md) finds a reversible price after adding the incoming credit.
- [Every directed toll has a real one-block witness](ZstdExitProbes.md) realizes terminal preferences without an artificial decoder operation.
- [Reflecting sparse decisions through the block list](ZstdExitMirror.md) keeps every chosen origin while reversing the positions of its actions.
- [A reversal identity for every legal route](ZstdExitDual.md) transports feasibility and exact cost without assuming an optimal path.
- [Recovering a prefix witness after appending a job](ZstdExitUnpad.md) separates the artificial decision from the actual output.
- [Charging a terminal table without constraining the path](ZstdExitPrice.md) reduces a priced exit preference to a normal schedule problem.
- [One reverse problem serves every exit](ZstdExitSymmetry.md) reuses the existing sparse optimizer to compare all terminal values.
- [Extracting a real path from the reflected optimizer](ZstdExitRecovery.md) eliminates the terminal probe and reverses only the surviving marks.
- [One reverse credit per possible exit](ZstdExitBenefit.md) extracts a bounded measure of how much a future request can affect the choice.
- [An infinite continuation test reduces to 242 real chunks](ZstdFutureRisk.md) proves a necessary and sufficient regret test for every deterministic commitment.
- [The strongest rival must have a different origin](ZstdRivalPeak.md) reduces the cap test to the maximum remaining exit benefit.
- [The exact lower bound from two rival values](ZstdMinimaxFloor.md) supplies an adversarial witness for every attempted smaller guarantee.
- [A closed-form deterministic minimax decision](ZstdMinimaxRoute.md) attains the adversarial bound while recovering a real byte path.
- [All exit prices from one forward pass](ZstdSourceOrder.md) turns a reversed optimization into a streaming-compatible source scan.
- [A one-row initialization replaces the extra literal block](ZstdVirtualProbe.md) removes construction of the 242 proof probes from the implementation.
- [A short list of all potentially valuable exits](ZstdExitSupport.md) removes untouched origins from the minimax selection.
- [A one-pass top two over repeated keys](ZstdDistinctRunner.md) eliminates the false runner-up created by repeated leader occurrences.
- [Tied leaders cannot change the chosen policy](ZstdTiedExit.md) keeps the same target, premium and guarantee regardless of key order.
- [Bound the final scan by the smaller representation](ZstdShorterExitScan.md) switches between touched keys and a 242-state scan without changing the answer.
- [Six immediate bytes suffice and are sometimes necessary](ZstdCommitmentPremium.md) bounds the premium needed by the cheapest deterministic minimax decision.
- [An executable single-ledger minimax encoder](ZstdMinimaxSolver.md) returns a legal log, immediate charge and exact future-risk guarantee.
- [One committed prefix followed by exact continuation](ZstdRegretFrame.md) turns the abstract risk bound into a wire-length inequality.
- [A prefix grammar with a visible exit table](ZstdPhysicalExits.md) retains the competitor's future advantage during cost projection.
- [Fix the bytes before revealing the suffix](ZstdPhysicalCommitment.md) allows a rival to choose its best legal continuation after any commitment.
- [An attained minimax guarantee for physical block strings](ZstdPhysicalMinimax.md) exhibits a short real future defeating every smaller price promise.
- [An independent quadratic oracle on prefix outcomes](ZstdPairwiseRegret.md) tests the fast policy without a reversed solve or a short-probe enumeration.
- [A seven-byte bound when only one table can matter](ZstdSingleOriginRisk.md) halves the uniform loss bound for a cold batch with one active origin.
- [Exact minimax selection with a hard immediate byte allowance](ZstdByteLimit.md) supports every nonnegative premium budget.
- [The full deterministic price and risk frontier](ZstdTwoPoints.md) proves there are at most two distinct efficient pairs for any one batch.
- [One ledger for any premium cap](ZstdCappedScan.md) selects either frontier point without recomputing prefix costs.
- [A final batch has no future risk](ZstdFinalCommit.md) selects the regular exact path when no more blocks can arrive.
- [Streaming a sequence of capped commitments](ZstdRiskPackets.md) preserves global block order and exit state through a local packet interface.
- [An input-dependent guarantee across arbitrarily many cuts](ZstdRiskAccumulation.md) adds actual risk fields instead of always reserving fourteen bytes.

## Sharp amortized bounds on expansion under minimax selection

- [How far can the robust policy exceed plain storage](ZstdPlainExposure.md) identifies a repeated counterexample to a constant expansion allowance.
- [A zero-saving common witness leaves the table alone](ZstdNoGainFallback.md) isolates a tie-breaking invariant needed for amortization.
- [Only two kinds of commitments need a growth analysis](ZstdExitTransition.md) separates an ordinary minimum from a decision protecting a specific key.
- [A costly change must buy a strictly more valuable table](ZstdCreditGrowth.md) relates actual storage overhead to the credit carried across a boundary.
- [A two-phase allowance for early commitments](ZstdStoragePotential.md) amortizes the actual excess relative to plain blocks across changes of table.
- [A sharp candidate envelope for plain-storage excess](ZstdAmortizedStorage.md) bounds stream expansion by six plus three per additional pair of cuts.
- [How to spend six and then three every two cuts](ZstdStorageCycle.md) establishes concrete charges and exact decoder states for a repeating input.
- [Actual chunks meet the amortized ceiling at every cut count](ZstdExactStorage.md) constructs a complete infinite family of upper-bound witnesses.
- [A complete byte and risk contract for robust frames](ZstdPolicyFrame.md) combines the additive regret limit with both plain-storage bounds.

## Workload frontiers and recovery of the adverse equal-width family

- [The logical work of terminal decisions](ZstdPolicyWork.md) adds virtual seed edits and exit visits to the ordinary scheduler.
- [Four independent prices for each workload](ZstdPolicyMetric.md) records actual bytes, peak source retention, logical slot writes and exit visits.
- [Minimax and ordinary policies on six independent workloads](ZstdPolicyFrontier.md) proves why a charged exit scan needs a strict wire improvement to survive.
- [When one exit eliminates all future risk](ZstdZeroRisk.md) proves a structural condition under which even zero premium is enough.
- [A free table for every adverse tie batch](ZstdGuaranteedTies.md) protects the delayed opportunity across any number of spacer chunks.
- [Removing the entire fourteen-byte-per-cut loss](ZstdEliminateTieLoss.md) recovers the global minimum at every horizon on the delayed-tie family.
- [Replaying insured and ordinary choices with external decoders](ZstdRobustVectors.md) exports complete adverse, beneficial and mixed-policy vectors.

## Shared Brotli scalar actions and exact inverse search

- [Finding Shared Brotli shift boundaries](BrotliShiftLeader.md) classifies every leading byte and separates the two dictionary walkers.
- [Factor a scalar into fixed tags and a residue](BrotliShiftFields.md) bounds each payload in one of five rings.
- [Recover the exact octets from a scalar image](BrotliShiftReconstruct.md) proves that the image loses no information.
- [Characterize the legal fixed fields](BrotliShiftLegal.md) proves exact payload reduction when assembling a scalar.
- [A modular action with an independent byte relation](BrotliShiftAction.md) specifies the shift by unchanged tags and a residue equation.
- [Stable boundaries despite changing follower classes](BrotliShiftExtent.md) identifies the positions at which a walk may safely resume.
- [A common signed displacement for all scalar widths](BrotliShiftSigned.md) places every 16-bit parameter in the 21-bit ring.
- [Match complete and truncated scalar operations](BrotliShiftLocal.md) connects the independent image equations to the decoder.
- [An exact partition for arbitrary byte words](BrotliShiftPartition.md) isolates the only possible short group.
- [Reusing a segmentation across candidate parameters](BrotliShiftBoundary.md) proves that shifting and then splitting recovers the shifted pieces.
- [Specify ShiftFirst and ShiftAll by paired partitions](BrotliShiftRewrite.md) handles a first group that cannot change.
- [From RFC byte equations to the existing dictionary walker](BrotliShiftRefinement.md) proves the decoder's shift actions correct under the independent specification.
- [Compose shifts without losing the sign](BrotliShiftComposition.md) gives a counterexample to narrowing the combined displacement too early.
- [One controlling group for a mixed-width word](BrotliShiftPivot.md) selects the first widest active group and tracks its phase.
- [Canonical representatives for unrestricted shifts](BrotliShiftOrbit.md) reduces word equality to an orbit key and phase.
- [An exact normalized-key test for a proposed parameter](BrotliShiftSignature.md) separates orbit membership from the required displacement.
- [Which phases have a wire parameter](BrotliShiftAdmissible.md) identifies the hole in the widest scalar ring.
- [Represent all spellings by one bounded progression](BrotliShiftAliases.md) recovers exact, strictly ordered parameter lists.
- [Recover every parameter from a pair of byte words](BrotliShiftInference.md) joins canonical comparison and signed reachability.
- [Exact agreement with exhaustive decoder execution](BrotliShiftOracle.md) proves equality of ordered results and rejection behavior.
- [Count aliases and select the smallest field](BrotliShiftMinimum.md) answers two optimization queries on the compact result.
- [A four-byte word without a one-step inverse](BrotliShiftException.md) rejects general 16-bit fusion and naive modular negation.
- [Classify every failure of single-step negation](BrotliShiftNegation.md) proves both directions of the inverse criterion.
- [A shortest undo schedule with at most two operations](BrotliShiftUndo.md) proves exact recovery and a global operation-count minimum.
- [Cache canonical source and target summaries](BrotliShiftReuse.md) amortizes normalization and quantifies equal-key collisions.
- [Predict one field and verify it in the original walker](BrotliShiftReplay.md) eliminates the need to construct either normalized string for a one-off query.

## Online matching, pause states and parallel reduction

- [Five shapes suffice for online parameter search](BrotliShiftMask.md) replaces a set of 65,536 flags with nested congruences.
- [Compile a scalar delta to a mask](BrotliShiftRule.md) performs signed range checking before reduction.
- [Intersect two candidate sets by checking one field](BrotliShiftMeet.md) proves an exact constant-size merge.
- [Distinguish masks even when minima coincide](BrotliShiftSeparation.md) establishes uniqueness of the representation.
- [Reorder and combine complete group constraints](BrotliShiftAlgebra.md) provides a reduction law independent of evaluation order.
- [Derive a local constraint from exact byte images](BrotliShiftPair.md) compares preserved tags before subtracting the two payloads.
- [Individual solvability does not imply a common shift](BrotliShiftJoint.md) shows why independent per-group existence tests fail.
- [A synchronized scanner with early rejection](BrotliShiftOnline.md) fuses the walks and keeps just the current intersection.
- [Bound the scanner's work and current input bytes](BrotliShiftScanBounds.md) accounts separately for paired groups and first-only suffixes.
- [Prove the scanner returns every alias in order](BrotliShiftOnlineOracle.md) matches both normalized inference and brute-force decoder enumeration.
- [A dense code for 67,714 residual sets](BrotliShiftPacked.md) encodes each scanner state in seventeen logical bits.
- [Generate every mask with at most three bytes](BrotliShiftReachable.md) rules out pruning unreachable codes.
- [Test a paused state with a three-byte suffix](BrotliShiftContinuation.md) constructs a decision experiment for each parameter.
- [Exactly resuming at a proven source boundary](BrotliShiftAligned.md) identifies when a cut permits independent execution.
- [A complete checkpoint for an aligned scanner](BrotliShiftResume.md) restores exact residual membership after the pause.
- [Seventeen bits are necessary even for a yes or no answer](BrotliShiftStateMinimum.md) proves a tight lower bound on checkpoint information.
- [An abstract binary network for constraint intersection](BrotliShiftReduction.md) separates semantic correctness from depth and work.
- [An optimal balanced reduction for fixed constraints](BrotliShiftOptimalTree.md) minimizes joins and depth over all binary trees using the same leaves.
- [A sharp five-stage reduction for dictionary words](BrotliShiftLanes.md) bounds the work once each side has at most 31 bytes.
- [Four interchangeable inverse algorithms](BrotliShiftMethods.md) proves the safety of data-dependent algorithm selection.

## Optimal single-reference payloads and Shared Brotli address limits

- [The complete configuration space for a single reference](BrotliReferenceParameters.md) charges the theoretical alphabet and checks active symbols independently.
- [Bound the last address at each extra-bit width](BrotliReferenceReach.md) derives a monotone endpoint shared by both profiles.
- [Turn a distance bound into a constructive symbol](BrotliReferenceInverse.md) locates the inverse below an explicit alphabet cutoff.
- [Ordinary reach as a function of total distance fee](BrotliReferenceOrdinary.md) finds the four jumps and the final saturation point.
- [Bound the extended alphabet without overstating its reach](BrotliReferenceWide.md) accounts for unused symbols and the window-header penalty.
- [Use the initial distance cache through sixteen](BrotliReferenceInitial.md) eliminates a search over short and direct spellings.
- [Four configuration bands cover every ordinary address](BrotliReferenceBands.md) replaces a configuration search by three ordered comparisons.
- [An exact ordinary price oracle without enumeration](BrotliReferencePrice.md) proves a necessary and sufficient fee threshold.
- [One extended configuration covers every needed high address](BrotliReferenceExtended.md) proves fee optimality above 240 for the chosen wide range.
- [Include window syntax in the price](BrotliReferenceWindow.md) assigns a concrete legal header to each profile.
- [The optimal first-distance price across profiles](BrotliReferenceBest.md) proves the chosen window and distance fee optimal together.
- [Test a combined bit budget before writing](BrotliReferenceBudget.md) proves that smaller initial addresses never increase the optimal charge.
- [Five configuration keys are necessary and sufficient](BrotliReferenceMenu.md) proves minimal menu size for simultaneous bit optimality.
- [An exact distance oracle by individual symbol inversion](BrotliReferenceOracle.md) avoids enumerating up to 62 extra bits per symbol.
- [All real first static addresses fit the selector](BrotliReferenceSource.md) connects the abstract distance theorem to arbitrary valid Shared Brotli dictionaries.
- [Compile singleton controls and prefix books](BrotliReferenceTables.md) separates a constant preamble charge from the variable distance field.
- [Read the singleton preamble back through the grammar](BrotliReferenceReadback.md) proves the compressed block starts in the intended coding state.
- [One command, no literals and a chosen distance](BrotliReferencePlan.md) ties length extra bits to the exact reference instruction.
- [Execute the static copy with its transformed extent](BrotliReferenceBody.md) accounts for prefixes, suffixes and omitted bytes.
- [A complete writer for a single nonempty static reference](BrotliReferenceWriter.md) proves round-trip correctness under every accepted dictionary spelling.
- [An exact price for the packed payload](BrotliReferenceSize.md) bounds the output at 13 ordinary or 19 extended bytes.
- [Price all aliases of a fixed base word length](BrotliReferenceOptimum.md) proves that selecting the earliest matching address attains the least singleton payload size.
- [Ordinary Brotli interoperability for 420 exact references](BrotliReferenceCrosscheck.md) connects the empty shared file to the built-in dictionary.
- [Count the serialized dictionary as well as the payload](BrotliReferenceLayout.md) decomposes all accepted dictionary files into exact component lengths.
- [Minimum charges of full custom tables](BrotliReferenceComponents.md) derives lower bounds from actual stored data.
- [A discrete gap below full static capacity](BrotliReferenceGap.md) bounds the penalty of even one deficient binding.
- [The smallest LZ prefix that can reach a wide address](BrotliReferenceRequiredPrefix.md) forces a specific dictionary structure near the threshold.
- [Full bindings force custom words and recipes](BrotliReferenceSelected.md) rules out a free built-in alternative to either component.
- [A lower bound on all non-prefix bytes](BrotliReferenceOverhead.md) charges the binding list and the true variable-length integer.
- [A 2,229,248-byte lower bound for a wide static hit](BrotliReferenceFirstFloor.md) forces the exact prefix, component charges and final index at equality.
- [Near the floor every resolved dictionary is identical](BrotliReferenceCoincidence.md) accounts for sharing and context permutations.
- [Recover an ordinary spelling from repeated bindings](BrotliReferenceAliases.md) proves that a wide hit need not require a wide encoding.
- [When an extended static distance is compulsory](BrotliReferenceNecessity.md) raises the lower bound by exactly one full transform-bank charge.
- [A compact full word list with one distinguished position](BrotliReferenceWords.md) spends exactly the required word bytes.
- [Two full recipe banks at the same minimum charge](BrotliReferenceLast.md) changes the final transform without introducing parameters or affixes.
- [Share one population across all 64 bindings](BrotliReferenceFixture.md) constructs the repeated and distinguished terminal orders.
- [Serialize the threshold dictionaries exactly](BrotliReferencePacked.md) proves both file lengths with the same four-byte prefix-length field.
- [Locate the only three-byte target inside a full bank](BrotliReferenceLocal.md) proves an exact lookup formula for both bank variants.
- [Prove the global final ID by induction over bindings](BrotliReferenceAddress.md) relates the constructed files to the actual static lookup relation.
- [The least dictionary admitting a wide static hit](BrotliReferenceAttained.md) proves sharpness while exhibiting a cheaper ordinary encoding.
- [Eliminate all aliases for the three-byte witness](BrotliReferenceNoAlias.md) extends uniqueness from one dictionary to all lengths and slots.
- [The least dictionary forcing a wide static address](BrotliReferenceForced.md) attains the stronger file bound and a separate stream lower bound.
- [Exact threshold bytes and packet replay](BrotliReferencePackets.md) makes both real dictionary files and all three payloads reproducible.
- [Attain the largest packed payload symbolically](BrotliReferencePeak.md) proves that the 19-byte reservation cannot be reduced within the model.
- [Specialize a dictionary order for one context](BrotliReferencePromote.md) replaces a dynamic map lookup by one stable promotion.
- [A 64-byte saving independent of prefix representation](BrotliReferenceSurcharge.md) preserves the original length field exactly.
- [Preserve execution for the selected reference context](BrotliReferenceExecution.md) covers both matching and rejection under arbitrary output budgets.
- [Lower bounds conditional on a context map](BrotliReferenceMappedBounds.md) adds a compulsory 64 bytes to both dictionary minima.
- [Achieve both bounds with a nonconstant map](BrotliReferenceMapped.md) tests the same payload on full and context-specialized files.
- [A lookup that no map-free source can preserve across contexts](BrotliReferenceOrderWitness.md) proves a sharp limitation of single-context specialization.

## Bidirectional search of Shared Brotli dictionary words

- [An exact interface for returning only the smallest address](BrotliSearchMinimum.md) retains every threshold decision while discarding later hits.
- [Sparse minimum positions with exact keys](BrotliSearchDirectory.md) supports repeated fields and duplicate words.
- [Strip only disjoint prefix and suffix matches](BrotliSearchAffixes.md) preserves the distinction between a missing and an empty core.
- [Factor transforms by affix, action and output extent](BrotliSearchFamily.md) turns shared shifts into reusable classes.
- [Organize real transform arrays without changing ranks](BrotliSearchPartition.md) keeps every original position including duplicate operations.
- [Transpose 67,714 decision masks into four writes per field](BrotliSearchSelectors.md) derives a compact posting rule.
- [The earliest matching transform in one logical lookup](BrotliSearchPostings.md) avoids candidate expansion for each base word.
- [A sharp sparse-directory size at every admissible rank count](BrotliSearchSpace.md) bounds occupied keys and supplies matching constructions.
- [Search by source word with a common rank directory](BrotliSearchByWord.md) removes the inner loop over transform ranks.
- [Request the missing original phase directly](BrotliSearchByPhase.md) solves the inverse without invoking a signed inverse transformation.
- [A sparse word directory with a byte charge](BrotliSearchPositions.md) prepares one family for rank-driven search.
- [Reverse the loops and preserve the smallest global ID](BrotliSearchByRank.md) proves the symmetry of both directory searches.
- [Choose a direction independently per transform class](BrotliSearchPlan.md) supports arbitrary policies with the same exact answer.
- [A complete minimum-ID search for one dictionary and length](BrotliSearchDictionary.md) connects both optimized loops to the original static word relation.
- [An oracle in the original address order](BrotliSearchOriginalScan.md) checks early termination and impossible targets.
- [The best directory-probe budget for the two join directions](BrotliSearchProbes.md) bounds prepared queries by 255 probes per dictionary and base length.

## Exact initial-reference encoding across dictionaries and base lengths

- [Invert the possible output lengths for each class](BrotliSearchRouting.md) solves the length equation before probing any directory.
- [Remove all word accesses for a completely omitted stem](BrotliSearchOmission.md) turns a potentially multi-length match into an arithmetic lookup.
- [Compile constant results and length-guarded lookups](BrotliSearchPage.md) makes the zero-core shortcut part of the executable search.
- [Check the gated search against direct lookup](BrotliSearchPageCost.md) records logical probe costs at the actual query stages.
- [Count work once per class across lengths](BrotliSearchTranspose.md) changes the order of the cost sum without changing the search.
- [A single transform-count bound across every base length](BrotliSearchAllLengths.md) removes the factor of 28 in the probe budget.
- [Attain 255 probes with a legal shift dictionary](BrotliSearchSaturation.md) proves the all-length bound sharp for this procedure.
- [Stop at the first matching dictionary](BrotliSearchFirst.md) preserves offsets for empty, repeated and reordered sources.
- [Bound all initial lookups in context order](BrotliSearchBindings.md) combines the early-stop law with the all-length result.
- [At most 28 relevant IDs per initial output](BrotliSearchCandidates.md) proves that one candidate per base length suffices for address-monotone pricing.
- [Price length and address jointly](BrotliSearchWinner.md) rejects both smallest-ID and shortest-base selection across lengths.
- [An exact writer for the whole initial static language](BrotliSearchWriter.md) proves feasibility, byte optimality and output-limit behavior together.
- [Enumerate every admitted singleton wire](BrotliSearchWireOracle.md) compares the optimized writer to a reference search over original addresses and syntax.
- [A byte-level entry point for prepared static encoding](BrotliSearchFile.md) accepts noncanonical dictionary length fields without changing the guarantee.
- [Find and emit the compulsory large-window reference](BrotliSearchThreshold.md) tests the index on the actual sharp address fixtures.

## Sharing and pricing prepared word projections

- [Share word projections across different affixes](BrotliSearchGroups.md) identifies the reusable part of an affixed transform.
- [Preserve class and rank counts while regrouping](BrotliSearchGroupCharges.md) prevents dropping costs or counting a projected class twice.
- [Offer three ways to solve one core query](BrotliSearchPaths.md) adds direct execution to the two indexed plans.
- [Stage affix checks around one shared table](BrotliSearchClosure.md) specializes the query path while keeping dimension and empty-core shortcuts.
- [Regrouped evaluation keeps the original answer](BrotliSearchMixed.md) permits an arbitrary path for each affix class.
- [Preserve exact emitted bytes under any setup strategy](BrotliSearchRefinement.md) lifts the local directory proof through all dictionary and length choices.
- [Transfer the physical wire theorem to a shared encoder](BrotliSearchSharedOracle.md) tests both padded length fields and a context map.
- [Account for one retained table per active family](BrotliSearchSaving.md) proves an exact saving formula for additive metrics.
- [Measure all retained built-in projection keys](BrotliSearchBuiltinMemory.md) distinguishes source visits, occupied cells and retained byte strings.

## When to build a shared projection

- [Price three paths before and after a projection is available](BrotliSearchTariff.md) allows arbitrary nonnegative costs for each class.
- [Sum the benefits of a common projection](BrotliSearchCredit.md) reduces an assignment problem to one total saving.
- [An exact opening rule for a shared word table](BrotliSearchOpening.md) proves when paying setup is compulsory, forbidden by optimality or optional.
- [Optimize all family activation decisions without a ternary search](BrotliSearchGlobal.md) proves a minimum over arbitrary mappings of jobs to paths.
- [Use gated query frequencies to price preparation and reuse](BrotliSearchEventModel.md) compares five independently weighted event counts.
- [Why more reuse can favor a different index](BrotliSearchTurnover.md) characterizes activation for one class in the unit model.
- [Identify which alternative can delay an opening](BrotliSearchCreditSlope.md) isolates the only increasing component of low projection credit.
- [Only one low term can still rise after two queries](BrotliSearchRising.md) uses integer constraints to isolate a tie.
- [A real gap in strict activation when classes share setup](BrotliSearchReentry.md) proves the only possible reopening and constructs a witness.
- [Detect every strict activation gap at two volumes](BrotliSearchGap.md) characterizes an unbounded decision sequence by a finite test.
- [Keep a projection through positive setup ties](BrotliSearchTie.md) obtains a connected decision interval without sacrificing modeled optimality.
- [Derive workload rates from repeated byte targets](BrotliSearchBatch.md) transfers the activation analysis to the actual gate predicate.
- [A 73-byte dictionary that realizes the exceptional gap](BrotliSearchGapFile.md) makes the workload counterexample executable at the wire boundary.
- [Byte-identical policies under different training data](BrotliSearchHeldOut.md) separates cost adaptation from the validity of a query.

## Exact Pareto frontiers for resident dictionary plans

- [Three separate charges for a resident dictionary plan](BrotliParetoBill.md) retains construction, target work and key storage as independent objectives.
- [Insert one cost witness into an antichain](BrotliParetoInsert.md) covers every discarded bill with an actual survivor.
- [Prune before crossing two independent choices](BrotliParetoProduct.md) proves closure of witness coverage under union and addition.
- [Exact frontier synthesis for choice expressions](BrotliParetoExpression.md) separates an independent specification, full expansion and an incremental solver.
- [Charge setup only when a projection is used](BrotliParetoPolicy.md) defines actual assignment prices and a proof obligation for approximate search spaces.
- [Condition on the availability of one table](BrotliParetoLocal.md) exposes the permitted paths as independent class choices.
- [Allow redundant prepaid paths without changing the optimum](BrotliParetoOpening.md) accounts for an unused opening by a matching closed path.
- [Combine all action families without duplicating jobs](BrotliParetoForest.md) preserves unique labels and costs through regrouping.
- [Recover an executable selector at the exact surviving cost](BrotliParetoReadback.md) eliminates speculative overcharges from returned plans.
- [Characterize the true selector frontier](BrotliParetoExact.md) gives an exact membership theorem and a finite storage bound for surviving bills.
- [Price the actual fields of a sparse key](BrotliParetoBits.md) bounds logical packed entries independently of allocation overhead.
- [Recover the best assignment under any per-bank cap](BrotliParetoCaps.md) permits any monotone objective over feasible efficient bills.
- [A real optimum unreachable by every nonzero linear weighting](BrotliParetoUnsupported.md) proves that budgeted selection can expose a point missed by scalar optimization.
- [Collapse single-rank groups to conditional extrema](BrotliParetoSingleton.md) dominates arbitrary local path assignments in the unit event model.
- [Reduce a family to two candidate policies](BrotliParetoBinary.md) proves coverage in both the open and closed branches.
- [Reduce only the eligible families of a mixed bank](BrotliParetoCompressed.md) preserves coverage and real feasibility under composition.
- [Preserve every capped optimum through the reduction](BrotliParetoPreservation.md) recovers complete selectors from the compact expression.
- [Built-in frontiers across five separate request distributions](BrotliParetoWorkloads.md) records every efficient triple and an executable family assignment.
- [Force posting construction before repeated queries](BrotliParetoMaterialize.md) replaces a partially applied lookup with an explicit data boundary.
- [Select a frontier point once per populated bank](BrotliParetoMaterialization.md) makes planning, installation and query execution separate stages.
- [Bound aggregate reservation across a whole shared file](BrotliParetoResident.md) counts every retained bank while preserving the prepared writer.
- [Preserve the shortest stream at every key budget](BrotliParetoWriter.md) compares resident construction, query and key charges on identical targets.

## Parallel segmentation of Brotli dictionary transforms

- [Boundary detection as a bounded countdown](BrotliSegmentCounter.md) exposes the incoming state a parallel chunk must handle.
- [Encode a transition function in radix order](BrotliSegmentDigits.md) packs all possible incoming counter outcomes.
- [An associative algebra of packed transitions](BrotliSegmentMonoid.md) proves exact chunk combination and order dependence.
- [Specialize composition with one leading request](BrotliSegmentPrepend.md) reduces the full function composition to a digit and a radix shift.
- [Enumerate reachability with a characteristic bitset](BrotliSegmentSets.md) gives a path-based specification independent of bit operations.
- [Connect counter effects to exact length layers](BrotliSegmentReach.md) proves all reachable summaries and no others are enumerated.
- [The exact Ferment transition catalogue](BrotliSegmentFerment.md) certifies a three-state finite search and its cycle endpoints.
- [The exact four-state Shift catalogue](BrotliSegmentShift.md) identifies every reachable function and the final new entries.
- [From finite reachability to arbitrary input length](BrotliSegmentCycle.md) uses deterministic propagation to prove eventual periodicity.
- [All singular maps and exactly the rotations](BrotliSegmentExact.md) gives sharp saturation thresholds for both operations.
- [Lift counter summaries back to byte strings](BrotliSegmentPhysical.md) provides actual realizations and compact executable records.
- [A tight storage bound with one byte of prior context](BrotliSegmentLower.md) proves five and eight bits are necessary for saturated chunks.

## Shared byte classification and the joint transition language

- [Five symbols suffice for both boundary walkers](BrotliJointRequests.md) characterizes the common input of the Shift and Ferment recurrences.
- [Select one digit in every possible state simultaneously](BrotliJointStripes.md) realizes the arithmetic condition by a periodic mask.
- [Move a complete bitset by one counter digit](BrotliJointTransfer.md) proves exact image membership even when transitions merge.
- [Change a run of mixed-radix coordinates in place](BrotliJointSubstitution.md) preserves unrelated upper and lower coordinates.
- [Fuse the seven coordinate transfers](BrotliJointVector.md) propagates every member of a joint set under one byte class.
- [Update both transition summaries with one byte](BrotliJointAction.md) connects mixed-radix arithmetic to two actual sequential walkers.
- [Discover the exact paired byte language](BrotliJointSolver.md) proves that every live bit has a byte witness and every byte witness is represented.
- [Opposite construction orders give identical sets](BrotliJointDual.md) connects the bitset solver to the independent graph recurrence.
- [Count the live states with a balanced decomposition](BrotliJointPopulation.md) replaces explicit index lists by a verified integer calculation.
- [Isolate carries between adjacent logical fields](BrotliJointCarry.md) proves the necessary headroom discipline for parallel counting.
- [Reduce every adjacent field pair in one packed operation](BrotliJointHalves.md) uses a stripe and a right shift to align the operands.
- [A fieldwise proof for all population-count stages](BrotliJointPacked.md) gives exact subtotals throughout a packed reduction.
- [Construct periodic masks by doubling](BrotliJointDoubling.md) bounds initialization depth in the number of repeated periods.
- [Kernel-check the paired population sequence](BrotliJointCertificate.md) records the complete numerical basis for the all-length result.
- [A twelve-step cycle for paired membership](BrotliJointPeriod.md) derives the exact counts after saturation.
- [Recover the joint code from observable boundary results](BrotliJointRecovery.md) characterizes the information a reusable message must carry.
- [A tight thirteen-bit bound for both walkers](BrotliJointThirteen.md) excludes a twelve-bit reusable summary at every length from sixteen.
- [The exact message width at every fixed chunk length](BrotliJointGranularity.md) identifies the most favorable block sizes for joint coding.
- [Cartesian products inside a mixed-radix state mask](BrotliJointRectangles.md) defines a compact language for the final classification.
- [A cyclic-order constraint explains the exceptional region](BrotliJointOrder.md) certifies a structured membership formula against exact bitsets.
- [A direct membership test for an arbitrary pair of summaries](BrotliJointCriterion.md) eliminates search after the initial length threshold.
- [An impossible pair with two genuine marginal witnesses](BrotliJointDeficit.md) quantifies exactly how independent counting overestimates joint reach.

## Parallel prefix decoding and exact transform ownership

- [Carry boundary flags across arbitrary byte cuts](BrotliSegmentMarks.md) keeps packet boundaries separate from true word endings.
- [Find the nearest leader with three flag tests](BrotliSegmentOwner.md) avoids a reverse search over the entire word.
- [An isolated unit with explicit first-only control](BrotliSegmentUnits.md) identifies the scalar operation on a complete or final fragment.
- [A local semantic witness for every transformed output byte](BrotliSegmentOwnership.md) proves exhaustive and unique ownership without reading the transformed bytes first.
- [A bounded array gather for each output position](BrotliSegmentGather.md) restricts source access to the owning unit.
- [A vector result with sharp private-gather bounds](BrotliSegmentVector.md) assembles independent lane values and quantifies redundant reads.
- [Boundary flags from exclusive counter prefixes](BrotliSegmentPrefixes.md) translates the byte recurrence into a table-scan problem.
- [Prune the terminal merge from an exclusive prefix network](BrotliSegmentNetwork.md) uses ordered pair contraction and expansion for every input size.
- [Exact work and stage counts for the prefix network](BrotliSegmentNetworkCost.md) relates the removed merges to the population count of n−1.
- [Match both scalar rewrites and bypass unused interior flags](BrotliSegmentEquivalence.md) establishes exact whole-word output for every operation.
- [Route any verified transform engine through dictionary lookup](BrotliSegmentLookups.md) separates action execution from selection by word ID.
- [Integrate the engine into the complete stream reader](BrotliSegmentDecoder.md) preserves ordinary and shared acceptance and output limits.
- [Run the fragment operation only at marked starts](BrotliSegmentLeader.md) removes computation by inactive follower positions.
- [Partition active output fragments and quiet followers](BrotliSegmentCells.md) shows that the staged layout retains the correct logical offsets.
- [Assemble by ordered concatenation](BrotliSegmentScatter.md) proves that leader output covers the original extent.
- [Read the output from previously computed fragments](BrotliSegmentShuffle.md) uses the owner index and an offset within that result.
- [An exact sum-of-squares law for private gathers](BrotliSegmentTraffic.md) quantifies duplication at each group width.
- [The active fragments visit every address exactly once](BrotliSegmentAddresses.md) proves a coverage minimum for the input-fragment reads.
- [A cubic identity for repeated Ferment transforms](BrotliFermentPeriod.md) rejects both universal cancellation and universal idempotence.
- [Only a complete terminal byte can change](BrotliFermentTerminal.md) derives a byte-local edit guarded by the owner and requested width.
- [Combine terminal Ferment and staged Shift decoding](BrotliFermentVector.md) proves the mixed engine through ordinary and shared stream parsing.
- [When shared fragments are efficient](BrotliSegmentPareto.md) derives a precise criterion and keeps the rejected schedules in the data.

## Four-byte boundary tables and cached rewrites

- [A complete four-byte alphabet](BrotliQuartetTags.md) reduces every boundary request to a base-five digit while retaining the payload.
- [Seven possible arrivals](BrotliQuartetRows.md) stores the start marks a worker needs before it knows its incoming state.
- [What distinguishes two quartets](BrotliQuartetSemantics.md) characterizes interchangeability for both start positions and outgoing counters.
- [Counting signatures by adjacent comparisons](BrotliQuartetDedup.md) relates sorted adjacent elimination to duplicate removal in input order.
- [Fixed-depth sorting for kernel replay](BrotliQuartetKernel.md) bounds merge recursion and proves agreement with the library sort.
- [Exact numbers of observable four-byte behaviors](BrotliQuartetCensus.md) proves the finite image has 235 exits, 60 masks and 593 joint states.
- [Sharp bit budgets for quartets](BrotliQuartetMinimum.md) proves both necessity and sufficiency for fixed-width reports.
- [Exactly 32 hidden final digits](BrotliQuartetAliases.md) derives a decision rule for all joint signature collisions.
- [A mixed-radix address for interior marks](BrotliQuartetRadix.md) indexes interior information from the first three bytes alone.
- [Sixty exact mask keys](BrotliQuartetBijection.md) proves reconstruction and uniqueness for the mixed-radix path.
- [A byte index into the transition alphabet](BrotliQuartetExitTable.md) moves rank search out of the per-quartet execution path.
- [Reconstructing the forced prefix](BrotliQuartetForcedBits.md) stores twelve variable mask bits in a two-byte entry.
- [A 1,215-byte split layout](BrotliQuartetSplitLayout.md) combines a byte-indexed exit and a directly addressed mask.
- [One load or three](BrotliQuartetFlatLayout.md) retains both table layouts on the footprint and access frontier.
- [Padding the classifier safely](BrotliQuartetTail.md) proves the exact scope of zero padding and exhibits a failed rewrite.
- [Reassembling starts from an exclusive scan](BrotliQuartetCarry.md) composes four-byte transitions and reads a local mask after each carry arrives.
- [Applying starts to original bytes](BrotliQuartetEdits.md) proves a full rewrite engine and a first-unit bypass.
- [Four fewer counter-scan stages](BrotliQuartetDepth.md) bounds merges, digit reads and synchronization depth on a shorter sequence.
- [Two masks in one machine word](BrotliQuartetSnapshot.md) proves exact readback through 32 bytes using an externally known length.
- [Reusing flags across the complete Shift field](BrotliQuartetReuse.md) retains a fallback outside the packed domain.
- [A capped mask bank for one length](BrotliQuartetBank.md) separates the within-row word address from the transformation rank.
- [All dictionary rows under two simultaneous bounds](BrotliSnapshotRows.md) indexes by length and controls retained payload relative to the original dictionary.
- [Preserving context order with prepared pages](BrotliSnapshotSelection.md) lifts one dictionary lookup to an ordered family of bindings.
- [The exact contract for replacing a static lookup](BrotliSnapshotResolver.md) retains literal, local-history and shared-prefix behavior under a different dictionary path.
- [Reusing a prepared source across complete streams](BrotliSnapshotDecoder.md) transports exact stream acceptance and output limits to cached decoding.
- [When precomputing flags saves builds](BrotliSnapshotBalance.md) relates actual array hits to the complete cost of initial and fallback snapshots.
- [The record test for efficient limits](BrotliSnapshotRecords.md) reduces the full two-axis dominance check to earlier capacities.
- [A difference equation for each new column](BrotliSnapshotMarginal.md) expresses the next bill in terms of two counts.
- [A resumable histogram of future hits](BrotliSnapshotCounts.md) replaces one full trace filter per limit with a bounded array.
- [Every uniform budget from one histogram](BrotliSnapshotSweep.md) constructs all bills in increasing limit order.
- [All useful capacities for each workload](BrotliSnapshotFrontier.md) returns the first representative of every efficient bill once the cap covers every row.
- [An efficient one-slot choice that no linear price selects](BrotliSnapshotCounterexample.md) proves two failure modes on a valid four-word source.
- [Minimal one-reference streams with a cached decoder](BrotliSnapshotStreams.md) proves an end-to-end writer and prepared decoder result under the original spelling constraints.

## Sharing mask storage across Shared Brotli bindings

- [Unequal mask limits under one dictionary order](BrotliMaskPageInvariant.md) separates the validity of each page from its position in the binding list.
- [Source-bound decoding with different page sizes](BrotliMaskOrderRefinement.md) proves that arbitrary legal page capacities preserve the full decoder.
- [The least covering request per source](BrotliMaskUnion.md) combines different binding requirements by a pointwise maximum.
- [A bounded scatter of maxima](BrotliMaskScatter.md) computes all requested capacities with one traversal of the bindings.
- [Sixty-five names for at most sixty-four bindings](BrotliMaskNames.md) resolves the built-in sentinel independently of the selected transforms.
- [One physical bank per requested name](BrotliMaskPool.md) avoids building masks for names with zero demand.
- [Sharing rows and preserving every occurrence](BrotliMaskBinding.md) allows a different requested cap for each occurrence of a binding.
- [Full decoding after source pooling](BrotliMaskInstallation.md) proves exact stream behavior even when a policy requests no masks.
- [From real arrays to a slot ledger](BrotliMaskLedger.md) accounts for retained mask payload before the bindings reference it.
- [A least matrix of prefix capacities](BrotliMaskCoverage.md) proves optimality even against layouts with independently chosen row lengths.
- [Exactly which entries pooling saves](BrotliMaskOverlap.md) charges every repeated prefix once against the remaining requests.
- [Excluding inactive transform groups](BrotliMaskActive.md) omits reservations that can never provide a whole-word mask hit.
- [Caching transform eligibility by selector](BrotliMaskEligibility.md) checks only referenced transform groups and returns exactly the direct filtered plan.
- [An exact count of avoided predicate checks](BrotliMaskInspections.md) isolates the benefit of inspecting each referenced transform group once.
- [A savings interval without inspecting transforms](BrotliMaskForecast.md) proves upper and lower forecasts from group sizes alone.
- [A minimax decision on whether to index](BrotliMaskDecision.md) bounds regret under explicit per-workload setup charges.
- [A valid 64-way mask-sharing example](BrotliMaskWitness.md) connects the storage identity and adaptive inspection to full file and stream replay.

## The information content of paired start masks

- [Recovering the effective incoming counters](BrotliMaskArrival.md) finds the canonical state visible in a finite mask.
- [At most five distinct successor states](BrotliMaskSuccessors.md) collapses repeated successors using the remaining suffix length.
- [Deciding whether two masks can share a source](BrotliMaskFeasibility.md) uses a deterministic test against existential byte semantics.
- [Constructing an actual byte witness](BrotliMaskLanguage.md) provides both a canonical representative and an exact finite language.
- [Why the branch counts add](BrotliMaskDisjoint.md) rules out duplicate mask pairs inside or across branches.
- [An exact recurrence for paired-mask counts](BrotliMaskRecurrence.md) uses only active successor counts and proves monotonicity with length.
- [Twelve states replace an exponential oracle](BrotliMaskGrid.md) computes all paired-mask counts without retaining any mask lists.
- [A fixed linear update with sixteen additions](BrotliMaskGridLinear.md) eliminates repeated edge construction after length three.
- [The exact 31-byte census](BrotliMaskGridCeiling.md) certifies all twelve count values and a sharp common upper bound.
- [Exactly 42 bits for fresh words and 43 with arbitrary arrivals](BrotliMaskIndexLimit.md) proves the information bounds even with unrestricted decoding tables.
- [Different limits for universal and dictionary-specific masks](BrotliMaskObserved.md) compares worst-case fixed-width storage with the observed dictionary image.

## Executable mask ranks and exact lookup work

- [Reversible child intervals](BrotliMaskIntervals.md) turns counts into a partition of a consecutive rank space.
- [Matching the enumeration order exactly](BrotliMaskIndexOrder.md) proves the interval decoder returns the oracle entry at the original position.
- [Ranking from the original bytes](BrotliMaskNumber.md) avoids constructing the exponential mask language.
- [Exact inversion without a mask list](BrotliMaskInverse.md) recovers both masks at one index and rejects every excess value.
- [A bijection for supplied masks](BrotliMaskOrdinal.md) accepts arbitrary proposals only if they correspond to a real word.
- [One reusable row per suffix length](BrotliMaskBoard.md) builds the rank table in increasing order with one update per new length.
- [Finite-width tables and rank conversion](BrotliMaskFinite.md) proves UInt64 conversion is exact on the dictionary domain.
- [The last interval needs no lookup under a validating consumer](BrotliMaskImplicit.md) moves the final range check to a later stage.
- [Checking a rank at its terminal residual](BrotliMaskTerminal.md) eliminates one possible weight read per byte while retaining exact rejection.
- [Exact read counts along a legal path](BrotliMaskPathCharges.md) relates digit charges to measured weight accesses inside the abstract interpreter.
- [Bounding failures with legal sources](BrotliMaskPathSimulation.md) constructs a valid source path with the same charge as any attempted traversal.
- [Two exact read envelopes](BrotliMaskEnvelopes.md) uses a maximum of sums over child states to bound both directions.
- [Synthesizing witnesses for both maxima](BrotliMaskPeakWords.md) constructs a real source for each winning counter path.
- [All oversized indices share the last path](BrotliMaskLastPath.md) proves equality of every selected state and the exact charge.
- [Additive periods of the maximum-cost recurrence](BrotliMaskPeriods.md) proves how the worst charges grow for all sufficiently long words.
- [Two reads for each byte after the first](BrotliMaskDecodeFormula.md) derives a sharp upper bound that includes failures.
- [A closed encoder bound and a common extremal word](BrotliMaskEncodeFormula.md) derives both rank and inverse maxima without a dynamic-program run.
- [A recurrence just for rejected ranks](BrotliMaskExcess.md) eliminates all dependence on the size of the excessive input.
- [Fourteen reads per nine-byte rejection cycle](BrotliMaskRejectCycle.md) solves the failed-input recurrence at a fresh word boundary.
- [An exact internal rank field](BrotliMaskInternalField.md) gives a bounded encoder and a checked mask reader.
- [Dense rows with a six-byte access limit](BrotliMaskPackedRows.md) converts the ordinal to actual bytes and proves the extraction footprint.
- [Full transform replay from packed ordinals](BrotliMaskPackedEdits.md) applies the recovered pair to every transform on a real dictionary word.

## Dictionary-conditioned mask storage

- [The smallest support for one row](BrotliPaletteSupport.md) identifies which word masks a local decoder must represent.
- [Dense labels under arbitrary support order](BrotliPaletteNames.md) proves that the ordering can change without affecting mask recovery.
- [Sharp storage for dictionary-conditioned labels](BrotliPaletteLimit.md) proves label minimality against arbitrary lookup functions.
- [Support discovery with a strict insertion cap](BrotliPaletteCap.md) stops on an uncovered value after the available capacity is used.
- [Why a palette request fails](BrotliPaletteFailure.md) gives a constructive certificate that one more distinct entry is essential.
- [Appending stabilizes existing positions](BrotliPaletteAppend.md) shows how a failed lookup can supply a permanent new label.
- [Inserting a mask and emitting its rank together](BrotliPalettePush.md) updates the support, label stream and comparison count in one operation.
- [A resumable one-pass ordinal builder](BrotliPaletteFold.md) proves exact table and label outputs for a monadic fold.
- [The first unsatisfied insertion](BrotliPaletteStop.md) proves early termination agrees with the independent bounded-set oracle.
- [What the second search pass would cost](BrotliPaletteWork.md) derives an equality for completed scans and bounds partially completed ones.
- [A packed directory of minimum-width labels](BrotliPaletteDirectory.md) connects the label lower bound to actual bit extraction and byte counts.
- [One UInt64 per distinct mask](BrotliPaletteFixed.md) combines the packed label directory with fixed-size representatives.
- [Packing the representatives themselves](BrotliPaletteTight.md) preserves exact reads at a smaller or equal retained payload.
- [Four encodings under one cache interface](BrotliPaletteChoice.md) preserves all row lookups and gives an exact overflow rule.
- [Separate frontiers for retained bytes and three lookup charges](BrotliPaletteFrontier.md) makes the price of reusing a common count table explicit.
- [A frozen row with exact coverage](BrotliPaletteFrozen.md) makes mask coverage independent of how the row is represented.
- [Static command resolution through packed rows](BrotliPaletteCommands.md) returns the original bytes even on a cache miss.
- [Ordinary and Shared decoding with packed row choices](BrotliPaletteGrammar.md) transports the alternative action path through the complete stream reader.
- [An exact raw-storage guard and the sharp small-row exception](BrotliPaletteGuard.md) prevents a successful palette from expanding the retained payload.
- [Sharing immutable packed arrays](BrotliPaletteSharing.md) avoids repeating the packed data for multiple references to the same source.
- [Preserving the promised mask hits](BrotliPaletteAttach.md) proves that pool attachment preserves coverage at every binding position.
- [Complete stream replay through a pooled decoder](BrotliPalettePoolDecoder.md) combines the storage and binding proofs with the grammar.
- [Bounding retained bytes after all binding aliases](BrotliPalettePoolBudget.md) lifts a local raw-mask guard to the whole pool.
- [A conditional 9,440-byte upper bound](BrotliPaletteCeiling.md) connects the actual row populations to a cap on distinct mask values.
- [Full coverage of the 64-binding example](BrotliPaletteDeployment.md) executes the inspected and pooled packed layout with a byte budget.

## Page-local label widths and a smaller index

- [Directly addressing a page and its local ordinal](BrotliLabelSlices.md) partitions the word index into a quotient and a remainder.
- [Exact coverage with no empty pages](BrotliLabelExtent.md) certifies the total length and the partially filled tail.
- [Bounded label bytes for independent pages](BrotliLabelSlabs.md) checks the byte-addressed directory before any lookup.
- [A three-byte descriptor for each label page](BrotliLabelWire.md) proves all optional reads and the physical size formula.
- [Separating the support table from local ordinal widths](BrotliLabelPalette.md) makes a second dependent lookup recover the original mask value.
- [Exactly when paging earns back the header](BrotliLabelBalance.md) accounts separately for saved field bits and additional alignment.
- [The exact header returned at each position](BrotliLabelHeader.md) isolates the packed byte start and stride of every label page.
- [When a page touches two label bytes](BrotliLabelTraffic.md) bounds the second stage of a random mask lookup.
- [Choosing the zero label](BrotliLabelZero.md) characterizes the only pages whose ordinal payload can be skipped completely.
- [What a label permutation can change](BrotliLabelPermutation.md) proves that only page-local prices and reads can distinguish consistent orders at fixed page size.
- [Two counterexamples to greedy frequency ordering](BrotliLabelFrequencyFailure.md) separates the most frequent symbol, free-page coverage and minimum stored bytes.
- [Choosing period and order by exact byte cost](BrotliLabelMenu.md) prices every page candidate and the unpaged fallback analytically.
- [One reader for unpaged and paged labels](BrotliLabelPhysical.md) unifies optional lookup and storage accounting across both physical layouts.
- [Building only the chosen representation](BrotliLabelRealization.md) certifies the retained minimum against realized alternatives.
- [A failure-safe storage envelope](BrotliLabelProtection.md) returns the original masks if optimization cannot supply a smaller or equal payload.
- [A direct comparison with the previous guard](BrotliLabelNoGrowth.md) proves the page selector cannot grow retained bytes in the intended domain.
- [Full stream decoding from selected label pages](BrotliLabelStreamReplay.md) reuses the original grammar and the shared-source cost model.
- [Widths as a cumulative directory](BrotliLabelEndpoints.md) recovers each starting count and width using neighboring packed endpoints.
- [Scaling width prefixes to byte addresses](BrotliLabelScaling.md) derives exact physical starts and identifies the exception at the final end.
- [A directory of packed endpoints and label bytes](BrotliLabelScaledStart.md) builds the two concrete arrays and recovers each live header.
- [Recovering labels from cumulative widths](BrotliLabelScaledRead.md) proves both in-range access and rejection at the original end.
- [A uniform saving of at least one byte per page](BrotliLabelDirectoryCost.md) bounds the endpoint width and includes the directory in the comparison.
- [A single window for adjacent fields](BrotliLabelFieldFusion.md) reconstructs two arbitrary contiguous fields by one read and a split.
- [Fusing the directory dependency](BrotliLabelEndpointPair.md) substitutes one contiguous pair read in the complete label reader.
- [Exactly one shared byte at an unaligned boundary](BrotliLabelEndpointTraffic.md) derives the merged access charge and a sharp five-byte bound.
- [A combined endpoint and representative table](BrotliLabelEndpointTable.md) supports unpaged and scaled labels under the same final mask lookup.
- [A smaller physical menu optimum](BrotliLabelEndpointMenu.md) proves a comparison between independently selected layouts.
- [The access cost of smaller directories](BrotliLabelEndpointFrontier.md) compares each selected representation under four workload objectives.
- [Complete decoding with the endpoint cache](BrotliLabelEndpointDecoder.md) extends the guard and decoder invariants to the selected cumulative directory.
- [Lookup spans of the retained-space winners](BrotliLabelLookupBudget.md) derives an absolute byte bound and preserves the storage-versus-traffic tradeoff.

## Optimizing the label order over all permutations

- [An order-independent prefix address](BrotliOrderMasks.md) represents any subset of original labels by its exact bit mask.
- [Removing a final label by address](BrotliOrderPredecessors.md) orders the dynamic program so every dependency is already available.
- [A set reward on every nonempty prefix](BrotliOrderPrefixReward.md) defines an independent objective and an equivalent recursive orientation.
- [An optimal order from optimal predecessors](BrotliOrderExtension.md) proves the Bellman step for an arbitrary set reward.
- [A complete optimizer indexed by subset](BrotliOrderGrid.md) executes the recurrence with one forward array pass.
- [Exact work for the subset grid](BrotliOrderVolume.md) counts candidate moves separately from subset construction and witness expansion.
- [Reconstruction by one recorded label](BrotliOrderParents.md) bounds the number of predecessor reads and recovers the exact selected order.
- [Stable choice at score ties](BrotliOrderTieSelection.md) separates the selected predecessor from all unneeded information in the stored order.
- [A score and predecessor grid](BrotliOrderLinks.md) uses a configurable representation of the compact pair.
- [Refinement for any lossless score format](BrotliOrderLinkProof.md) proves table-wide equivalence when the reader preserves the reachable cells.
- [A safe range for the optimizer cells](BrotliOrderScoreRange.md) bounds values before their conversion to a narrow integer.
- [A packed 32-bit subset cell](BrotliOrderUInt32.md) stores both the score and the predecessor with exact reconstruction.
- [Factorial cross-check for the exact subset solution](BrotliOrderOracle.md) proves equality of the optimum values while permitting different maximizing orders.

## From subset rewards to physical layout optimality

- [When a page fits in d bits](BrotliOrderRankThreshold.md) turns a width test into coverage by the first 2ᵈ palette entries.
- [The active threshold of a subset](BrotliOrderPrefixSize.md) recovers the number of assigned positions and the relevant coverage condition.
- [Moving sums through an ordering objective](BrotliOrderIndicators.md) separates page contributions without changing the chosen order.
- [A single reward for crossing a width threshold](BrotliOrderSingleThreshold.md) connects the selected-set event to the independent page width.
- [Exact width savings as covered prefixes](BrotliOrderWidthGain.md) eliminates all page-scoring work at inactive subset sizes.
- [The minimum sum of widths over every label order](BrotliOrderWidthOptimal.md) optimizes a single consistent dictionary order for all pages together.
- [Compiled rewards from page masks](BrotliOrderMaskBatch.md) reduces the variable work to one containment test per page at active cells.
- [A bounded exact solver for page widths](BrotliOrderPackedWidths.md) checks both exponential state count and integer overflow limits.
- [Transporting rank order through the page splitter](BrotliOrderPhysicalWidth.md) proves directory optimality and preserves a failed stronger conjecture.
- [Exact storage when every page is full](BrotliOrderFullPages.md) derives the missing link between width units and payload bytes.
- [Every physical mask order is reachable](BrotliOrderTableBridge.md) connects original IDs to real representative arrays without identifying equal byte payloads.
- [A minimum across stored mask tables](BrotliOrderDictionaryMinimum.md) establishes the physical comparison against arbitrary duplicate-free representations of the observed support.
- [An explicit admission test for full-page optimization](BrotliOrderAlignedAPI.md) returns an optimum only on the supported geometry and budgets.
- [A single page cannot improve on an unpaged row](BrotliOrderOversized.md) eliminates every candidate whose first page can contain the entire input.
- [A combined optimum over compatible sizes](BrotliOrderPeriodMenu.md) retains the baseline while removing candidates that cannot improve it.
- [Exact optimization of the standard row family](BrotliOrderStandard.md) proves a finite menu covers every dyadic period in the stated representation.
- [A bounded deployment for the exact order search](BrotliOrderGuard.md) keeps the original mask array when support discovery or storage selection rules it out.
- [Decoding from the globally ordered standard rows](BrotliOrderRealStreams.md) combines the exact optimizer with ordinary and pooled stream equivalence.

## Subset counts for repeated order searches

- [From exact masks to subset rewards](BrotliZetaPartial.md) defines the bit relation connecting a page histogram to reusable prefix scores.
- [Page multiplicities in each transform stage](BrotliZetaStage.md) proves that duplicate requirements must contribute once per occurrence.
- [Exact scatter into fixed counter arrays](BrotliZetaHistogram.md) tracks each histogram cell through repeated increments.
- [A simultaneous layer for page coverage](BrotliZetaGather.md) establishes an independent read-before-write semantics for batched evaluation.
- [Whole-table refinement to direct page tests](BrotliZetaLayers.md) separates layer correctness from the choice of execution schedule.
- [Safe writes into the current coverage table](BrotliZetaOverwrite.md) shows why updating a destination cannot corrupt a later source.
- [Equality of resident and simultaneous coverage tables](BrotliZetaResident.md) proves full and partial schedule equivalence and states the logical memory saving.
- [Sharp counter capacity for a complete reward grid](BrotliZetaCapacity.md) proves when byte and word lookups can exactly represent every mask.
- [Table lookup preserves every optimizer tie](BrotliZetaBindings.md) replaces the page scan inside the packed permutation solver.
- [Exact additions by transposing the bit incidence matrix](BrotliZetaUpdates.md) identifies the arithmetic work common to a subset transform and the order search.
- [Mask cardinalities from a multiplicative binomial count](BrotliZetaPopulation.md) derives a compact alternative to a preflight scan.
- [Closed preflight for all active prefixes](BrotliZetaQueries.md) computes the direct scan multiplier before allocating either table.
- [Exact crossover for a reusable reward cache](BrotliZetaBreakEven.md) derives when precomputation saves modeled work and when it never can.
- [Memory-constrained selection with workload frontiers](BrotliZetaSetup.md) minimizes setup work subject to correctness and a counter-payload budget.
- [Adaptive coverage for standard and adjusted orders](BrotliZetaDeployment.md) materializes a reusable reward table and checks its impact on all standard multi-page cases.

## Exact order search with partial pages

- [Two coordinates for an incomplete page](BrotliShortPrice.md) isolates the cost distinction lost by a sum-of-widths objective.
- [Exact lexicographic priorities with small coefficients](BrotliShortAnchors.md) encodes each coordinate priority as a linear page price.
- [At most one missing Pareto point](BrotliShortGap.md) bounds the entire two-coordinate frontier by two extreme points and one possible interior point.
- [Skip tests for exact physical minimization](BrotliShortPrune.md) uses the inferred interior price to avoid unnecessary constrained searches.
- [A required directory jump for the third order](BrotliShortJump.md) shows a strict interior improvement can occur only at an endpoint power of two.
- [Page-family contracts for the last-page problem](BrotliShortFamily.md) separates the terminal group from the complete-page sample.
- [Derivation of both extreme rewards](BrotliShortWeights.md) translates width priorities to two scalar subset objectives.
- [One bonus enforces the middle-width constraint](BrotliShortConditional.md) eliminates a separate feasibility pass from the middle search.
- [Packed headroom for every terminal objective](BrotliShortBounds.md) checks the combined weights against the optimizer word format.
- [One prior-page cache for different objectives](BrotliShortReuse.md) specializes callbacks while retaining exact tie choices.
- [All three searches attain the family minimum](BrotliShortComplete.md) connects the objective proofs to a single contract for a search provider.
- [A demand-driven order search with an exact request trace](BrotliShortRequests.md) models the solver calls with an explicit decision tree.
- [Exact adaptive optimization and policy invariance](BrotliShortAdaptive.md) proves the early exits cannot lose an attainable byte improvement.
- [Resource bounds from actual search traces](BrotliShortCalls.md) counts optimizer visits and exposes structural conditions on worst cases.
- [An exact split for arbitrary row lengths](BrotliShortShape.md) models the last page separately without requiring divisibility.
- [Exact directory and data size for a short final page](BrotliShortPhysical.md) identifies the price with emitted bytes for every order.
- [Physical optimality of the guarded order routine](BrotliShortOptimum.md) proves a successful order is an admissible least-byte permutation.
- [A factorial oracle over emitted fields](BrotliShortOracle.md) checks the partial-page correction independently of the price derivation.
- [Complete relabeled books with short pages](BrotliShortBook.md) adds the palette bytes and proves positional recovery.
- [Joint optimization over arbitrary period menus](BrotliShortMenu.md) removes the alignment condition on competing page sizes.
- [All positive integer units through a finite menu](BrotliShortPeriods.md) derives completeness for dyadic or unrestricted page units.
- [No-growth installation under finite support](BrotliShortFallback.md) retains a raw fallback with every period family.
- [Uneven cache budgets in ordinary and Shared Brotli](BrotliShortStreams.md) transfers the partial-row solver to both decompression interfaces.

## A strict three-search counterexample

- [A physical witness against two extreme solutions](BrotliInteriorRow.md) constructs a 260-label input where the interior wins by one byte.
- [Support lower bounds coupling two pages](BrotliInteriorFloor.md) proves rank capacity constraints shared by every permutation.
- [All extreme witnesses lose to the interior](BrotliInteriorForced.md) rules out changing only the tie policy as a repair.
- [Tightness of the three-call request bound](BrotliInteriorSharp.md) connects the counterexample to every setup policy and the guarded executable.

## Exact screening before subset optimization

- [Relaxed width from distinct page labels](BrotliPeriodDemand.md) derives a lower bound using independent rank assignments per page.
- [Physical lower bounds before subset search](BrotliPeriodScreen.md) combines the support floor with terminal rounding and endpoint cost.
- [Deferred emission and deterministic ties](BrotliPeriodProposal.md) stores the period, inverse label order and ordinal price without an emitted buffer.
- [A price-only terminal search with an exact certificate](BrotliPeriodContract.md) verifies the proposed order and its request count.
- [An interchangeable safe rejection rule](BrotliPeriodGate.md) proves the next incumbent is a real layout beating or tying all choices at the considered period.
- [One incumbent across arbitrary period sequences](BrotliPeriodFold.md) proves coverage and accuracy by induction over the stream of offers.
- [A single emitted layout after screening](BrotliPeriodEmission.md) reconstructs the selected book and fields from one winning permutation.
- [Equivalence to the complete physical search](BrotliPeriodComplete.md) proves global minimality and exact agreement in price with the materialized menu.
- [Conservation of period visits](BrotliPeriodMeter.md) counts relevant trials and outside offers exactly.
- [Bounded solver calls after pruning](BrotliPeriodCalls.md) limits both successful updates and total search requests.
- [Deterministic output under filter substitution](BrotliPeriodIdentity.md) proves screening and reward-cache choices preserve the exact serialized fields for an unchanged menu.
- [Stronger filters weakly reduce solver calls](BrotliPeriodDominance.md) proves a work comparison while holding the menu fixed.
- [An exact unrestricted scan of the standard dictionary](BrotliPeriodTotals.md) quantifies storage, screens, solver cells and transitions by word length.
- [Observable equality with the list-based installer](BrotliPeriodInstall.md) avoids keeping one emitted compressed row for every period.
- [Complete period optimization at the decoder boundary](BrotliPeriodStreams.md) preserves ordinary and Shared stream acceptance including the output budget.
- [Stable promotion and per-length setup frontiers](BrotliPeriodSchedules.md) isolates search-order effects from final byte cost.

## One-level range summaries for ascending periods

- [Exact support over overlapping fragments](BrotliRangeOverlap.md) derives the idempotent operation needed to reuse overlapping page summaries.
- [Eight-position range semantics](BrotliRangeGroups.md) defines exact group masks, including the end of the input.
- [Two reads at one scale for any positive unit](BrotliRangeTwin.md) proves exact page queries without a separate summary for every period.
- [Counter-coded initial masks with zero extension](BrotliRangeSeed.md) separates array validity and mask capacity from page counting.
- [A simultaneous doubling pass for aligned masks](BrotliRangeDouble.md) builds a reference level suitable for parallel reads.
- [Ascending writes preserve every source](BrotliRangeOverwrite.md) proves one-array equivalence to the frozen reference and checks the reverse order.
- [A moving support level for sequential periods](BrotliRangeRefresh.md) links one-level masks to direct physical page queries.
- [Sharp mask-word limit and an eight-kibibyte ceiling](BrotliRangeStorage.md) proves exact 16-bit support words under the installer contract.
- [Reconstructing the screening price from one mask level](BrotliRangeCharge.md) derives the exact prior, terminal and directory charges without revisiting the ordinal lists.
- [Lazy construction after the range test](BrotliRangeReject.md) defers splitting until the incumbent can still be improved.
- [Combined period, support and incumbent state](BrotliRangeCursor.md) advances the cached support pass and the price scan together.
- [Exact number of level changes](BrotliRangeProgress.md) proves a logarithmic pass count without constructing a list of periods.
- [An exact complete scan with one rolling mask array](BrotliRangeWinner.md) proves output equality for the full set of useful periods.
- [Installation and support-size fallback](BrotliRangeInstall.md) places the size checks before constructing the narrow mask row.
- [Range-assisted ordinary and Shared decoding](BrotliRangeStreams.md) proves full stream equivalence and the aggregate retained-payload bound.

## Exact charges for support construction

- [Counting queries across every useful period](BrotliRangeDivisors.md) turns the complete page-count sum into a divisor sum.
- [A rectangle oracle for the divisor sum](BrotliRangeRectangle.md) validates the count by an independent product inequality.
- [Two-sided logarithmic bounds for page queries](BrotliRangeHarmonic.md) proves the growth rate of all-interval support requests.
- [Discounts for exact power-of-two units](BrotliRangePowerLoads.md) reindexes the saved lookup count from period order to bit position.
- [An exact correction by zero bits](BrotliRangeBinary.md) telescopes the cost of all one-read periods using shifts.
- [Exact support requests including clipped intervals](BrotliRangeLoads.md) derives a closed integer expression for logical mask reads.
- [Initialization and level traffic](BrotliRangeBill.md) charges every logical support-table request and write.
- [A sharp eighteen-position threshold](BrotliRangeCrossover.md) proves the full support-traffic comparison under equal charges.
- [Hoisting length through the ascending scan](BrotliRangeLength.md) removes repeated length requests from the rejection path.
- [A memory-capped choice of support schedule](BrotliRangePolicy.md) selects an exact minimum in the two-option equal-transfer model.
- [The support frontier on standard rows](BrotliRangeFrontier.md) compares logical support work and additional mask storage separately by workload.

## Direct pricing from optimal root scores

- [Recovering price coordinates from a single weighted loss](BrotliRootDigit.md) extracts both complete-page and terminal widths by constant division.
- [Exact inverse from prefix score to physical variables](BrotliRootInverse.md) separates a weighted cost from the complementary reward in the dynamic program.
- [What the third objective must reveal](BrotliRootProjection.md) reduces the conditional comparison to a test on the prior width alone.
- [One equality decides whether the third order wins](BrotliRootTest.md) uses forced feasibility to recover the middle objective's decisive statistic.
- [Exposing the score along with its order](BrotliRootCells.md) identifies the packed root total with the independent objective of the returned permutation.
- [Stable two-order pricing using only the roots](BrotliRootPair.md) preserves the first-on-tie rule and the complete order.
- [The winning conditional order without repricing](BrotliRootThird.md) uses the projected middle score while preserving the original comparison.
- [Control and pricing from solver cells alone](BrotliRootControl.md) makes the inputs to each adaptive decision explicit.
- [A complete score-only refinement theorem](BrotliRootRefinement.md) compares the optimized offer with the full traced reference.
- [What the optimization bank must remember](BrotliRootMasks.md) replaces the split families by one mask per page and the final length.
- [Sufficiency of masks and terminal population](BrotliRootSufficient.md) eliminates original-group reconstruction for every evaluated period.
- [Early and late gathering of page masks](BrotliRootTiming.md) derives two equivalent execution schedules with different speculative work.
- [A search loop with no original ordinal argument](BrotliRootLoop.md) checks a complete fusion of table updates, bounds and paid trials.
- [A bounded installer using root prices](BrotliRootInstall.md) retains the original fallback and complete book optimum.
- [Stream acceptance from mask-only order search](BrotliRootDecode.md) proves both ordinary and Shared results against their independent relations.
- [A conservation law for speculative gathering](BrotliRootCharges.md) shows exactly when eagerly storing candidate masks saves transfers.
- [Charging actual admitted candidates](BrotliRootMeter.md) instruments the live cursor without changing its decisions.
- [A gather frontier for one realized workload](BrotliRootFrontier.md) keeps both memory and work in the constrained oracle.
- [Complete gather charges on the standard dictionary](BrotliRootStandard.md) checks exact immediate traffic and per-row descriptor peaks on every supported prefix.

## Exact preset equivalence for bounded DEFLATE and zlib

- [Observable history at the DEFLATE window](ZlibPresetLanguage.md) defines preset substitution by equality of accepted wire and output pairs.
- [A separating token at every legal distance](ZlibPresetProbe.md) encodes the shortest possible copy in a final fixed block.
- [Reading one backward position through a legal block](ZlibPresetObservation.md) proves the byte observation including overlap and missing history.
- [Exact byte tiers for fixed distance probes](ZlibPresetTiers.md) identifies the boundaries between three, four and five bytes.
- [A lower bound on every fixed copy](ZlibPresetFixedCost.md) compares a legal match of any length to the minimum witness at its distance.
- [Short-block substitution through all block types](ZlibPresetBlockTransfer.md) combines fixed token bounds, a dynamic declaration floor and stored-block independence.
- [An input and output budget for the full raw language](ZlibPresetRawBudget.md) preserves every block sequence, failure and unused byte suffix.
- [Every visible difference has a small witness](ZlibPresetSeparator.md) proves the converse by using an actual separating DEFLATE word.
- [Five raw bytes and three output bytes suffice](ZlibPresetFiniteBasis.md) proves a finite complete basis for universal history replacement.
- [Separate the preset identifier from the active history](ZlibPresetIdentifier.md) identifies the complete zlib body following one valid FDICT header.
- [An empty message observes the identifier](ZlibPresetMinimum.md) distinguishes the minimum preset file size from the minimum copy size.
- [When two supplied presets are interchangeable](ZlibPresetTransfer.md) lifts the raw replacement theorem through exact wrapper decoding.
- [A separating raw probe survives wrapper integrity checks](ZlibPresetWholeWitness.md) proves that the output trailer cannot restore equivalence when raw interpretations differ.
- [The exact budgeted zlib substitution test](ZlibPresetSignature.md) characterizes all complete-file results under a fixed valid FDICT header.
- [Computing the exact agreement boundary](ZlibPresetFirstDifference.md) extracts a reusable suffix length including unavailable positions.
- [A reusable comparison for all CINFO values](ZlibPresetReuse.md) compiles full identifier equality and backward agreement into two fields.
- [The smallest separating input budget](ZlibPresetEarliest.md) computes the first possible distinguishing size from the precomputed signature.
- [An executable shortest-file constructor](ZlibPresetEmit.md) orients the match to the dictionary that can actually supply the first differing position.
- [Global minimality of a separating zlib file](ZlibPresetOptimal.md) rules out every shorter input and proves completeness of the failure case.
- [A thirteen-byte file with two valid outputs](ZlibPresetDualResult.md) shows why a successful checksum cannot determine the intended preset.
- [Realizing every suffix cutoff at equal identifiers](ZlibPresetEqualID.md) demonstrates the need for a history comparison even with matching IDs.
- [Distinct amounts of equally identified history](ZlibPresetAmbiguity.md) separates a missing source position from a changed value.

## Minimal preset comparison records

- [Ten visible-history thresholds](ZlibPresetTier.md) compresses the history boundary using the actual query set.
- [A constant-size query from the header](ZlibPresetHeaderDemand.md) eliminates explicit history-length construction on the decision path.
- [A reusable preset-pair code](ZlibPresetPairCode.md) decides exact agreement using one threshold comparison.
- [A finite basis for every comparison query](ZlibPresetQueryBasis.md) separates any two different codes using a valid preset header and finite budgets.
- [All eleven comparison behaviors exist](ZlibPresetPairWitness.md) realizes each profile with concrete dictionaries and the complete file test.
- [Four bits are necessary and sufficient](ZlibPresetPairMinimum.md) proves a sharp information bound on reusable comparison decisions.
- [Two preset decisions in one byte](ZlibPresetDecisionByte.md) packs independently queried codes and rejects all invalid nibbles.
- [Dense base-eleven comparison blocks](ZlibPresetDecisionDigits.md) supports direct positional lookup without reconstructing the whole vector.
- [Exact joint capacity for independent preset pairs](ZlibPresetDecisionCapacity.md) derives a tight 11^n lower bound without assuming independent encoding.
- [Nine comparisons per 32-bit word](ZlibPresetDecisionIndex.md) proves exact addressing including padding and absent indices.
- [Sharp word capacities and rounded payload crossovers](ZlibPresetDecisionCharges.md) quantifies the trade between direct nibble access and denser positional reads.
- [A minimum law for chained comparisons](ZlibPresetAgreementLaw.md) turns each threshold into a transitive substitution relation.
- [Associative merge with a concrete history](ZlibPresetAgreementMerge.md) proves that catalogue comparisons can be reduced in any parenthesization.
- [Linear consensus for a set of known presets](ZlibPresetAgreementScan.md) replaces the quadratic catalogue test by comparisons to one representative.
- [One member explains all failed group questions](ZlibPresetAgreementWitness.md) identifies an attained minimum and its shortest-file consequences.
- [A frozen identifier and bounded history image](ZlibPresetAgreementImage.md) avoids hashing a retained suffix as though it were the full preset.
- [Stopping a comparison at the current threshold](ZlibPresetAgreementClip.md) proves that a falling consensus level limits all later suffix comparisons.
- [Compiling a group to one bounded sample](ZlibPresetAgreementCompiler.md) retains a frozen representative and updates only the consensus score.

## Complete zlib decoding with an application-supplied preset set

- [Three observable results of preset selection](ZlibPresetOutcomes.md) classifies a set of possible byte strings without exposing a guessed dictionary.
- [An absorbing conflict state](ZlibPresetEarlyExit.md) skips remaining candidates once ambiguity is known.
- [The independent known-preset catalogue relation](ZlibPresetOracle.md) defines possible output by existential membership in the permitted set and the stream relation.
- [Early elimination by CMF, FLG and DICTID](ZlibPresetOpening.md) proves the dispatch decisions before consulting a catalogue.
- [Removing irrelevant presets by the declared key](ZlibPresetPayload.md) factors complete stream acceptance into a full identifier match and a payload relation.
- [Reading one payload from a frozen preset](ZlibPresetCached.md) preserves bounded decoding including exact trailer placement.
- [Identifier lookup preserving every permitted candidate](ZlibPresetIDGroups.md) specifies a duplicate-preserving resolver and verifies a frozen reference implementation.
- [Exact reduction over a matching identifier bucket](ZlibPresetIDOracle.md) proves that filtering by the ID preserves the independent result set.
- [Compiling the agreement of one identifier group](ZlibPresetBuckets.md) describes the data needed for one representative and a complete fallback.
- [One representative under a file-size bound](ZlibPresetOneRead.md) proves that a positive consensus test avoids all other candidate decodes.
- [Dispatch on a miss, universal agreement or a real trial](ZlibPresetThreeWay.md) combines the fast lookup with exact conflict handling.
- [A complete catalogue decoder for zlib](ZlibPresetFileDecision.md) characterizes the result on every input, including malformed and bare streams.
- [The first possible ambiguous zlib message](ZlibPresetShortestConflict.md) proves both size lower bounds and realizes them together.
- [The common parse behind distinct successful outputs](ZlibPresetCommonWord.md) shows why output checksum and length alone cannot identify a catalogue result.
- [Comparing complete files to packetized preset replays](ZlibPresetCataloguePackets.md) lifts arbitrary input segmentation through the catalogue oracle.
- [Independent fixed and dynamic ambiguity fixtures](ZlibPresetCatalogueExternal.md) checks complete and restricted catalogue behavior against external reference vectors.

## One-parse fallback and exact history projections

- [One complete tokenization for many presets](ZlibPresetParseOnce.md) isolates the raw DEFLATE word and mandatory output checksum.
- [Payload validity through a shared trace](ZlibPresetTokenTest.md) proves the exact per-preset obligations after a successful structural parse.
- [Checking a candidate in the token domain](ZlibPresetChecksumGate.md) substitutes an Adler-only summary for candidate output materialization.
- [Exact reconstruction from touched initial positions](ZlibPresetKeyRestore.md) proves output equality precisely matches equality of a projected key.
- [A bijection between accepted keys and outputs](ZlibPresetKeyClasses.md) identifies the exact multiplicity test without comparing regenerated strings.
- [A key fits in the regenerated data length](ZlibPresetKeySize.md) bounds the logical projection independently of the allocated history extent.
- [One bounded address plan for all accepted histories](ZlibPresetKeyAddress.md) separates reusable marking from candidate-specific byte collection.
- [A reducer over accepted projections](ZlibPresetKeyScreen.md) connects checksum admission and sparse key extraction to the result classifier.
- [Reconstruction commutes with conflict classification](ZlibPresetDeferred.md) makes the conditions for deferring output expansion explicit.
- [At most one final expansion](ZlibPresetSingleExpansion.md) proves exact reconstruction counts for the fallback.
- [A preset-independent feasibility gate](ZlibPresetTokenGuard.md) rejects structurally impossible traces before allocating the address plan.
- [Exact rejection before candidate analysis](ZlibPresetGuarded.md) combines structural failure and address feasibility with deferred reconstruction.
- [Transfer to complete catalogue decoding](ZlibPresetProjectedFile.md) keeps all header decisions and changes only the multi-candidate fallback.
- [Exact short-circuit effort](ZlibPresetStopping.md) counts both paid calls and successful candidates instead of charging every list slot.
- [Equal stopping points for direct and projected readers](ZlibPresetSameWork.md) aligns the work comparison across algorithms.
- [A crossover for shared token analysis](ZlibPresetProjectionCost.md) compares the same attempted candidates under explicit per-stage charges.
- [Measured projection volumes for external zlib frames](ZlibPresetProjectionExternal.md) checks actual trial counts, reconstructed results and key bytes on both kinds of compressed DEFLATE.

## Direct history initialization and compact replay

- [Start a ring from the live array and its unused gap](SeedPhysical.md) replaces per-byte put transitions with a representation formula.
- [Choose the nearest history boundary once](SeedSlice.md) projects a source array onto a window without converting the entire source to a list.
- [Substitute a direct start under arbitrary tape consumers](SeedExact.md) lifts initialization to all fields of an active tape.
- [Construct every physical slot from one index](SeedIndexed.md) removes the separate padding object from the logical construction.
- [Locate the exact cost crossover for temporary padding](SeedPrices.md) compares three startup strategies in a full-materialization write model.
- [Stop reserving the entire policy window at startup](SeedCompact.md) wraps only the live bytes and keeps an independent policy limit.
- [Use both a policy limit and current availability](SeedGuard.md) separates past occupancy from legal distance after new output.
- [Schedule independent lanes from a partial snapshot](SeedLanes.md) proves periodic gather semantics with only an availability hypothesis.
- [Separate compact and full-capacity engine contracts](SeedEngines.md) identifies the extra proof obligation before accepting an engine.
- [Decide a token on the compact tape](SeedIssue.md) checks literal, range, positive distance and history availability before issuing.
- [Preserve the first failed token and output priority](SeedFault.md) lifts compact issuance to whole runs with finite credit.
- [Charge the base and pending output separately](SeedBatch.md) bounds the exact room required until the next delivery.
- [Grow to the requested window at each cut](SeedDrain.md) preserves all future readable bytes when the initial base is short.
- [Replay an arbitrary token partition](SeedSegments.md) preserves history, credit, bytes and first error across cuts.
- [Recover the exact shape of delivered output](SeedShape.md) predicts successful segment lengths from token bills before replay.

## Checkpoint information for present output and future reads

- [Preserve this output and a future suffix](CheckpointResidual.md) derives exactly which history bytes must survive across a token boundary.
- [Shortest sufficient ordinary history](CheckpointSpan.md) finds the minimal contiguous base and proves that no shorter substitute suffices.
- [One copy of every live address](CheckpointPositions.md) forms a duplicate-free union of residual suffix positions and initial source reads.
- [Bound the key by the larger observation](CheckpointVolume.md) limits distinct old bytes by history, policy and the larger of output and future reach.
- [Reach the key bound from any nonempty base](CheckpointMaximum.md) proves sharpness under every compatible positive-length copy policy.
- [Exactly classify successful observations by key](CheckpointEquivalence.md) proves necessity and sufficiency of equality on the union.
- [Restore a minimum-size ordinary replay base](CheckpointRestore.md) scatters a key into exactly the shortest contiguous extent.
- [Shift the address scan by the already retained length](CheckpointOffset.md) changes the discovery origin to avoid enumerating duplicate bytes.
- [Bound discovery by the uncovered window](CheckpointRelative.md) proves simultaneous bounds on inspections and insertion attempts.
- [Why displacement alone never skips another token](CheckpointBarrier.md) rejects an early-stop prediction under the actual residual constraint.
- [Tighten the stopping point to the maximum actual distance](CheckpointReach.md) replaces the policy ceiling by the largest distance in the validated parse.
- [Skip discovery when the suffix already covers the seed](CheckpointDispatch.md) proves an exact zero-inspection test for the summarized plan.
- [Gather by backwards index without reversing the entire input](CheckpointArray.md) connects the optimized route to the mathematical key and its inverse.
- [Account for summary acquisition before selecting a scan](CheckpointTariff.md) derives when reduced inspection and insertion work repays an extra pass.
- [Number all keys of a given length](CheckpointWords.md) constructs an inverse mapping without limiting the possible byte values.
- [Exact checkpoint capacity for a known history length](CheckpointCapacity.md) proves a matching lower bound and executable construction for arbitrary byte assignments.
- [Preserve residual credit as well as the boundary](CheckpointStream.md) relates the reference feed to the independently specified paired observation.
- [Predict the first error without reading a history value](CheckpointSurvey.md) checks the token lengths and builds a resource summary during one ordered pass.
- [Bound first-fault survey inspections](CheckpointWork.md) gives an exact admission criterion and a credit-dependent cost bound.
- [Share one layout between capture and reconstruction](CheckpointLayout.md) binds a prevalidated span to a bounded address list and scatter extent.
- [Carry the survey over original packet boundaries](CheckpointGroups.md) keeps the early exit before any complete flattening of the token input.
- [One end-to-end checkpoint decoder](CheckpointReplay.md) links preflight, layout construction, compact replay and observable status.
- [Recover visibility from future token outputs](CheckpointFuture.md) removes final physical state from the continuation observer.
- [Price future observability in actual raw DEFLATE bytes](CheckpointRaw.md) identifies the exact checkpoint class for a following byte-aligned raw stream.
- [An exact raw separator after a common block](CheckpointMinimal.md) builds a shortest distinguishing raw input whenever current outputs agree but a retained position differs.
- [Certify four comparable checkpoint strategies](CheckpointMenu.md) establishes a common target before any comparison of memory and work.
- [Separate checkpoint frontiers for each workload](CheckpointFrontier.md) retains all undominated choices, including metric ties, without assigning a universal winner.

## Variable history lengths, failure classes and exact binary checkpoints

- [Enumerate histories of several lengths without aliases](LengthIntervals.md) assigns adjacent intervals to all strings between two byte lengths.
- [Recover length before the byte payload](LengthInversion.md) inverts the cumulative intervals and proves every admitted integer is used.
- [One extra bit covers every shorter permitted string](LengthCount.md) proves the exact geometric count and fixed-width penalty.
- [Normalize an arbitrary successful history](LengthNormalize.md) clips the old history to the larger of initial seed and residual visibility.
- [Two visibility regimes for unknown lengths](LengthSplit.md) classifies successful histories by a sparse key or a complete clipped suffix.
- [Assign a dense successful state number](LengthNumber.md) combines the two representations without an external length argument.
- [Construct a source for every successful rank](LengthSources.md) realizes the whole selected range with canonical histories.
- [Exact successful capacity with no length side channel](LengthCapacity.md) counts all successful equivalence classes for arbitrary old lengths.
- [Exact fixed-width storage for successful histories](LengthWidth.md) specializes the interval bounds to the observable portion of a source.
- [Compare known and unknown lengths directly](LengthDelta.md) proves the surcharge and unused-pattern test for arbitrary supported lengths.
- [Compute the first error as a function of old length](LengthThreshold.md) classifies the entire response domain before inspecting a source.
- [Translate decisions to full admission conditions](LengthAdmission.md) connects the threshold abstraction to both feasibility and fault identity.
- [Determine when any source can succeed](LengthEntrance.md) shows that a successful threshold can only be the required seed of a supported funded trace.
- [Two histories can fail differently on the same block](LengthFaults.md) distinguishes the three decision forms at the actual stream interface.
- [Number all response classes including faults](LengthTotal.md) assigns labels based solely on the shared parameters and the source.
- [Realize every response label](LengthRepresentatives.md) constructs source histories for accepted and failed cases.
- [Exact capacity of the entire stream response](LengthMinimum.md) proves necessity and sufficiency against any fixed finite state representation.
- [When exactly one rejection bit is needed](LengthFormula.md) combines the successful label count and possible error into the minimum fixed width.
- [A direct flag and byte delimiter](LengthMarker.md) packs a variable-length suffix into a fixed byte payload and one tag.
- [Choose the sparse key or the marked suffix](LengthPayload.md) restores a usable history directly from a fixed body and flag.
- [Restore success and both faults without a large integer](LengthWhole.md) selects a direct encoding and decodes by the shared threshold.
- [Omit every unnecessary tag](LengthFlag.md) counts the body and conditional flag for the complete representation.
- [Serialize the minimum packet and prove no shorter fixed code suffices](LengthBinary.md) connects the direct packet to the exact width of a binary interface.
- [Find a history that reproduces a packet](LengthStability.md) re-encodes from a canonical witness without needing any original history.
- [Check membership by reconstruction and re-encoding](LengthImage.md) rejects every pattern outside the emitted checkpoint language.
- [Count scalar responses from all bounded histories](LengthCensus.md) proves a finite input oracle for an unbounded history domain.

## Zstandard dictionary provenance and compiled resolution

- [Distinguish source format from numeric identity](ZstdCatalogueFiles.md) supplies explicit raw and formatted dictionary interpretations.
- [Explicit policies for reserved dictionary identifiers](ZstdCatalogueProfiles.md) distinguishes local availability, public assignment and excluding reserved numbers.
- [Bind every entry before it can be selected](ZstdCatalogueBinding.md) checks source decoding, slot agreement and distribution policy in order.
- [Validate the whole dictionary manifest](ZstdCatalogueManifest.md) compiles only unique lookup slots with admissible sources.
- [Prove exact lookup contents after installation](ZstdCatalogueContents.md) relates the compiled tree to independent manifest membership.
- [Default selection without fallback on a named miss](ZstdCatalogueSelection.md) specifies successful dictionary resolution independently of the ordered map.
- [Bridge validated manifests to the existing decoder](ZstdCatalogueSettings.md) proves that the policy callback and the compiled tree agree.
- [Characterize selection of real formatted defaults](ZstdCatalogueDefault.md) checks the implicit slot against formatted sources with internal labels.
- [Reordering a valid catalogue preserves every policy consumer](ZstdCatalogueOrder.md) permits storage or construction order changes without changing decoder behavior.
- [Avoid repeated policy work on validated hits](ZstdCatalogueFault.md) moves the source lookup before a possible permission query while preserving diagnostics.
- [Keep a prepared table tied to its validation contract](ZstdCatalogueValidated.md) makes the contract a type parameter of the prepared store.
- [Require a manifest witness for every decoded frame](ZstdCatalogueFrame.md) relates each standard or skippable frame to the catalogue specification.
- [Resolve complete and packetized frame series](ZstdCatalogueSeries.md) links dictionary setup to the full sequence of frame grammars and outputs.
- [Use the lookup-first path at frame opening](ZstdCatalogueByte.md) substitutes the prepared chooser into the incremental byte machine.
- [Preserve all file results and numeric fault details](ZstdCatalogueDiagnostics.md) lifts the specialized byte transition to packet iteration and exact report identity.
- [Run repeated entropy tables from named dictionaries](ZstdCatalogueEcho.md) proves compressed frame decoding in a catalogue with arbitrary other valid entries.
- [Reject changed bytes under an exact source assignment](ZstdCatalogueAssignment.md) distinguishes a numeric match from the specific dictionary associated with it.
- [Cross-check named frames and compose independently loaded dictionaries](ZstdCatalogueVectors.md) preserves the cumulative bound across two accepted dictionary-dependent files.

## Zstandard dictionary relabeling and unchanged block bodies

- [Change only the frame's dictionary selector and unused bit](ZstdRelabelHeader.md) preserves the original size encodings and checksum flag.
- [Choose the shortest field at fixed frame form](ZstdRelabelMinimum.md) optimizes the replacement header without changing the window or size representation.
- [Recover the complete original header](ZstdRelabelPeel.md) separates the actual raw fields and untouched byte suffix.
- [Compare two dictionary effects](ZstdRelabelEffect.md) checks all decoder-relevant dictionary fields under two independent policies.
- [Transfer a frame between equivalent dictionary effects](ZstdRelabelTransfer.md) preserves bounded frame decoding at every output grant.
- [Keep the compressed blocks and trailer byte for byte](ZstdRelabelPrefix.md) replaces only a complete raw header prefix.
- [Require a complete, accepted single standard frame](ZstdRelabelChecked.md) combines independent validation and source comparison with the byte patch.
- [Reissue a validated formatted dictionary](ZstdRelabelDictionary.md) rewrites its nonzero identifier without changing the rest of the file.
- [Arrange a compatible receiver source](ZstdRelabelAssignment.md) links source provisioning to the frame substitution condition.
- [A header-only path on previously accepted frames](ZstdRelabelShortcut.md) eliminates repeated block decoding under explicit validation premises.
- [Measure the bytes of just one frame](ZstdRelabelBoundary.md) isolates the exact compressed blocks and trailer while leaving the next frame untouched.
- [Relabel a complete syntactic series](ZstdRelabelSeries.md) checks source compatibility at each frame and aggregates the ID-field costs.
- [Preserve successful and failed series results](ZstdRelabelWhole.md) proves decoder equality at every grant after an accepted structural rewrite.
- [A route comparison can ignore block payloads](ZstdRelabelOrdering.md) reduces the entire size ordering to an additive cost on the input frame list.
- [Pair rewritten frames with their actual receiver files](ZstdRelabelInterop.md) lifts equal outcomes to arbitrary source and destination packetizations.

## Optimal private dictionary assignments under complete wire costs

- [Make room at the cheapest offered slot](ZstdAllocationMove.md) displaces at most one other dictionary during a greedy exchange.
- [A two-source exchange with an exact saving](ZstdAllocationGain.md) expresses the reduction in bytes as a product of two differences.
- [Minimize weighted assignment over every injection](ZstdAllocationExchange.md) proves the ordered optimum for arbitrary nonnegative prices and unused capacity.
- [Order sources by demand and offers by field width](ZstdAllocationOrder.md) chooses the two permutations independently with executable merge sort.
- [Turn ordered lists into a total ID mapping](ZstdAllocationPairing.md) pairs a prefix of the receiver pool and preserves names outside the source list.
- [Turn per-frame requests into a weighted invoice](ZstdAllocationCounts.md) proves exact accounting by request counts.
- [Separate fixed and movable contributions](ZstdAllocationAccounting.md) compares a partial reassignment on the complete series.
- [Solve the partial private assignment problem](ZstdAllocationBest.md) composes ordered matching, injectivity, and cancellation of fixed charges.
- [Compile demand in one pass](ZstdAllocationHistogram.md) replaces separate counting passes by ordered-map updates.
- [Replace repeated linear routing by indexed lookup](ZstdAllocationTable.md) preserves the reference assignment, including queries outside the catalogue.
- [Reserve a genuinely implicit zero slot](ZstdAllocationDefault.md) protects the existing no-dictionary interpretation only when an input frame uses it.
- [A 17-byte witness against unguarded default reuse](ZstdAllocationCounterexample.md) exhibits different successful outputs from a single unchanged wire.
- [Construct a legal receiver manifest](ZstdAllocationReceiver.md) assigns every source to its new slot under an explicit private arrangement.
- [Resolve every source that occurs in the file](ZstdAllocationCompatibility.md) proves complete eligibility of an admitted input under the new receiver policy.
- [Emit every legal receiver allocation](ZstdAllocationWire.md) constructs both the new prepared decoder and the rewritten wire.
- [Optimal complete wire length under private assignment](ZstdAllocationGlobal.md) proves existence and minimality at the file boundary.
- [Enumerate every legal assignment independently](ZstdAllocationEnumeration.md) supplies a finite exact oracle before relying on the sorting implementation.
- [Return the receiver manifest and wire together](ZstdAllocationPackage.md) adds a checked executable package at the end of the research pipeline.
- [Certified minimum, valid receiver and complete admission test](ZstdAllocationEndToEnd.md) checks the packaged optimum against actual alternative wires.

## Shared Brotli container interpretation and profile diagnostics

- [Translate between the opposing Shared Brotli footer conventions](ContainerProfileFlag.md) isolates the contradictory bit without choosing a new default.
- [Preserve the exact chunk stream](ContainerProfileWire.md) proves the flag transformation even on malformed byte lists.
- [The conventions have disjoint accepted languages](ContainerProfileDisjoint.md) lifts a flag contradiction to the complete structural relation.
- [Transfer the full layout without moving resources](ContainerProfileClosing.md) proves exact inspection equivalence with the destination profile.
- [Factor the content machine from the framing profile](ContainerProfilePayload.md) shows that chunk transitions depend on the content policy independently of footer choice.
- [Preserve extraction at every grant](ContainerProfileExtraction.md) combines layout transport with content execution.
- [Carry both resource limits across the conversion](ContainerProfileLimits.md) preserves exact charge and maximum encoded chunk size.
- [Convert the flag without joining packets](ContainerProfileTransport.md) carries a small countdown until the fifth byte arrives.
- [Inspect at most five byte positions](ContainerProfileWork.md) proves exact byte inspection and the residual operation after a prefix.
- [Six states for an immediate-output converter](ContainerProfileStates.md) gives a matching upper and lower bound under a stated interface.
- [Project a physical ending from a tolerant one](ContainerProfileFooter.md) reconstructs a second placement rule without a second full footer state.
- [The padding distinction costs one bit](ContainerProfileBit.md) builds both ending monitors and proves that the tolerant state alone is insufficient.
- [Maintain one combined layout state](ContainerProfileMonitor.md) shares the directory debt and ending while keeping both order controls.
- [Evaluate the directory and footer once](ContainerProfileEvaluation.md) shares the expensive terminal operation between all profile answers.
- [Exactly five kinds of layout answer](ContainerProfileVerdict.md) represents the accepted profile set with one optional convention and a padding requirement.
- [Five states are necessary for a layout report](ContainerProfileMasks.md) proves the exact minimum against arbitrary functions from complete files to finite summaries.
- [One bounded packet parse for four layout tests](ContainerProfileBounded.md) links the shared score to the previously verified outer framing consumer.
- [Process payloads once for every layout interpretation](ContainerProfileSharing.md) combines the shared framing state with any deterministic sink.
- [Recognize permanent joint failure](ContainerProfileIrreversible.md) propagates the strongest safe early refusal from the two tolerant readers.
- [Skip payload work on irreversible rejection](ContainerProfileGuard.md) preserves the final result under an earlier stopping schedule.
- [Identify the last surviving payload prefix](ContainerProfilePrefix.md) models the number of calls that layout checks alone would allow.
- [Extract once and answer all profile queries](ContainerProfileArchives.md) specializes the product to the complete archive machine and its cumulative credit.
- [Price the actual payload handler through its first refusal](ContainerProfileCalls.md) shows the joint invocation count equals the maximum individual count even on payload failure.
- [Separate layout success from complete extraction](ContainerProfileComplete.md) certifies that the diagnostic never carries an archive with an empty profile set.

## Online decoder reservations and exact growth schedules

- [Reserve a decoder history before knowing its final length](ReservationSteps.md) represents a fixed online growth schedule by its successive capacity thresholds.
- [Three prices at every stopping point](ReservationDemand.md) identifies the exact transition paid when a request first fits.
- [Check the first request in each capacity interval](ReservationThreshold.md) reduces per-demand budget checks to monotone edge tests.
- [Use rational limits without approximate rounding](ReservationRatios.md) prices held bytes, simultaneous capacity and cumulative writes independently.
- [Affordable capacities form an interval](ReservationExtension.md) combines the three edge restrictions with saturating arithmetic.
- [Minimum cumulative traffic grows strictly](ReservationClipping.md) clips any feasible reservation sequence to a smaller final requirement.
- [The earliest affordable predecessor is optimal](ReservationEarliest.md) reduces global allocation search to a first-feasible query over exact prefix optima.
- [Enumerate every reservation path](ReservationEnumeration.md) constructs the exact admissible shape space independently of budget logic.
- [Exact small-instance reservation oracle](ReservationOracle.md) selects an admissible schedule using the independent all-demand specification.
- [Largest affordable next step](ReservationForward.md) evaluates a tempting forward heuristic against exhaustive search.
- [A sharp three-byte false refusal](ReservationFailure.md) disproves completeness and cost optimality of largest-step growth.
- [Exact space forces quadratic initialization traffic](ReservationUnit.md) derives the unique plan and exact feasibility threshold without spare positions.
- [A uniform two, three, four guarantee](ReservationDoubling.md) bounds held, concurrent and initialized capacity at every stopping length.
- [Generalize doubling to any integer factor](ReservationMultipliers.md) derives exact geometric sums and a uniform ratio for each growth factor.
- [A sub-four allowance forces a rising potential](ReservationPotential.md) bounds the change of the ratio of accumulated writes to current capacity.
- [Bound capacity by the number of large extensions](ReservationGrowth.md) connects the local ratio to an integral growth certificate.
- [A finite adversary for every rational factor below four](ReservationObstruction.md) rules out uniform improvements even if the ceiling is known during planning.
- [The uniform factor four is exact](ReservationUniformThreshold.md) integrates the upper and lower bounds under a common quantified statement.
- [Separate finite frontiers for each ceiling](ReservationFrontier.md) computes the complete attainable nondominated set on a rational grid.

## A sharp joint frontier for history growth

- [Joint uniform budgets for reservation, overlap and traffic](ReservationJoint.md) states the rational criterion and shows why the smaller storage allowance controls growth.
- [Rounding down preserves the required growth](ReservationRound.md) uses the next requested byte as the multiplier base.
- [A scaled potential for cumulative work](ReservationCredit.md) bounds every later rebuild without summing the earlier schedule.
- [A bounded executable schedule for every ceiling](ReservationConstruct.md) certifies the rational construction and its final clip.
- [Bound the number of events per doubling](ReservationLayers.md) compounds the exact integer growth floor.
- [Logarithmic event bound with explicit coefficients](ReservationDepth.md) prices the construction by actual replacements and arithmetic steps.
- [Bound every possible next capacity under a deficit](ReservationConstraint.md) separates insufficient memory from an unconstrained traffic shortage.
- [A quadratic deficit remains after integer slack](ReservationDeficit.md) derives a cross-multiplied inequality for arbitrary candidate extensions.
- [A positive potential increment under constrained memory](ReservationProgress.md) forces cumulative work per current capacity to rise on every large extension.
- [A certificate for every admissible allocation history](ReservationIndex.md) bound attainable capacity by the price of an arbitrary history.
- [An explicit unreachable ceiling under simultaneous limits](ReservationObstacle.md) construct finite witnesses against every insufficient uniform budget.
- [A necessary and sufficient test for three uniform limits](ReservationExactCurve.md) decide whether every ceiling admits a valid replacement plan.
- [Minimum cumulative budget on an integer grid](ReservationGrid.md) invert the uniform inequality with upward rounding.
- [Attaining an exact rational write rate](ReservationRational.md) remove the integral ceiling by refining the common denominator.
- [Strict tradeoffs through the doubling point](ReservationSlope.md) prove strict improvement in write rate as effective growth rises to two.
- [No coordinate can improve at the exact price](ReservationEfficient.md) certify efficient triples whenever the price is exactly representable.
- [The entire rational Pareto frontier for replacement arrays](ReservationCurve.md) classify all efficient uniform budgets across arbitrary refinements.
- [Window controls for online growth](ReservationControls.md) construct schedules at the minimum uniform rate on a specified grid.

## Exact planning at a finite decoder ceiling

- [Two numbers per achievable capacity](ReservationRows.md) represent all optimal prefixes by a cost and a parent.
- [Permanently dropping infeasible predecessors](ReservationProbe.md) replace enumeration of histories ending at a given capacity by one price probe.
- [Exact cost of the first feasible hit](ReservationSeek.md) implement a bounded forward scan that carries the winning cost.
- [Growing the optimum table by one row](ReservationAppend.md) accept an exact optimum or certify the absence of any further feasible predecessor.
- [One cursor for all finite targets](ReservationCursor.md) charge each failed predecessor once across successive solves.
- [Reporting the first impossible ceiling](ReservationStop.md) return a precise impossibility certificate and release the table on failure.
- [Exact incremental requests](ReservationResume.md) resume the table from any successful earlier request without changing the answer.
- [A sharp linear probe bound](ReservationAccounting.md) account for the actual search on either result of the planner.
- [Worst cases for the scan and for actual replacement](ReservationSharpScan.md) construct successful and rejecting examples that attain the probe bound.
- [From a single table to chronological growth events](ReservationRecover.md) recover any earlier optimum by following its parents.
- [The finite planner equals the exhaustive optimum](ReservationExact.md) prove the solver returns exactly the same option and history as global enumeration.
- [Bounding the storage of each planner entry](ReservationRowBits.md) derive a checked mixed-radix encoding of the two table fields.
- [Realized prices at fixed decoder ceilings](ReservationWindow.md) compare the global finite optimum with admissible online rules.
- [A matched full-rescan baseline](ReservationRestart.md) account for the exact saving on every successful or failed search.
- [Whole intervals with one optimal predecessor](ReservationBands.md) identify the last consecutive target sharing an optimal prefix.
- [When clipping preserves an optimal solution](ReservationReuse.md) test exact reuse at any earlier positive ceiling by comparing parents.
- [The first conflict between terminal optima](ReservationIncompatible.md) exclude simultaneous optimality at every earlier stopping length.

## Exact backward growth and direct binary indexing

- [Invert both memory limits](ReservationInverse.md) derive the least possible predecessor with two divisions.
- [The exact inverse contraction](ReservationContraction.md) bound the preceding capacity and the extra slot permitted by the peak constraint.
- [A backward walk with chronological output](ReservationBackwards.md) avoid intermediate tables by taking the least possible predecessor repeatedly.
- [Exact inversion with an optional fallback](ReservationFallback.md) accept a valid memory-only guess immediately and recover from an invalid one.
- [Two objectives minimized at once](ReservationFewest.md) prove minimum replacement count as well as minimum terminal writes.
- [How many inverse steps are needed](ReservationLogWalk.md) bound the backward walk directly by the forward growth envelope.
- [A sufficient write budget for direct inversion](ReservationInvoices.md) bound the full history bill while preserving the one-slot peak slack.
- [When inversion alone suffices](ReservationDirect.md) remove the table and the price scan under a symbolic condition.
- [A chronological generator for codec windows](ReservationGenerate.md) use the symbolic guard before checked guessing or exact fallback.
- [A lower bound from all the memory invoices](ReservationSumLower.md) relate cumulative writes to event count for every valid schedule.
- [The final bill of an underpriced inverse plan](ReservationLast.md) bound the horizon of a successful underpriced inversion linearly in event count.
- [A finite obstruction to underpriced inversion](ReservationWall.md) construct a ceiling guaranteed to defeat the direct rule above doubling.
- [Necessary and sufficient conditions for universal inversion](ReservationExactGuard.md) classify the shortcut separately from general policy feasibility.
- [The smallest false refusal of a memory-only rule](ReservationFirstMiss.md) prove that the first possible conflict over uniformly feasible budgets occurs at five.
- [Exact depth at the doubling budgets](ReservationBinary.md) derive the length of the joint optimum by halving the shifted capacity.
- [Random access to each optimal growth event](ReservationEvent.md) read the exact chronological plan in constant scalar storage.
- [A closed formula for optimal terminal writes](ReservationPrice.md) replace summation of all events by population count and integer logarithm.
- [Formula controls at adjacent power boundaries](ReservationPowerControls.md) prove the exact bit corrections and instantiate standard window sizes in the kernel.

## Price marks for lower-storage finite planning

- [A price set in fixed-width words](ReservationWords.md) grow a packed array while preserving the meaning of all stored words.
- [One update changes only the selected bit](ReservationBits.md) prove the exact set operation at every bit index.
- [An implicit parent pointer in a monotone price sequence](ReservationPointer.md) recover a predecessor using only its cost.
- [One bit per possible price](ReservationPriceSet.md) refine the table image under each append.
- [Bounded scalar successor search](ReservationSeekBit.md) locate the next set bit and count all inspected positions.
- [The successor price pays for its search](ReservationConsecutive.md) telescope consecutive lookup costs and handle the last marker.
- [Matching a dense forward scan](ReservationPriceScan.md) substitute a bit scan for each successive price lookup.
- [One shared price and read counter](ReservationPackedState.md) maintain a compact state across successful appends.
- [Completing or rejecting a packed run](ReservationPackedRun.md) return the dense solver's first obstruction and price the last scan.
- [Counting marks in a half-open interval](ReservationRankBits.md) implement a metered scalar rank difference.
- [Decoding the parent by local rank](ReservationPriceRank.md) subtract the number of marks between the prior and current prices.
- [Conserving the sum of cost and reads](ReservationBackStep.md) decode one parent while tracking exactly which price interval is consumed.
- [Recovering the entire optimal history](ReservationPackedReplay.md) walk disjoint intervals in reverse price order and return chronological reservations.
- [A complete packed finite solver](ReservationPackedOracle.md) return exactly the global optimum without storing the predecessor column.
- [The exact packed footprint](ReservationMarkSpace.md) bound the number of price words on both success and failure.
- [Exact forward and reverse probe costs](ReservationMarkWork.md) bound packed traversal using the optimal price itself.
- [A conservative packed admission test](ReservationSelectMarks.md) check packed words and bit probes before construction.
- [Per-workload storage and lookup frontiers](ReservationMarkTrade.md) compare logical payload bytes and reads without selecting a single global winner.

## Admission control and word-level reconstruction

- [Predict a full packed request before walking the path](ReservationAllowance.md) express exact word and bit requirements for both possible outcomes.
- [A resource floor before the next append](ReservationProgressFloor.md) certify nondecreasing requirements along each live prefix.
- [An adaptive gate before each allocation](ReservationEarly.md) stop safely before an unaffordable seed, extension or reconstruction.
- [The same admission as measuring a complete execution](ReservationExactAdmission.md) prove no avoidable early refusal relative to the packed implementation.
- [Accounting for an interrupted solve](ReservationRefusal.md) certify actual use, the required next charge and the probe bound at each early return.
- [A three-way interface for bounded planning](ReservationOutcomes.md) reserve the impossibility result for fully checked negative queries.
- [Resource safety of all intermediate scans](ReservationActiveGuard.md) prove bounds at every reachable state and every permitted reconstruction.
- [A bounded optional retry](ReservationRestartCost.md) preserve all prior admissions and bound the work of retrying on the dense representation.
- [Exact admission on matched workloads](ReservationMatched.md) show strict improvements on both positive and negative requests.
- [Split a backward interval at 64-bit boundaries](ReservationFragments.md) determine exact word fragments without testing every bit.
- [Scalar semantics of masked population count](ReservationMasked.md) reduce one word fragment to shift, low-bit masking and population count.
- [Carry one word across reverse query boundaries](ReservationLatch.md) reuse the final partial word in the next parent query.
- [Two telescoping resource equations](ReservationSliceCosts.md) account for every fragment and shared word.
- [One executable reverse transition](ReservationSlice.md) combine word selection, population count and cost invariants.
- [A complete reverse interval count](ReservationBatch.md) execute a bounded reverse loop with one population operation per intersected word.
- [Implicit parents from word operations](ReservationWideParent.md) substitute wide rank differences for individual price bits.
- [Complete reverse reconstruction by price boundaries](ReservationWidePath.md) express all population overhead in terms of nonaligned event prices.
- [An exact word-based decoder for the price set](ReservationWideOracle.md) prove equality to both scalar reconstruction and the independent optimum.
- [Break-even prices for the reverse pass](ReservationWideTrade.md) derive the greatest integer cost per masked operation allowing a strict improvement.

## Policies for an unknown stopping length

- [The cost of actually stopping](ReservationActual.md) compare every paid prefix with every valid schedule for its own horizon.
- [Independent minimax objective](ReservationWorst.md) compute the worst actual excess with exhaustive offline optima.
- [Enumerating minimax policies](ReservationExhaustive.md) select the least terminal bill among all schedules tied for minimum regret.
- [An additional cumulative constraint](ReservationAdditional.md) reduce an early-stop allowance to an ordinary budget with one more cap.
- [A reusable curve of all offline minimum prices](ReservationOffline.md) supply all benchmark values from one optimum table.
- [Exact reduction and uniqueness](ReservationThresholdLaw.md) prove both directions of the threshold transformation and uniqueness of the resulting minimax policy.
- [One bounded decision pass](ReservationAllow.md) test a proposed regret bound using the existing forward solver.
- [A sharp search bound independent of the write limit](ReservationSharpAllowance.md) prove that v−1 always suffices when a solution exists.
- [Search between the last refusal and the first acceptance](ReservationBisect.md) implement a metered first-true search over integers.
- [Exact height and charged search work](ReservationSearchCost.md) bound the number and total charge of the minimax decisions.
- [The first feasible allowance is the exact minimax loss](ReservationMinimax.md) identify the search result with the enumerated optimum.
- [The complete minimax solver](ReservationPolicy.md) produce the cheapest full path achieving the smallest possible worst excess.
- [Full minimax oracle equality](ReservationAgreement.md) transfer both positive and negative outcomes to the independent global oracle.
- [A minimax certificate without executable search](ReservationCertificate.md) recognize an optimal schedule by inequalities against all legal competitors.
- [One price lookup per allocation](ReservationOnsets.md) evaluate regret using only the starts of reservation intervals.
- [Accounting for the complete optimizer](ReservationTotalCost.md) prove a probe bound including all planning passes.
- [A strict price versus stopping tradeoff](ReservationTrade.md) show that distinct optima differ strictly on both measures.

## Direct minimax growth from increasing reach

- [A local criterion for the maximum-step rule](ReservationShape.md) separate the growth geometry from the objective being optimized.
- [Why the predecessor can only move one row](ReservationStepSize.md) derive the discrete step and boundary laws for inverse thresholds.
- [Optimal histories from inverse edges](ReservationDepthLevels.md) derive the whole optimal path and its monotone event depth from local reach.
- [A one-event-per-level price increase](ReservationIncrement.md) prove F(n+1) ≤ F(n) + L(n+1) for every inverse chain.
- [An unavoidable last-allocation cost](ReservationLower.md) bound the minimum worst excess by the target less the optimal depth.
- [The maximum capacity at each depth](ReservationEdge.md) derive the threshold between two consecutive event counts.
- [First occurrence of the largest increment](ReservationPriceRecord.md) prove the exact jump across every event boundary.
- [Attaining the minimax bound](ReservationAchieve.md) advance to each successive maximum capacity and clip only the last step.
- [The cheapest minimax witness](ReservationCheapest.md) prove the last predecessor lower bound among all minimax ties.
- [The full optimal history under strict reach](ReservationOptimum.md) identify the unique minimax policy and both its event and excess formulas.
- [The largest-step rule under a proved contract](ReservationGreedy.md) refine the earlier farthest-step implementation to the exact minimax policy.
- [Rational live and transient limits have strict reach](ReservationPhysical.md) derive the physical cap and verify its exact inverse threshold.
- [Paying the maximum memory step](ReservationRationalLaw.md) connect the inverse tariff to the full local reach contract.
- [Direct minimax generation](ReservationEmitPolicy.md) execute the rule from the next memory capacity without recomputing any historical bills.
- [Exact minimax excess for factors two, three and four](ReservationBinaryLoss.md) solve the stopping problem at doubling by integer logarithm.
- [The rounded rule is minimax](ReservationRoundedBill.md) derive the exact terminal bill of the unknown-stop policy at doubling.
- [Known horizon and uncertain stopping compared directly](ReservationHorizon.md) certify the two cost endpoints over decoder-window controls.
- [A successful greedy policy can lose on both costs](ReservationFlatReach.md) disprove unrestricted use of the largest-step shortcut.

## The entire frontier of terminal writes and worst stopping excess

- [One more slot of terminal demand](ReservationMarginal.md) define the price jump and prove exact natural subtraction.
- [Price jumps greater than one](ReservationImages.md) characterize all jumps by membership in the maximum-growth image.
- [Composing the two growth maps](ReservationIterate.md) invert k growth steps by composing the predecessor k times.
- [All capacities with a large jump](ReservationJumpSet.md) identify D(x) ≥ k+1 by a repeated inverse-and-growth test.
- [The least qualifying predecessor](ReservationPivot.md) compute a constrained parent by a composition of growth maps.
- [One legal schedule per feasible jump threshold](ReservationCandidate.md) bound all candidate parents and their event count.
- [Why the last allocation is decisive](ReservationPrefixBound.md) bound the earlier charges of a cheapest prefix by its next price jump.
- [Exact excess at a chosen parent](ReservationLastExcess.md) compute the whole worst cost from the last price difference.
- [Cheapest schedule under a stopping constraint](ReservationConstraintAnswer.md) reduce a caller's excess limit to a single jump requirement.
- [An exact constrained solver with no full table](ReservationSolveBoth.md) handle every allowance, including zero ceilings and unattainable requests.
- [Two-way Pareto characterization](ReservationEfficientPolicies.md) prove soundness and completeness against a nondominance definition that permits cost ties.
- [One representative per efficient policy](ReservationCanonical.md) retain the last threshold using each predecessor.
- [Strictly sorted cost pairs](ReservationOrder.md) bound the number of distinct efficient histories by the optimal event depth.
- [A compact representation of the frontier](ReservationDescriptor.md) retain just the parent, total writes and excess at each point.
- [Exact recovery of a selected policy](ReservationRetrieve.md) reconstruct the unique efficient history belonging to a descriptor.
- [Dominating every admissible history](ReservationCover.md) project every possible schedule to a descriptor with neither objective worse.
- [Minimum excess at a fixed terminal budget](ReservationReverseBudget.md) invert the frontier in the other direction.
- [Joint feasibility through either frontier query](ReservationDuality.md) decide simultaneous bounds by scanning a single frontier.
- [Binary growth as two shifts](ReservationShift.md) replace repeated ascent and descent by word-scale arithmetic.
- [Index a policy without walking the chain](ReservationShiftIndex.md) calculate the constrained parent by a right shift and a left shift.
- [How the next candidate moves](ReservationBitStep.md) read a successor jump from one bit of the shifted ceiling.
- [A one-bit membership test](ReservationKeep.md) retain only the last threshold for each optimal predecessor.
- [Direct extraction of all retained indices](ReservationMask.md) filter the index range by the interior bits of the ceiling.
- [Interior bits count the skipped choices](ReservationInteriorBits.md) derive a counting identity for all nonempty binary horizons.
- [A closed expression for the number of choices](ReservationCardinality.md) count efficient policies without enumerating them.
- [Sharp frontier cardinality at every depth](ReservationExtrema.md) locate ceiling sizes requiring one versus all possible choices.
- [Exact prices without inverse chains](ReservationFields.md) calculate all three descriptor fields by shifts and bit counts.
- [Streaming efficient choices](ReservationQuote.md) emit a record precisely at a valid retained index.
- [Answer an excess constraint directly](ReservationBudgetIndex.md) compute a single parent and terminal price even for noncanonical query indices.
- [Index each event in a constrained policy](ReservationIndexEvent.md) return a chronological event with separate allowance and index validity.
- [A universal marginal cost for a changed parent](ReservationMarginalPrice.md) derive how much each distinct transition costs independent of the absolute horizon.
- [Exact exchange rates between efficient choices](ReservationAdjacent.md) derive both coordinate differences without evaluating intermediate paths.
- [Efficient policies unreachable by weighted sums](ReservationUnsupported.md) exhibit efficient histories that cannot minimize any nonnegative nonzero rational combination of the costs.
- [Exact ordering of weight ratios](ReservationWeightOrder.md) compare admissible score regions by cross multiplication.
- [A finite certificate for arbitrary rational weights](ReservationWitnessWeights.md) replace the continuum of slopes by extreme lower endpoints.
- [Exact support without a coefficient cutoff](ReservationSupportTest.md) decide whether some nonzero nonnegative rational weighting can select a point.
- [A support test over all legal histories](ReservationGlobalScores.md) certify exactly which efficient choices a weighted score can reach.

## Scheduled cyclic histories and exact packet replay

- [Locate the live allocation in a schedule](ReservationIssued.md) connect the current reservation to its actual stopping demand.
- [Future reservations cannot affect earlier charges](ReservationUnissued.md) prove that keeping a prefix and discarding future events preserves the invoice.
- [A chronological controller with no historical list](ReservationControl.md) keep only unissued events and the most recent bill during execution.
- [Advance only when the live allocation fills](ReservationRequest.md) handle spare capacity, a growth boundary and a saturated window.
- [Account for every growth transition](ReservationCharge.md) prove exactly when a full replacement is charged.
- [Direct widening without a temporary history list](ReservationWiden.md) fill a new ring from the old cyclic representation.
- [History semantics with spare allocation](ReservationHistory.md) couple the active control state with a partially occupied cyclic buffer.
- [A schedule-controlled byte update](ReservationSinglePut.md) preserve the entire reservation and ring invariant after a byte arrives.
- [Initial histories and byte-consumption splits](ReservationStateSplit.md) run any finite sequence through the scheduled updates.
- [Exact distance and suffix semantics across policies](ReservationHistoryReads.md) return the specified byte only for a positive distance within both history and window.
- [Staged output over a partial ring](ReservationPrivateTape.md) separate the permitted history from the private current output.
- [Literal and overlap decisions on a scheduled tape](ReservationHistoryMatch.md) prove agreement with full-history scalar expansion for a single token.
- [Releasing private output to a scheduled ring](ReservationReleasePacket.md) commit private bytes at any split while preserving the represented history.
- [Full first-error and remaining-credit agreement](ReservationPacketResult.md) refine the token-boundary reference with the scheduled implementation.
- [Independent relational semantics and state transfer](ReservationPacketSpec.md) characterize success, failure and postconditions without reusing the scheduled implementation as the specification.
- [Round trips with exact scheduled charges](ReservationPacketPrices.md) preserve all declaratively valid token streams and recover their allocation bills.

## Fusing packet release and window growth

- [A controller uniquely determined by demand](ReservationRemaining.md) recover the pending queue from the original plan and current held size.
- [Jumping to a packet endpoint](ReservationSeekGoal.md) consume only the control entries crossed by the final demand.
- [Exact benefit of skipping an intermediate allocation](ReservationJumpInvoice.md) compare nominal and physical replacement charges.
- [Select a destination before transferring bytes](ReservationDestination.md) use the occupied ring and staged output to locate the final reservation.
- [One final-size materialization](ReservationRepack.md) read exactly the surviving history and initialize all unused destination slots.
- [Exact sources for the final fill](ReservationComponents.md) partition the array into three contiguous source ranges.
- [Fusing growth with the final output transfer](ReservationCombine.md) avoid writing staged output twice on a growth packet.
- [Observable equality across batch splits](ReservationArrayCuts.md) move a cut to any point of an incoming byte array.
- [Regardless of packet boundaries](ReservationPayloads.md) prove agreement for any chunk lists with equal flattened bytes.
- [Charging ordinary writes and replacements together](ReservationWriteFusion.md) prove a pairwise saving when adjacent releases can be fused.
- [Bounds for arbitrarily many packet releases](ReservationDeliveryBill.md) sum physical slot charges and transient high-water marks across a whole delivery.
- [One commit minimizes the modeled ring costs](ReservationMerge.md) prove optimality over all partitions of a fixed incoming byte sequence.
- [First failures in the fused decoder](ReservationDecodeBatch.md) preserve the reference admission checks when replacing the release operation.
- [Complete packet observations](ReservationObserveBatch.md) prove that every externally visible component equals the independent result.
- [Arbitrary token packetization](ReservationTokenSeries.md) compose staged replay across all cuts, including empty packets.
- [Continuation after a fused sequence](ReservationResumeBatch.md) certify later operations from the post-sequence history.
- [A cost bound tied to the decoded stream](ReservationActualBatch.md) recover the actual chunk boundaries from decoder execution.
- [A payload-independent price forecast](ReservationForecast.md) calculate exact transfer costs from packet lengths and current occupancy.

## The scheduled DEFLATE, gzip and zlib readers

- [Growth policies for actual reader adapters](ReservationStrategies.md) attach three independently justified allocation strategies to the reader interface.
- [Presets in one scheduled commit](ReservationSeedOnce.md) load the legally addressable suffix before the first token group.
- [Grouping decoded literal and copy commands](ReservationTokenGroups.md) split any token stream into bounded nonempty groups.
- [Eliminating the final history commit](ReservationLastPacket.md) return final bytes without writing them back to a ring.
- [Intermediate commits and final elision](ReservationInterior.md) execute a grouped stream with one less release.
- [Independent scheduled expansion](ReservationPayload.md) combine one-commit seeding, bounded grouping and final elision.
- [Scheduled expansion behind the DEFLATE wire reader](ReservationRaw.md) integrate staged growth into a byte-level stream decoder.
- [Strict stream and suffix interfaces](ReservationRawStream.md) preserve the accepted DEFLATE stream relation under the scheduled adapter.
- [Writer transfer to the scheduled inflater](ReservationRawWriters.md) prove inversion of stored and selected payloads including arbitrary valid history.
- [Exact gzip member and trailer parsing](ReservationGzipMember.md) retain all optional fields and trailer integrity checks around the scheduled reader.
- [Concatenated gzip members and shared credit](ReservationMembers.md) reset history at each member while preserving the aggregate output limit.
- [Scheduled zlib decoding with exact CINFO limits](ReservationZlibRead.md) validate the complete preset identifier before using its addressable suffix.
- [Dictionary-aware wrapped inversion](ReservationZlibSeed.md) transfer selected payloads using the supplied preset as initial history.
- [All defined gzip flags under scheduled replay](ReservationOptional.md) preserve a valid optional header and a complete following member sequence.
- [Trained dynamic DEFLATE inside all three readers](ReservationTrained.md) preserve trained payloads, metadata and dictionary-aware wrapper checks.
- [Reference DEFLATE, gzip and zlib controls](ReservationExternal.md) cross-check the new readers with independently generated fixed and dynamic byte streams.

## Scheduled Zstandard frame and block decoding

- [Bound frame credit before decoding the first block](ReservationFrameAllowance.md) intersects the caller's output allowance with an optional frame content size.
- [Refuse impossible output before dictionary lookup](ReservationOversizedFrame.md) proves when a declared size alone rules out every successful answer.
- [Intersect backward reach with the frame budget](ReservationFrameReach.md) keeps only the usable part of the output history while keeping dictionary addressing separate.
- [Read compressed and plain blocks with spare capacity](ReservationScheduledPart.md) refines the independent block interpreter including repeat offsets and persistent entropy tables.
- [Carry a frame allowance across history transfers](ReservationFrameCursor.md) preserves a fixed ring ceiling while charging the exact length of each accepted block.
- [Skip the final Zstandard history update](ReservationLastFrameBlock.md) recurses through arbitrary block lists while preserving final tracks and all failure cases.
- [Schedule a standard frame under arbitrary policy](ReservationScheduledSingle.md) preserves window admission, dictionary lookup, checksums and exact size validation.
- [Decode mixed Zstandard frame series](ReservationScheduledFile.md) proves bounded file decoding and strategy independence for arbitrary input bytes.
- [Keep the HTTP window gate independent of occupancy](ReservationFrameProfile.md) separates the transport window from both output credit and measured ring occupancy.
- [Recover raw and run-length writer output](ReservationFramePlain.md) transfers the plain writer theorem and rules out successful shorter decodings.
- [Recover grouped entropy writer output](ReservationFrameEntropy.md) transfers sufficient and insufficient credit results to every certified grouped engine.
- [Recover formatted dictionary frames](ReservationFramePreset.md) preserves dictionary loading and conditional recovery for every successful echo construction.
- [Bound scheduled cells at every live frame position](ReservationFrameLimits.md) certifies occupancy, allocation and serial growth charges under a fixed frame allowance.
- [Count the arrays transferred between blocks](ReservationFrameTraffic.md) extracts a successful execution trace and bounds its cumulative charges.
- [Decode independent Zstandard vectors with and without a content size](ReservationFrameSamples.md) checks fixed external inputs including a three-block stream under two headers.
- [Compose independently scheduled frame series](ReservationFrameSeries.md) preserves heterogeneous strategy choices and arbitrary packetization under a common wire policy.

## Scheduled rolling history for ordinary and Shared Brotli

- [Retain delivered bytes under a fixed Brotli budget](ReservationGrowPrior.md) connects scheduled cells to logical history and both context bytes.
- [Cross a dictionary boundary with spare ring cells](ReservationGrowCross.md) preserves the split between a shared source, earlier output and self-overlap.
- [Preserve recent distances and transformed words](ReservationGrowEffects.md) proves that committing a prepared effect preserves the full alignment relation.
- [Commit one batch at an output boundary](ReservationGrowFlush.md) returns a fresh controller and bank while preserving history and delivered length.
- [Retire Brotli history at terminal syntax](ReservationGrowRetire.md) proves when history, recent distances and pending reservations may all be dropped.
- [Create a schedule from the parsed window](ReservationGrowEnter.md) starts the controller once and carries the same schedule through later syntax states.
- [Read coded instructions without reconstructing the prefix](ReservationGrowInstructions.md) establishes context, command and bit-remainder agreement for scheduled banks.
- [Match every Brotli parser step and progress gate](ReservationGrowSteps.md) transports complete rolling transitions to the independent resumption semantics.
- [Terminate the scheduled packet pump](ReservationGrowPump.md) proves a strict decrease for every recursive read and gates tentative output by credit.
- [Separate end-of-block syntax from accepted fill](ReservationGrowPadding.md) gives a one-byte counterexample to accepting terminal syntax alone.
- [Release terminal history without losing the final decision](ReservationGrowDeliver.md) combines scheduled batch transfer with terminal retirement in one delivery operation.
- [Bound live ring cells and schedule metadata](ReservationGrowSpace.md) separates output-history capacity, logical occupancy, controller metadata and private output.
- [Fuse an output consumer with the scheduled decoder](ReservationGrowConsumer.md) allows a consumer to process delivered chunks without reassembling the full prefix.
- [Recover exact Brotli streams across packet and strategy choices](ReservationGrowDecode.md) proves equality with the complete reader and exact recovery for any certified stream.
- [Bind scheduled history to serialized Shared Brotli dictionaries](ReservationGrowPreset.md) preserves the dictionary grammar, table compilation and stream semantics.
- [Recover every valid ordinary and extended window writer](ReservationGrowWindows.md) bounds the schedule independently of the advertised width when credit is smaller.

## Predict scheduled history costs from one decode

- [Separate packet observations from history charges](ReservationEventLog.md) defines the observable events of a scheduled reader and an independent full-history source.
- [Identify exactly what changes when the schedule changes](ReservationEventIdentity.md) proves packet-level equivalence including byte contents and the complete unread suffix.
- [Infer a history transfer charge from lengths](ReservationEventFee.md) distinguishes growth, destination slots, writes, live cells and transient cells.
- [Reprice a live delivery from another policy's event](ReservationEventQuote.md) proves exact single-step prediction including the zero charge at either inactive endpoint.
- [Reconstruct a complete delivery log](ReservationEventSeries.md) proves one observation per packet across arbitrary successful and unsuccessful inputs.
- [Evaluate alternative policies from one packet log](ReservationEventReplay.md) proves exact policy substitution on ordered delivery records.
- [Combine costs at serial packet boundaries](ReservationEventFold.md) adds events and requests while taking maxima for peak and retained space.
- [Select exactly the nondominated reader policies](ReservationEventFront.md) certifies the frontier over three schedules with all five charges retained.
- [Vary credit without moving successful packet boundaries](ReservationEventCredit.md) proves a sufficient condition for reusing every prefix observation at a new budget.
- [Compute a different budget's full frontier](ReservationEventBudgets.md) lifts accepted-event stability to each candidate's history charge.
- [Move coded-output validation before mutation](ReservationEventValidate.md) extends the checked speculative reader to banks with partial occupancy.
- [Carry a single opening flag through the step](ReservationEventOpening.md) separates initialization from the general commit-after-validation path.
- [Refine a validation-first loop to the simple pump](ReservationEventDriver.md) proves termination and exact result equality of the executable fast path.
- [Record output and allocation charges in one pass](ReservationEventMeter.md) proves the instrument cannot alter the returned output or projected log.
- [Certify the per-workload menu from one accepted meter run](ReservationEventMenus.md) connects the observable recording's success to the credit and policy substitution theorems.
- [When output credit changes the preferred Brotli schedule](ReservationEventCorpus.md) compares separately certified allocation frontiers on complete Canterbury workloads.

## Avoiding overwritten history writes

- [Separate cursor motion from ring occupancy](ReservationCompactCount.md) proves which parts of a ring update depend on prior occupancy.
- [Advance past dead writes without loading their bytes](ReservationCompactCursor.md) jumps to the correct write address using the discarded length.
- [Recover every physical slot through backward lookups](ReservationCompactIndex.md) proves cell-array equality from a full history and a shared cursor.
- [Prove erasure of old contents and occupancy](ReservationCompactFull.md) identifies precisely what a complete cyclic overwrite forgets.
- [Drop exactly the overwritten input prefix](ReservationCompactErase.md) proves physical equality between a shortened list update and full replay.
- [Start an array fold at the first surviving byte](ReservationCompactArray.md) implements the physical update without building a suffix array.
- [Attain the sharp single-cell write bound](ReservationCompactOptimal.md) proves an optimal worst-case request count for a fixed mutable array.
- [Replace the stable batch update under exact equality](ReservationCompactBatch.md) preserves slot allocation, controller state and the complete ring representation.
- [Price a clipped transfer exactly](ReservationCompactRequests.md) identifies the saving and the cost components that cannot change.
- [Bound cumulative requests by clipped volume](ReservationCompactVolume.md) limits a sequence of transfers even if the input contains very large packets.
- [Substitute shortened transfers at live Brotli boundaries](ReservationCompactDelivery.md) preserves terminal retirement and each active parser variant.
- [Consume a shortened ring from the oldest live byte](ReservationCompactReentry.md) preserves every output consumer across later copies and arbitrary packetization.
- [Predict the shortened reader's actual writes](ReservationCompactBill.md) derives the new per-event bill using only the previous price.
- [Translate observed excess into an exact saving](ReservationCompactDifference.md) ties the measured excess column to the difference between two executable readers.
- [Recover full ordinary and Shared Brotli streams](ReservationCompactRecovery.md) proves complete decoding and dictionary recovery under the shorter update.
- [Produce legal streams with arbitrary nonterminal packet size](ReservationCompactWire.md) constructs a family with a fixed positive first payload, a free second payload and a terminal marker.
- [Prove the three delivery events from the wire](ReservationCompactEvents.md) fixes the first payload at the actual window size.
- [Exhibit an unbounded additive history-write gap](ReservationCompactGap.md) gives an accepted-file witness for every number of skipped writes.
- [Characterize exactly when a stable suffix helps](ReservationCompactTrigger.md) removes the need to forecast a new reservation to test eligibility.
- [Prove the one-write Zstandard limit](ReservationCompactZstd.md) rules out material savings from this change for ordinary per-block Zstandard delivery.
- [Preserve full Zstandard series decoding](ReservationCompactFrames.md) applies the exact update to every nonterminal output of the frame reader.
- [Locate the DEFLATE token-count threshold](ReservationCompactTokens.md) gives a workload-specific necessary bound for compact delivery.
- [Decode full DEFLATE streams with shortened transfers](ReservationCompactInflate.md) substitutes the physical update beneath grouped expansion and the suffix-preserving parser.
- [Preserve gzip and zlib around the compact DEFLATE reader](ReservationCompactWrappers.md) keeps wrapper validation and suffix contracts unchanged.
- [Price a DEFLATE transfer without materializing alternate output](ReservationTokenInvoice.md) recovers output length and both physical capacities from the token sizes and prior position.
- [Simulate all nonterminal DEFLATE transfers](ReservationTokenMeasurements.md) relates the list of actual transfer records to a length-only forecast.
- [Reuse a successful DEFLATE parse across the entire settings grid](ReservationTokenReport.md) separates token legality from the choice of schedule and delivery width.
- [Qualify compact decoding and count useful DEFLATE transfers](ReservationTransferCorpus.md) checks all five codec families and keeps each workload's schedule frontier.

## Scheduled extraction of continued Shared Brotli channels

- [Retain only unread bytes leaving the decoder ring](ContainerRollingQueue.md) separates a continued stream's queue from its still-addressable history.
- [Use clipped output intervals across preview boundaries](ContainerRollingIntervals.md) defines a single ordering for committed, requested and pending output.
- [Keep the union of pending output and live history](ContainerRollingSpill.md) proves the update to the overflow queue and its exact logical storage count.
- [Read a delivery interval without flattening the history](ContainerRollingTape.md) maps chronological interval indices to backward tape addresses.
- [Show that a coded instruction preserves the oldest readable position](ContainerRollingOrigin.md) distinguishes issue preparation from a history delivery.
- [Preserve the source interval through a full feed](ContainerRollingFeedOrigin.md) extends the origin proof to headers, metadata, bodies, pauses and termination.
- [Determine the exact source suffix after delivery](ContainerRollingRetire.md) proves when a live ring must evict bytes and when terminal retirement drops them all.
- [Preserve pending literal visibility and prior claims](ContainerRollingPreview.md) handles output that is visible before the next parser commit.
- [Link a scheduled channel to the original full-history cursor](ContainerRollingAccount.md) keeps one absolute allowance over a sequence of container chunks.
- [Extract the exact new portion and prepare the next queue](ContainerRollingPortion.md) recovers both the bytes returned now and all older bytes needed later.
- [Execute a scheduled keep-decoder continuation](ContainerRollingStep.md) proves correspondence of successful output, failure and residual budget.
- [Distinguish completed syntax from a closed channel](ContainerRollingClose.md) keeps surplus bytes, invalid fill and unpaid output observable through retirement.
- [Count exactly the union of retained history and committed debt](ContainerRollingUnion.md) bounds live payload bytes and spare array capacity separately.
- [Bound interval reads and reversals across a channel](ContainerRollingQueueWork.md) charges newly extracted bytes and tracks the potential in reversed storage.
- [Retain the right decoder across resource transitions](ContainerRollingSetup.md) preserves reset, dictionary assembly and repeat metadata restrictions.
- [Match every content codec and outstanding debit](ContainerRollingCodecs.md) preserves decoded bytes for raw, ordinary, shared and continued content.
- [Preserve resource collection at every physical chunk](ContainerRollingMachine.md) carries the decoder refinement through the container state machine.
- [Produce identical archives and remaining credit](ContainerRollingExport.md) refines the checked sink's complete payload fold and export.
- [Stream Shared Brotli archives with disjoint decoder storage](ContainerRollingPackets.md) preserves all file results, both resource limits and arbitrary input cuts.
- [Bound the channel at every delivered prefix](ContainerRollingPrefix.md) requires only successful processing through the observed chunk.
- [Prove that changing channels cannot discard pending claims](ContainerRollingReset.md) carries both queue potentials through codec setup.
- [Price the transfer work of a physical chunk](ContainerRollingLedger.md) bounds the two observable byte movements independently.
- [Cancel intermediate transfer debt across the archive](ContainerRollingTotal.md) proves the accounting fold preserves the ordinary machine projection.
- [Bound successful channel movement by the archive's actual debit](ContainerRollingInvoice.md) connects the amortized charge proof to the packetized entry point.
- [Test continued delivery with independent Brotli payloads](ContainerRollingCorpus.md) checks the new archive reader under current, window-delayed and completely deferred claims.

## One compression run divided among jobs

- [One compression run divided among jobs](ParallelJobs.md) proves chained and token-level joins, speculative parses that reproduce the serial parse, and fragment writes in any completion order.

## One stream decoded by many workers

- [One DEFLATE stream decoded by many workers](ParallelDecoding.md) proves that symbolic chunks in two byte planes, windows from any prefix scan and any set of start positions give the serial decoder, and bounds the time of the schedule.

## One Brotli stream written and read by several workers

- [One Brotli stream written and read by several workers](ParallelBrotli.md) proves that segments with a canonical finder join to the serial stream, that meta-blocks without literal contexts are read before the output in front of them, that an encoder can write all segments behind the first one in this way, that stripes with claims about the output in front of them keep literal contexts and never change the result of the decoder, and that the waiting copies cost a ceiling only in one serial pass.
