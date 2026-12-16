# Ode Crucible Report: `crucible30-ode2-workshop-c651`

**Workshop delivered sooner, chiefly on problems both workflows solved.** Across all 36 assignments it cut the average capped wait from 615.60 to 575.19 seconds and delivered 12 libraries instead of 10. In nine pairs both succeeded. Workshop was faster in eight of those nine. Those nine pairs account for 1,447 of the 1,455 net seconds saved. That is stronger evidence for faster iteration than for a broad increase in the range of problems a cOder can solve.

**The most valuable exception was Huffman.** After no successes in 108 fresh-program sessions in Crucibles 19–27, Astra delivered the first complete pure Ode 2.0 solution for this task on x86-64. Its 23rd submission passed with 4.76 seconds left. It barely moves the average, but it establishes feasibility. A single number would miss that distinction.

**The largest experimental defect was ours.** The Workshop asked the library packer to export private helpers. It rejected 244 of 518 helper requests because of their calling convention. In an offline replay, 70 of the 102 distinct blocked checks passed both verifiers as private helpers. Sol encountered this problem much more often than Astra. The original scores stand. The replay does not tell us how the cOders would have responded to different feedback.

[Design and frozen inputs](prereg-crucible30-ode2-workshop-c651.md) · [Results](results-crucible30-ode2-workshop-c651.md) · [Machine-readable records](results-crucible30-ode2-workshop-c651.json)

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)

Batch asked for a complete source file on each attempt. Workshop kept an editable source file and let the cOder decide when to inspect code, probe examples, prove individual functions, or submit the whole program. Both started from the same task, not a previous solution. Neither had a submission limit. A library counted only when its chosen contract, full code coverage, embedded proof, Lean and Rust verdicts, and native tests all passed by the deadline.

The upper graph shows every delivery at its actual time. Each lower row compares the same model, task, target and access to notes. A square or circle in the separate Miss column is not a measured delivery time.

![Cumulative deliveries and 13 matched pairs with at least one delivery](delivery-crucible30-ode2-workshop-c651.svg)

### Time to a working library

A miss counts as 720 seconds. The columns count complete deliveries by each time, out of 36 assignments per workflow.

| Workflow | Mean wait | 120 s | 300 s | 600 s | 720 s | Late passes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| batch | 615.60 s | 0 | 4 | 10 | 10 | 1 |
| workshop | 575.19 s | 4 | 8 | 9 | 12 | 0 |

Mean seconds saved per assignment by the Workshop: +40.41.
Pairs delivered on time: both 9, batch only 1, Workshop only 3, neither 23.

The two sessions in each of the 36 pairs started in the same recorded UTC second. The session clock was monotonic. Waiting for two seats was outside the clock. The clock included preparing the prompt, model calls, local edits, tool queues, compilation, proof discovery, both audits and the native test. A miss, including an early provider refusal, costs the full 720 seconds. Charging a fast failure its actual duration would reward giving up.

We recomputed the score from the 72 session records and checked the assigned task contracts, targets, note modes, successful source snapshots, delivery times and on-time flags against the results file. The run used 3,950.90 seconds of wall time and $95.4419 in recorded API charges. The spending guard did not intervene. The six reference controls were run fresh before generation. All matched both verifiers and passed the native cases on both targets: 26 for X25519, 50 for frame decode and 56 for Huffman.

### Where the difference came from

Each block below partitions the same 36 pairs. Wait is in seconds per assignment, including misses. A positive saving favors Workshop. The two targets are different hardware, not independent replications of the same program.

| Group | Pairs | Batch delivered | Workshop delivered | Batch wait | Workshop wait | Seconds saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All | 36 | 10 | 12 | 615.60 | 575.19 | +40.41 |
| Astra | 12 | 6 | 9 | 535.50 | 386.73 | +148.76 |
| Haiku | 12 | 0 | 0 | 720.00 | 720.00 | +0.00 |
| Sol | 12 | 4 | 3 | 591.30 | 618.84 | -27.54 |
| Frame | 12 | 8 | 7 | 449.41 | 412.96 | +36.45 |
| Huffman | 12 | 0 | 1 | 720.00 | 719.60 | +0.40 |
| X25519 | 12 | 2 | 4 | 677.40 | 593.02 | +84.38 |
| ARM64 | 18 | 4 | 5 | 635.58 | 593.23 | +42.35 |
| x86-64 | 18 | 6 | 7 | 595.62 | 557.15 | +38.47 |
| Index | 18 | 5 | 6 | 626.63 | 613.34 | +13.29 |
| Inline | 18 | 5 | 6 | 604.57 | 537.04 | +67.52 |

Workshop delivered first in 11 pairs and batch in two. The median paired difference was zero because both missed in 23 pairs. Counting distinct task/target combinations with at least one success gives five of six for Workshop and three of six for batch. The average saving of 40.41 seconds was 6.56% of the batch wait. At ten minutes batch led by one delivery; by twelve minutes Workshop led by two. The time score rewards earlier delivery throughout the window rather than just the order at its endpoint.

The four pairs that differed on completion contributed only **7.43 seconds net**. Two Workshop-only X25519 deliveries saved 397.39 and 82.74 seconds, Huffman saved 4.76, and the batch-only frame delivery saved 477.46 the other way. The batch X25519 result at 728.27 seconds is a valid proof and test pass but a miss by 8.27 seconds. Its entire 5.05-second native call was shorter than the overrun. A deadline is not a proof rule.

The following table splits the waiting-time difference by paired outcome, using full precision before rounding. This decomposition is a description of this run, not a rule for selecting favorable pairs.

| Paired outcome | Pairs | Total seconds saved by Workshop |
| --- | ---: | ---: |
| Both delivered | 9 | +1,447.28 |
| Only one delivered | 4 | +7.43 |
| Neither delivered | 23 | 0.00 |
| Total | 36 | +1,454.71 |

**Provider refusals.** Two Sol Workshop sessions ended at the provider, not in Ode: x86-64 Huffman with inline notes after 78.49 seconds and ARM64 frame decode with the index after 311.30 seconds. Neither had submitted a whole program. These account for one double miss and the only batch-only pass. Dropping both complete pairs as a sensitivity check gives 12 versus 9 deliveries in 34 pairs and 56.83 seconds saved per assignment. Sol alone then ties 3–3 and saves 14.70 seconds per assignment across ten pairs. This does not establish what would have happened with another provider. There were no native or verifier disagreements.

**Notes.** Of 18 pairs offered the index, both cOders read files in 13, only Workshop did in four, and neither did in one. The four differences were all Haiku sessions. Having the index is a controlled assignment; choosing to read is not. The 67.52-second advantage with inline notes versus 13.29 with the index is not a reason to mandate either. In particular the batch-only frame pass sits in the index group. Workshop gained one delivery in each group.

### What got faster?

The next table sums the nine pairs where both delivered. All nine Workshop sessions spent less time in API calls and emitted fewer completion tokens. But they spent **more** total time in the tools. The quantities come from different stages. An API second includes provider processing, waiting and transport, not just model deliberation. Completion tokens can include reasoning. Input tokens include repeated context and may be cached. The tool column includes local work, pack and the primary audit; the second audit ran concurrently. The native call includes setup and any relay. Do not add parallel durations as though they ran one after another.

| Recorded quantity in nine shared deliveries | Batch | Workshop |
| --- | ---: | ---: |
| Elapsed seconds to delivery | 3,199.07 | 1,751.80 |
| API seconds | 2,691.09 | 1,169.66 |
| Tool seconds | 492.84 | 565.68 |
| Of which whole-program pack | 484.69 | 286.61 |
| Of which Workshop local tools | 0 | 270.81 |
| Native harness seconds | 14.49 | 15.07 |
| API turns including note requests | 51 | 185 |
| Input tokens | 1,592,788 | 6,105,859 |
| Completion tokens | 268,570 | 71,796 |
| Whole submissions | 47 | 37 |
| Recorded cost | $11.24 | $9.21 |

Workshop typically did **more work before the first submission**. In eight of these nine pairs its first whole pack finished later than batch's. Summed over all nine, the time to that point grew from 835.97 to 1,217.87 seconds. In return it spent 1,521.43 fewer seconds on API calls overall and generated 73% fewer completion tokens. Repeating a small edit instead of regenerating the whole program is a plausible explanation. The experiment did not vary editing, helper access, caching and instructions separately, so it cannot identify their individual effects. Nor does it show that the language itself became easier to think about: both workflows used the same language.

**Cost reverses the conclusion if we look only at winners.** Across *all* assignments, batch cost $40.21 and Workshop $55.23, a 37% increase. Charging failures too, that is $4.02 versus $4.60 per on-time delivery. On the nine shared deliveries alone, Workshop looks cheaper. The unsuccessful searches matter. Both the time and cost results belong in a decision about deploying this workflow.

### What the three models did

**Astra:** nine deliveries in 12 Workshop sessions versus six in batch. Astra was earlier in every pair in which either session delivered. Its mean wait fell by 148.76 seconds. Its four Workshop X25519 programs all passed on their **first whole submission**, but each used 10–13 local proof attempts first. They spent 41.74 to 486.05 seconds in local tools. Batch did not receive the same opportunity to work on a helper alone. Astra also supplied the four frame deliveries near the 100-second mark. Without Astra the mean difference across the other 24 pairs favors batch by 13.77 seconds. The aggregate gain is not a property of every model.

**Sol:** three Workshop deliveries versus four in batch. In the x86-64 frame pair with indexed notes, Workshop took 661.02 seconds against 533.28. It made 67 local proof requests and 21 whole submissions. It spent 38.82 fewer seconds in API calls but 165.94 more seconds in tools. Of 345 Sol helper requests across the study, 203 encountered the export defect. We should not read Sol's score as a clean measurement of its ability to decompose a program.

**Haiku:** no delivery in either workflow. Its Workshop sessions issued **no targeted line edits and no helper proof requests**. They wrote complete files instead. We replayed the saved responses through the action parser. All 1,525 rejected Haiku replies began with prose. Only 35 contained a fenced Ode block. A simple word search found 1,518 mentioning time, seconds or budget and 1,207 mentioning a stub, skeleton or placeholder. Eleven of the twelve sessions started with a rejected action. These are text counts, not evidence about internal reasoning.

The problem was deeper than formatting. Of 760 accepted Haiku Workshop submissions, 743 repeated identical source from the same session. There were just 17 distinct file snapshots summed across its twelve sessions. The frame and Huffman drafts generally wrote zeros and returned the error code. The X25519 drafts included a zero output, an empty body and an attempt to call the specification as executable code. Ignoring prose before code would not turn those programs into implementations. Batch also had no Haiku success, despite 560 source submissions. The time-only design exposed a failure mode that a five-attempt study could have concealed: a cheap loop of non-progress can generate a very large body of apparent evidence.

The next table counts activity, not independent trials. A Workshop submission is both an action and a grading round, and its API time is counted only once. The archive has 1,744 round records: 1,728 submitted files, 14 batch replies without code and two Workshop API errors. There were 30 more replies that arrived after their clocks closed. No recorded round or action ended at the token limit. The archive lacks finish metadata for late replies.

| Activity | Astra | Sol | Haiku |
| --- | ---: | ---: | ---: |
| Batch files submitted | 71 | 83 | 560 |
| Workshop files submitted | 108 | 146 | 760 |
| Workshop distinct files, counted within session | 90 | 111 | 17 |
| Workshop line replacements | 360 | 450 | 0 |
| Workshop helper checks | 173 | 345 | 0 |
| Helper checks shown in the live run | 55 | 29 | 0 |
| Workshop rejected actions | 2 | 87 | 1,525 |

All 24 Astra and Sol Workshop sessions used both targeted edits and helper checks. Only eight assembly inspections and no explicit probe requests occurred. This does not include concrete probes run automatically inside pack. Of 3,161 Workshop actions, 1,614 were rejected, 1,014 were submissions, 518 were helper requests, eight were assembly requests and seven displayed the file. The model and tool interface are part of the system being evaluated.

### Reuse, setbacks and recovery

Ten batch and seven Workshop deliveries came after a failed whole submission. Five other Workshop sessions delivered on the first whole submission. Every on-time winner recorded at least one primary cache hit. This counts reuse of proof work, not a second independent success. A cache hit does not excuse checking the final binary. Each session started with an empty private cache.

We compared names in the primary search records of successive whole submissions. A function counted as past a stop only when the producer completed its stage or reused its proof, not when a secondary probe visited it. We found a previously completed name later selected as a stop in three batch and five Workshop sessions, including one winner in each group. A name can acquire new code or a different contract. These are signs of revisiting earlier work, not proof that a specific valid certificate became invalid. The evidence does not establish a lower regression rate for Workshop.

Across all sessions, 863 whole submissions repeated a previous source digest in the same session. Their pack calls cost 2,511.39 summed seconds. This is **not** a predicted speedup: eliminating work changes subsequent decisions, some repeats followed a search limit, and parallel session times overlap. The new harness reports a repeated definite stop without doing that same operation again. It does not turn a failure into a pass.

### The 36 comparisons

Times are seconds to a strict delivery; a dash is a miss. A late pass and a provider refusal have explicit labels. Each row uses one task, model, target and note assignment. Positive seconds favor Workshop. The full recorded outcomes are in the appendix.

| Task | Model | Target | Notes | Batch | Workshop | Seconds saved |
| --- | --- | --- | --- | ---: | ---: | ---: |
| Frame | Astra | ARM64 | Index | 305.51 | 98.55 | +206.95 |
| Frame | Astra | ARM64 | Inline | 444.62 | 104.61 | +340.01 |
| Frame | Astra | x86-64 | Index | 252.36 | 102.92 | +149.44 |
| Frame | Astra | x86-64 | Inline | 174.72 | 103.30 | +71.42 |
| Frame | Haiku | ARM64 | Index | — | — | +0.00 |
| Frame | Haiku | ARM64 | Inline | — | — | +0.00 |
| Frame | Haiku | x86-64 | Index | — | — | +0.00 |
| Frame | Haiku | x86-64 | Inline | — | — | +0.00 |
| Frame | Sol | ARM64 | Index | 242.54 | Provider | -477.46 |
| Frame | Sol | ARM64 | Inline | 367.85 | 155.15 | +212.70 |
| Frame | Sol | x86-64 | Index | 533.28 | 661.02 | -127.74 |
| Frame | Sol | x86-64 | Inline | 191.99 | 129.93 | +62.06 |
| Huffman | Astra | ARM64 | Index | — | — | +0.00 |
| Huffman | Astra | ARM64 | Inline | — | — | +0.00 |
| Huffman | Astra | x86-64 | Index | — | 715.24 | +4.76 |
| Huffman | Astra | x86-64 | Inline | — | — | +0.00 |
| Huffman | Haiku | ARM64 | Index | — | — | +0.00 |
| Huffman | Haiku | ARM64 | Inline | — | — | +0.00 |
| Huffman | Haiku | x86-64 | Index | — | — | +0.00 |
| Huffman | Haiku | x86-64 | Inline | — | — | +0.00 |
| Huffman | Sol | ARM64 | Index | — | — | +0.00 |
| Huffman | Sol | ARM64 | Inline | — | — | +0.00 |
| Huffman | Sol | x86-64 | Index | — | — | +0.00 |
| Huffman | Sol | x86-64 | Inline | — | Provider | +0.00 |
| X25519 | Astra | ARM64 | Index | Late 728.27 | 637.26 | +82.74 |
| X25519 | Astra | ARM64 | Inline | — | 322.61 | +397.39 |
| X25519 | Astra | x86-64 | Index | 585.69 | 185.11 | +400.57 |
| X25519 | Astra | x86-64 | Inline | 343.06 | 211.20 | +131.86 |
| X25519 | Haiku | ARM64 | Index | — | — | +0.00 |
| X25519 | Haiku | ARM64 | Inline | — | — | +0.00 |
| X25519 | Haiku | x86-64 | Index | — | — | +0.00 |
| X25519 | Haiku | x86-64 | Inline | — | — | +0.00 |
| X25519 | Sol | ARM64 | Index | — | — | +0.00 |
| X25519 | Sol | ARM64 | Inline | — | — | +0.00 |
| X25519 | Sol | x86-64 | Index | — | — | +0.00 |
| X25519 | Sol | x86-64 | Inline | — | — | +0.00 |

## 2. Ode Toolchain Behavior (Steps 1–8)

### The last four seconds of the Huffman task

The [task](tasks/zstd_huffman_literals.json) is a bounded Zstandard Huffman compressed-literals decoder, not a full Zstandard library. The contract covers direct and FSE-compressed weights, one or four streams, up to 512 decoded bytes, padding, and rejection. The native examples are a separate test, not a substitute for the contract. The 0/108 figure is the sum of 12 fresh attempts per study in Crucibles 19–27. It is historical context. There was no time-matched control in those studies.

Astra on x86-64 with indexed notes made 36 Workshop actions: ten helper attempts, one display, two rejected edits and 23 whole submissions. Two isolated helpers, `weights` and `mbv`, reached `shown`. Across the session the cOder sent 83 line replacements. The first full submission came about 226 seconds in. It needed another 489 seconds to deliver. The table shows selected steps from the primary search. An attempt that reached the entry could still be followed by another that stopped back in a helper.

| Submission | What happened |
| ---: | --- |
| 1 | Register allocation stopped compilation. |
| 2–3 | The `goodhdr` proof stopped. The second file repeated the first of these two. |
| 4–5 | An argument limit, then a rank bound, stopped the attempts. |
| 6–12 | Several stops at the entry and one at `accepted_size`. |
| 13–15 | The cOder isolated the size property in `four_size`. |
| 16–19 | A bound at the call and further failures in `four`. |
| 20–22 | The entry remained. The last sample compared the decoded size with 6. |
| 23 | 68 of 69 primary function records came from the session cache. The producer searched for the last one. Both verifiers accepted the actual object and all 56 native cases passed. |

The last edit moved one call inside a conditional. In the following excerpt, `src` is the input, `r` is the accepted size and `out` is the output. This is the section reached after the single-stream path returns.

```diff
-    let minus = four_size(src)
-    if r < 6 { return reject(out) }
+    if r < 6 {
+        let minus = four_size(src)
+        return reject(out)
+    }
     four(buf,src,p,nw,lw,mb,bs,r)
```

Why call a function whose return value is not read? Its contract relates two facts. `four_size` returns a value in `0..1` (exclusive upper endpoint, hence zero), and that result equals 1 if a valid four-stream header has decoded size below 6, otherwise 0. The [header specification](tasks/zstd_huffman_literals_spec.ode) rules out that combination. The helper proves it. The location of the call determines which path facts are available to the proof.

We tested this interpretation after the run, without another model call. We kept the registered revision, target, entry, specification, contract and proof settings, and started each producer with its cache disabled. These are outcomes for these sources and settings, **not** claims that a different proof cannot exist.

| Source replay | Result |
| --- | --- |
| Submission 22, call before the guard | `no proof found`: search limit at the call, sampling the comparison of size with 6. |
| Submission 23 with the call removed | `no proof found`: a comparison remained at the return through `reject`. |
| Submission 23 as delivered | `shown` by both verifiers. The complete object matched the live one byte for byte. |

The edit thus did more than delete work. It gave the proof a fact at a useful boundary. The cOder found that boundary. We have no evidence that automatically moving calls is a good general compiler strategy.

The final pack finished at 708.032 seconds. Delivery followed at 715.236 seconds. The object has 69 functions, 4,606 instructions, 16,935 code bytes and 892,343 embedded proof bytes. Both checks covered all the code for the expected contract `lzierzml643b5wpyq3gupphgbi2ommitfpaumew2srjkexbui2qq`. The result establishes feasibility under this workflow. Simply cutting this recorded history at five submissions would also lose the Sol frame pass at submission 21. That is **not** an estimate of how the cOders would have behaved if told they had five attempts.

### The Workshop was testing some helpers against the wrong interface

The most consequential defect concerned the `PROVE` action. A private Ode function can use registers and preservation promises appropriate to its caller. Workshop asked `pack` to make the function the exported entry. The packer correctly refused a private calling convention for an external C entry. **The harness asked the wrong question.** This is not evidence that either verifier accepted a bad program.

We kept the exact saved sources, not the final version of each helper. We grouped the local checks by task, target, source digest and function. Repeated requests on the same bytes count once in the distinct column. We replayed the selected function with its actual local dependencies using `check --as-helper --verifier both`, with no proof cache. Each verifier received the same table, statement and proof. The exercise checks a helper contract, not the customer's entry or the native test suite.

The first two columns count original requests and distinct saved checks. The last three partition the distinct checks after correcting helper selection. These groups cover the export and slot diagnostics plus every original positive helper check, not every kind of helper failure.

| Reason for inclusion | Requests | Distinct | Shown | No proof found | Allocation stop |
| --- | ---: | ---: | ---: | ---: | ---: |
| Private convention refused at export | 244 | 102 | 70 | 32 | 0 |
| Argument slot limit | 14 | 12 | 4 | 7 | 1 |
| Originally shown as a standalone entry | 84 | 84 | 83 | 0 | 1 |

For the first row, 60 of 76 distinct Sol checks and 10 of 26 Astra checks passed. Counting repetitions, those 70 represent 197 of the 244 requests. Neither figure is a prediction of additional complete programs. A correct response on the first request could have changed the entire later history. The 244 requests occurred in 14 sessions and consumed 1,154.15 seconds of replies and 259.50 seconds in tools, summed across sessions. Those are costs observed, not savings forecast. A real helper proof can cost *more* time than an immediate export rejection.

One previously positive `header` check did not have a free register for `bp` in the private context. That illustrates the problem in both directions: a proof under the C convention is not a proof that the intended private allocation works. Conversely, a C export refusal is not a failure to prove a private callee. A register error in a different function outside the selected call tree also blocked some early selections. The corrected source check still parses the module but compiles the selection and follows the actual call edges. It neither requires machine code for every other draft nor skips a callee. The entry path still requires the C ABI and both verifiers.

### A field-layout bug and a separate proof limit

Sol wrote a local `r: Limbs` inside a loop and later a different `r: Fe` outside it. Three x86-64 X25519 attempts stopped on `r.l0` inside the loop. The type pass knew the blocks, but lowering looked up the last declaration with that name in the whole function. In the original tool, renaming just the inner binding let the source compile. The fix keeps the type and layout with the declaration and scopes the lowering environment. With the original spelling, all three now reach a later proof question in `reduce_pack`. No complete solution was claimed.

Tests on both targets use two structs with the **same field name at different offsets**, compare the emitted object bytes to a version with distinct names, and include a loop that reads a field after a contracted call. A wrong return produced a concrete counterexample. A different limit remains: a helper's field value can be present as a specification call without being available as a numerical equality at return or a loop step. In reduced examples, exact constants 11 and 7 exposed that limit. A field bounded to the single value zero gives an arithmetic control case that both verifiers accept. We kept both the earlier failures and the positive controls as tests. We did not add a verifier rule.

### Why the headline failure categories can mislead

There were 1,721 rounds without a technical pass, grouped into 258 signatures. A signature is not a program, a root cause or a unique edit. Two comparison signatures account for 759 rounds, 748 of them from Haiku. Of the 1,378 rounds classified as arithmetic requests, 1,131 were from Haiku. Looking at those frequencies alone could easily lead us to build the wrong solver. An implementation that always rejects a valid frame may first be asked about a specification comparison, not told that it omitted decoding.

The leading tool question and the reason for stopping are different. There were 1,419 ordinary proof stops, 107 limits and three concrete counterexamples. The other rounds include source and reporting failures. A limit may sample a question that has an answer. There is no justification here for increasing the global search budget, adding a machine branch, or treating a sampled question as the cause.

The six longest whole-program pack calls were all batch X25519 attempts. The two largest were 362.21 and 236.40 seconds. On the former, one `ladder` attempt took about 326 seconds and reported 479,093 arithmetic work units. On the latter a `zdouble` attempt took 206.4 seconds and reported 40,020,223 units. The ranking by arithmetic work is not the ranking by time. The pack queue reported zero seconds at its measured precision. That does not exclude CPU contention.

We also replayed those six submissions and the remaining specification-search sample with the producer cache off. We recorded the submitted proof lines on each call to the incremental session and counted repeats of the exact prefix within that same session. Each repeated prefix gave the same answer. The counts below cover the named function only, summed over its attempts. They are not the number of instructions, distinct mathematical goals, or requests actually sent to a verifier process.

| Model, target, notes | Task and workflow | Submission | Function | Requests | Exact repeats |
| --- | --- | ---: | --- | ---: | ---: |
| Sol ARM64 inline | X25519 batch | 3 | ladder | 7,673 | 2,501 |
| Astra ARM64 inline | X25519 batch | 4 | zdouble | 2,508 | 17 |
| Sol ARM64 index | X25519 batch | 6 | ladder | 6,885 | 179 |
| Astra ARM64 index | X25519 batch | 4 | product | 8,220 | 701 |
| Sol x86-64 index | X25519 batch | 3 | product | 8,328 | 701 |
| Sol x86-64 index | X25519 batch | 5 | product | 8,226 | 676 |
| Astra ARM64 inline | Huffman Workshop | 14 | entry | 5,286 | 2,876 |

All seven still reached limits. Repetition varied from 0.7% at `zdouble` to 54.4% at the Huffman entry. The session can already answer some requests from saved state. A repeat is therefore not a measure of wasted seconds. The evidence supports investigating repeated **expensive** requests separately from arithmetic-heavy ones. It does not support increasing every limit or adding a general search heuristic.

### What shipped after measurement

The study used `14562d9` after the initial registration and clock amendment (`026619e`, `76cdfe0`). The first dry run correctly stopped at a missing explicit zero for optimization rounds. No model produced a candidate during that dry run. None of the following fixes at `01a522d` received retroactive credit.

- **Steps 1–2:** six fresh reviews before launch. Corrected handling of inline refusal text and ambiguous file requests; clarified join scope and disjunction. The study deliberately compared two ways of working with one language, not different language versions.
- **Steps 4–5:** separated tool actions, note requests, whole submissions, provider errors and late replies. Do not count the same `SUBMIT` twice. Record local and seat queues separately and time the parallel audit phase. Retain a short recent action log and counts for older turns. Each session remembers its last definite failure for the same operation and identical source, not a proof, a limit or a provider failure. A cOder can explicitly stop at full time penalty. The effect on future model behavior is not measured here.
- **Step 6:** no change to proof acceptance. We independently checked all 23 actual objects against the task IDs. We rebuilt them without proof caching from the exact passing sources on the registered toolchain, and again with the fixes. All 23 complete objects matched byte for byte in each replay. All six reference builds also passed both verifiers. The native results refer to the recorded runs; rebuilding is not another native trial.
- **Steps 7–8:** fixed private helper selection, local layout scope and misleading diagnostics. A store that must lie beyond a previously written prefix can require `offset >= 256`, quite apart from fitting in its allocation. The new replay shows the active boundary. Four archived cursor stops now give the actual negative change in elements. A named output definition can still put a list in a scalar position: the old blanket recommendation to name it was false. Argument-limit messages show expanded slots, and the source report no longer presents a function-wide allocation map as evidence about a single instruction. Summary mode avoids sending full query transcripts to a harness that discarded them. We make no speed claim for this change.
- **Checks:** 404 suite tests passed, three skipped. The focused run passed 130 tests, the two-target instruction matrix passed six, and the soundness checks passed three. We also replayed 14 saved stops, including the three field cases, and checked all five rounds originally labeled `other`. Four now map to written-range errors and one to an element-shape restriction. The original results file retains the original labels.

## 3. Ode Language Learnings & Step 9 Residual Failure RCA

### Development speed is not library speed

All seven technically passing X25519 programs, including the late one, compute the ladder separately for its eight scalar output projections, sometimes through wrappers. The [specification](tasks/x25519_spec.ode) and reference also expose those projections. One ARM64 submission computes four inverse words in one loop, while another computes them separately. That is evidence that a shared proof is possible in at least one important subproblem. It is not a measurement of the cost of combining the whole ladder.

The frame task is the bounded Raw/RLE case with skippable frames, optional checksum, 256 output bytes and error length 257, not an arbitrary Zstandard frame. Several passing implementations revisit blocks for individual output positions. The winning Huffman implementation can rebuild weight information while finding a symbol. Its result is an important working decoder, not evidence that this is a good throughput strategy. The reference materializes reusable tables. Native harness duration includes setup, linking or relay and test execution; no cycle claim follows from it.

### What remains a rule or design decision

A 52-byte helper output in the stack frame does not fill whole eight-byte cells. A run of 64 eight-byte elements does not match a promise expressed as 512 one-byte elements just because the byte totals agree. A loop can hold a symbolic field value without the numerical equality needed by a subsequent scalar proof. These are different boundaries. None is permission to weaken the customer's contract. Changing the memory model or what a proof may establish requires separate design and soundness work. The experiment does not establish how many final passes any such change would recover.

### Decision and next test

Use the Workshop for further development, especially with Astra. Keep the complete-file loop as a live control. Do not declare the general problem solved: 23 pairs still missed twice, Sol encountered a tool defect, Haiku barely used the editing protocol, and only three tasks were tested. One sample per combination cannot establish a stable ranking. Variation in model service, access to prior examples and hardware contention all remain possible influences.

**Next isolate the value of private helper feedback.** Give both groups the same editing workspace and submission gate. Let one group check helpers locally with the corrected convention; the other can edit and submit but receives no local helper verdict. Pair model, target, task and notes as before. Keep the same clock and a separate count of delivered tasks. Include a fresh task before generalizing. This would test whether the next large gain is better proof boundaries or simply avoiding complete rewrites. It would not yet test pre-delivery caller proofs or parallel teams. No new experiment is included in these results.

### Evidence, scope and reproduction

The published results contain the cell records needed for the time comparison. Recompute the curve, pairing and deadline score from this directory using the following code. The submission and action traces, sources, raw replies, native logs and object files used for deeper diagnosis reside in the experiment archive; the summary alone cannot reproduce those analyses. The study was not a blind grading exercise: the primary outcome was determined mechanically before analysis.

```python
import json
from pathlib import Path
import workshop

run = 'crucible30-ode2-workshop-c651'
results = json.loads(Path(f'results-{run}.json').read_text())
score = workshop.measure(results['cells'])
assert score == results['paired_outcomes']
print(workshop.format_score(score))
```

## Appendix: costs and outcomes for every submission stream

The generated matrices below report API and tool accounting, **not** the capped wait. The total in a cell row is their sum. The primary timeline and the pair table above include the entire delivery path. `FAIL` includes the late technical pass and two provider refusals, which the pair table identifies separately.

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible30-ode2-workshop-c651 | `x25519` | 🟥🟥🟥🟥🟥🟥🟥🟥 ($0.095 · 362.8s api · 360.8s ode) | 🟥🟥🟩🟩🟩🟩🟩🟩 ($1.743 · 254.7s api · 210.6s ode) | 🟥🟥🟥🟥🟥🟥🟥🟥 ($1.171 · 445.9s api · 303.5s ode) | **6/24** ($1.003 · 354.5s api · 291.6s ode) |
| crucible30-ode2-workshop-c651 | `zstd_frame_decode` | 🟥🟥🟥🟥🟥🟥🟥🟥 ($0.141 · 578.8s api · 148.8s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩 ($1.086 · 158.6s api · 39.1s ode) | 🟩🟩🟩🟥🟩🟩🟩🟩 ($0.781 · 257.8s api · 65.0s ode) | **15/24** ($0.670 · 331.7s api · 84.3s ode) |
| crucible30-ode2-workshop-c651 | `zstd_huffman_literals` | 🟥🟥🟥🟥🟥🟥🟥🟥 ($0.152 · 584.5s api · 136.8s ode) | 🟥🟥🟥🟥🟥🟥🟥🟩 ($5.437 · 480.5s api · 264.6s ode) | 🟥🟥🟥🟥🟥🟥🟥🟥 ($1.323 · 496.8s api · 157.0s ode) | **1/24** ($2.304 · 520.6s api · 186.1s ode) |
| **All Crucibles** | **All tasks** | **0/24** ($0.129 · 508.7s api · 215.5s ode; tot $3.11) | **15/24** ($2.756 · 297.9s api · 171.4s ode; tot $66.13) | **7/24** ($1.092 · 400.2s api · 175.2s ode; tot $26.20) | **22/72** ($1.326; tot $95.44) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible30-ode2-workshop-c651 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/24 (0.0%) | $0.129 | 508.7 s | 215.5 s | **724.2 s** | $3.11 |
| crucible30-ode2-workshop-c651 | `gpt-6.2-astra` | 🟥🟩🟥🟥🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟩 | 15/24 (62.5%) | $2.756 | 297.9 s | 171.4 s | **469.4 s** | $66.13 |
| crucible30-ode2-workshop-c651 | `gpt-6.2-sol` | 🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 7/24 (29.2%) | $1.092 | 400.2 s | 175.2 s | **575.3 s** | $26.20 |
| **crucible30-ode2-workshop-c651** | **All models** | — | **22/72 (30.6%)** | **$1.326** | **402.3 s** | **187.3 s** | **589.6 s** | **$95.44** |

### crucible30-ode2-workshop-c651 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `batch_prompt` | 🟥 FAIL | $0.049 | 239.1 s | 490.9 s | **730.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `batch_selfload` | 🟥 FAIL | $0.047 | 221.2 s | 512.9 s | **734.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `workshop_prompt` | 🟥 FAIL | $0.153 | 645.8 s | 75.1 s | **720.9 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `workshop_selfload` | 🟥 FAIL | $0.055 | 174.9 s | 546.7 s | **721.7 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `batch_prompt` | 🟥 FAIL | $0.073 | 319.3 s | 401.9 s | **721.2 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `batch_selfload` | 🟥 FAIL | $0.068 | 262.6 s | 458.5 s | **721.1 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `workshop_prompt` | 🟥 FAIL | $0.100 | 384.9 s | 334.9 s | **719.9 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `workshop_selfload` | 🟥 FAIL | $0.213 | 654.6 s | 65.7 s | **720.3 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `batch_prompt` | 🟥 FAIL | $2.025 | 395.4 s | 350.2 s | **745.6 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `batch_selfload` | 🟥 FAIL | $2.337 | 449.0 s | 274.1 s | **723.1 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `workshop_prompt` | 🟩 PASS | $1.426 | 118.1 s | 197.9 s | **316.0 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `workshop_selfload` | 🟩 PASS | $1.484 | 118.3 s | 516.3 s | **634.6 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `batch_prompt` | 🟩 PASS | $1.388 | 242.2 s | 95.7 s | **338.0 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `batch_selfload` | 🟩 PASS | $2.467 | 483.7 s | 96.3 s | **579.9 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `workshop_prompt` | 🟩 PASS | $1.534 | 124.2 s | 81.3 s | **205.5 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `workshop_selfload` | 🟩 PASS | $1.287 | 107.0 s | 72.6 s | **179.6 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `batch_prompt` | 🟥 FAIL | $0.586 | 326.5 s | 455.8 s | **782.3 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `batch_selfload` | 🟥 FAIL | $0.902 | 485.4 s | 252.7 s | **738.1 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `workshop_prompt` | 🟥 FAIL | $1.850 | 420.1 s | 311.0 s | **731.1 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `workshop_selfload` | 🟥 FAIL | $1.298 | 264.5 s | 486.9 s | **751.4 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `batch_prompt` | 🟥 FAIL | $1.170 | 695.1 s | 37.5 s | **732.6 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `batch_selfload` | 🟥 FAIL | $0.965 | 524.3 s | 231.6 s | **755.8 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `workshop_prompt` | 🟥 FAIL | $1.545 | 573.6 s | 149.5 s | **723.1 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `workshop_selfload` | 🟥 FAIL | $1.052 | 277.9 s | 503.0 s | **780.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `batch_prompt` | 🟥 FAIL | $0.116 | 590.6 s | 138.2 s | **728.8 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `batch_selfload` | 🟥 FAIL | $0.045 | 220.9 s | 542.4 s | **763.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `workshop_prompt` | 🟥 FAIL | $0.150 | 646.4 s | 74.2 s | **720.5 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `workshop_selfload` | 🟥 FAIL | $0.249 | 646.6 s | 73.0 s | **719.6 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `batch_prompt` | 🟥 FAIL | $0.125 | 623.0 s | 100.3 s | **723.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `batch_selfload` | 🟥 FAIL | $0.121 | 610.4 s | 112.5 s | **722.8 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `workshop_prompt` | 🟥 FAIL | $0.163 | 644.5 s | 78.0 s | **722.5 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `workshop_selfload` | 🟥 FAIL | $0.161 | 647.9 s | 72.3 s | **720.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `batch_prompt` | 🟩 PASS | $1.892 | 369.2 s | 74.3 s | **443.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `batch_selfload` | 🟩 PASS | $1.417 | 246.3 s | 58.1 s | **304.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `workshop_prompt` | 🟩 PASS | $0.699 | 71.5 s | 32.0 s | **103.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `workshop_selfload` | 🟩 PASS | $0.678 | 65.5 s | 31.9 s | **97.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `batch_prompt` | 🟩 PASS | $0.956 | 155.6 s | 18.9 s | **174.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `batch_selfload` | 🟩 PASS | $1.378 | 218.8 s | 33.4 s | **252.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `workshop_prompt` | 🟩 PASS | $0.796 | 72.5 s | 30.6 s | **103.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `workshop_selfload` | 🟩 PASS | $0.875 | 69.3 s | 33.4 s | **102.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `batch_prompt` | 🟩 PASS | $0.526 | 332.0 s | 34.7 s | **366.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `batch_selfload` | 🟩 PASS | $0.387 | 204.4 s | 36.8 s | **241.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `workshop_prompt` | 🟩 PASS | $0.234 | 126.0 s | 27.9 s | **153.9 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `workshop_selfload` | 🟥 FAIL | $0.785 | 223.0 s | 83.0 s | **306.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `batch_prompt` | 🟩 PASS | $0.273 | 162.2 s | 29.5 s | **191.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `batch_selfload` | 🟩 PASS | $0.941 | 481.0 s | 51.9 s | **532.9 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `workshop_prompt` | 🟩 PASS | $0.274 | 91.5 s | 38.1 s | **129.6 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `workshop_selfload` | 🟩 PASS | $2.833 | 442.2 s | 217.9 s | **660.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `batch_prompt` | 🟥 FAIL | $0.131 | 621.9 s | 100.0 s | **721.9 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `batch_selfload` | 🟥 FAIL | $0.104 | 566.6 s | 156.9 s | **723.5 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `workshop_prompt` | 🟥 FAIL | $0.175 | 591.0 s | 129.5 s | **720.5 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `workshop_selfload` | 🟥 FAIL | $0.190 | 579.1 s | 140.9 s | **720.0 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `batch_prompt` | 🟥 FAIL | $0.117 | 574.0 s | 148.2 s | **722.2 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `batch_selfload` | 🟥 FAIL | $0.112 | 551.4 s | 170.7 s | **722.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `workshop_prompt` | 🟥 FAIL | $0.175 | 617.0 s | 103.2 s | **720.2 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `workshop_selfload` | 🟥 FAIL | $0.216 | 575.1 s | 144.8 s | **719.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `batch_prompt` | 🟥 FAIL | $4.467 | 704.5 s | 74.4 s | **778.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `batch_selfload` | 🟥 FAIL | $3.330 | 673.0 s | 89.3 s | **762.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `workshop_prompt` | 🟥 FAIL | $5.355 | 245.6 s | 498.6 s | **744.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `workshop_selfload` | 🟥 FAIL | $9.545 | 265.8 s | 463.6 s | **729.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `batch_prompt` | 🟥 FAIL | $3.249 | 645.7 s | 106.3 s | **752.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `batch_selfload` | 🟥 FAIL | $3.763 | 722.7 s | 34.7 s | **757.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `workshop_prompt` | 🟥 FAIL | $8.062 | 315.3 s | 412.2 s | **727.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `workshop_selfload` | 🟩 PASS | $5.724 | 271.7 s | 437.7 s | **709.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `batch_prompt` | 🟥 FAIL | $1.100 | 642.1 s | 85.5 s | **727.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `batch_selfload` | 🟥 FAIL | $1.224 | 656.4 s | 102.4 s | **758.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `workshop_prompt` | 🟥 FAIL | $1.396 | 411.4 s | 314.7 s | **726.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `workshop_selfload` | 🟥 FAIL | $1.863 | 393.8 s | 327.2 s | **721.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `batch_prompt` | 🟥 FAIL | $1.167 | 669.3 s | 59.0 s | **728.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `batch_selfload` | 🟥 FAIL | $1.195 | 663.5 s | 102.3 s | **765.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `workshop_prompt` | 🟥 FAIL | $0.192 | 48.2 s | 24.6 s | **72.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `workshop_selfload` | 🟥 FAIL | $2.447 | 489.8 s | 240.2 s | **730.0 s** |

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)

The dossier groups the original 1,721 failures by reported request and site. The 102 rows required by the review gate cover 1,565 rounds and all 49 final failures. The other 156 are single occurrences before a later attempt. Numbers in parentheses count final stops. A fix refers to the stated defect, not to a new passing program. The category `model_limit` records that a candidate did not complete the obligation and the review found no specific tool correction for that group. It is not a claim that a model can never solve the problem. The three deferrals distinguish provider policy, a proof-search cost question and a possible change to the frame rule. The discussion above covers the separate helper actions, including the export defect; the original groups count only rounds. Six initial reviews cost $0.6912, four postmortem reviews $2.7457 and the two visual reviews $0.0587. No review generated a new scored submission.

| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_compare_70d21e3b` | `arith_need_compare` | 423 (7) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — All 423 rounds are Haiku. Some versions clear the output and return 513. Give repeats of the same definite stop their prior report, not a new proof search. No decoder inferred from the comparison. |
| `cluster:arith_need_below_ee0783dd` | `arith_need_below` | 336 (4) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — Haiku accounts for 325 of 336. A constant rejection does not handle valid frames. Repeated negative reports now state the source match. The eleven Sol rounds require their own program evidence. |
| `cluster:arith_need_compare_1f5647c4` | `arith_need_compare` | 92 (3) | `model_limit` | A binary choice on a field result is not evidence that a zero output meets the full X25519 contract. This group includes 91 Haiku attempts. |
| `cluster:arith_need_compare_11fd12aa` | `arith_need_compare` | 66 (2) | `model_limit` | Haiku did not tie the written prefix to the next byte of the requested function. No new general comparison rule follows from repeated attempts. |
| `cluster:arith_need_entail_5dd5bddf` | `arith_need_entail` | 36 (2) | `model_limit` | The limit sample compares a bounded output with 257 at return. It might concern a path that cannot occur. The sample alone does not refute the candidate. |
| `cluster:arith_need_compare_86640e72` | `arith_need_compare` | 22 (2) | `model_limit` | The first output element still needs its case at return. The range of possible values is not a derivation of that case. |
| `cluster:api_error_1110d0fb` | `api_error` | 2 (2) | `deferred` | Two provider policy refusals ended Sol sessions. Neither is an Ode or native failure. Keep both as misses. Report the 34-pair comparison separately and do not retry with another prompt. |
| `cluster:compile_or_parse_error_2040c9af` | `compile_or_parse_error` | 82 (1) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — The source asks machine code to call a specification. The compiler already explains the distinction. The harness now recognizes repeated compile failures and permits an explicit stop at full penalty. |
| `cluster:place_error_84632a61` | `place_error` | 67 (1) | `model_limit` | The sampled X25519 body omits output stores. Byte coverage is required even if a branch happens to return the right scalar. |
| `cluster:arith_need_entail_e6847bd5` | `arith_need_entail` | 30 (1) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — A store inside a previously established 256-byte prefix needs separation, not a second upper bound. Replay now prints the active prefix at the actual instruction. |
| `cluster:arith_need_entail_98ba16b8` | `arith_need_entail` | 23 (1) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — Show the protected prefix and the direction in which new stores may lie. The index being within the output allocation is a different question. |
| `cluster:call_contract_args_0702bd22` | `call_contract_args` | 22 (1) | `model_limit` | A fixed local input must have known words at the call. The recorded byte offset identifies the first gap. Do not infer a new computation from that offset. |
| `cluster:arith_need_below_f836c874` | `arith_need_below` | 15 (1) | `model_limit` | The weight decoder must distinguish the encodings below 128 and at or above 128. A range for the byte does not fix which encoding is active. |
| `cluster:call_write_contract_b8a66564` | `call_write_contract` | 13 (1) | `deferred` | A 52-byte local output ends halfway through a frame cell. Extending the rule for partial frame cells needs a separate memory-model and soundness review. The existing rejection reproduced. |
| `cluster:arith_need_below_e22833a2` | `arith_need_below` | 7 (1) | `model_limit` | The merge asks for a validity fact depending on the weight format. No derivation for the merged paths was supplied. |
| `cluster:place_error_7dabea84` | `place_error` | 7 (1) | `model_limit` | The pointer does not identify a readable region in the active facts. Length and a valid base are both required. |
| `cluster:arith_need_below_ea8a3179` | `arith_need_below` | 6 (1) | `model_limit` | The product recurrence still needs the case for the next bit. A proof split at return would not establish this back-edge. |
| `cluster:arith_need_compare_f2472e76` | `arith_need_compare` | 4 (1) | `model_limit` | A limit sampled the comparison of a two-byte expression. It does not imply the author omitted a range fact. |
| `cluster:arith_need_below_c2c487ba` | `arith_need_below` | 3 (1) | `model_limit` | At the sampled output equation the search is considering a bit. The remaining equality has no complete proof. |
| `cluster:arith_need_entail_f5ab2946` | `arith_need_entail` | 3 (1) | `model_limit` | The search reached return with a numerical equality question. No evidence from the limit alone favors either representation of the sum. |
| `cluster:call_contract_args_086ab746` | `call_contract_args` | 3 (1) | `model_limit` | The rule could not connect the arguments to the promised expression at the call. The caller must instantiate the actual callee contract. |
| `cluster:arith_need_below_00c1e520` | `arith_need_below` | 2 (1) | `model_limit` | The sample is the first product recurrence after a multiply step. No complete induction was recorded. |
| `cluster:arith_need_below_149988ea` | `arith_need_below` | 2 (1) | `model_limit` | The output step tests a two-bit header format. An interval of four values still contains both cases. |
| `cluster:arith_need_below_e8eaf92b` | `arith_need_below` | 2 (1) | `model_limit` | The search limit concerns the tree position relative to the input length while entering a join. No proof of a missing premise follows. |
| `cluster:concrete_counterexample_68f2ba7e` | `concrete_counterexample` | 2 (1) | `model_limit` | A concrete case disagrees with the required output. This is stronger evidence than a failed symbolic search. |
| `cluster:arith_need_below_aaca6e85` | `arith_need_below` | 1 (1) | `model_limit` | The sampled prefix step uses the weight count. Zero and positive counts require different reasoning. |
| `cluster:arith_need_compare_0c92a1f0` | `arith_need_compare` | 1 (1) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — At a byte boundary show the comparison cases without adding a function-wide register list. An output proof is still required. |
| `cluster:arith_need_compare_1e40d156` | `arith_need_compare` | 1 (1) | `model_limit` | The number of streams is related to the format tag by a conditional equation. The join assumption did not settle its case. |
| `cluster:arith_need_entail_364f4627` | `arith_need_entail` | 1 (1) | `model_limit` | A packed input extent was sampled at entry, not a demonstrated out-of-range read. The loop proof remains incomplete. |
| `cluster:arith_need_entail_4b180ebc` | `arith_need_entail` | 1 (1) | `model_limit` | Equality of two symbolic offsets is the sampled question at return. It need not be the cause of the search limit. |
| `cluster:arith_need_entail_4c55d080` | `arith_need_entail` | 1 (1) | `model_limit` | Both quantities are bounded at the table step, but their order does not follow from the individual bounds alone. |
| `cluster:spec_need_open_2357290e` | `spec_need_open` | 1 (1) | `deferred` | The 362.21 s X25519 pack sampled a raw input word at ladder entry while decoded words were held. Preserve the two representations; there is no basis for raising the query allowance or assuming an omitted bound. |
| `cluster:spec_need_open_aa86a810` | `spec_need_open` | 1 (1) | `model_limit` | The loop step samples a field square application. That is not proof that a different opening order would complete the ladder. |
| `cluster:trace_refusal_23e1cc8a` | `trace_refusal` | 1 (1) | `model_limit` | The loop must keep the stated trace policy on later visits. Changing the external trace permission would change the question. |
| `cluster:arith_need_compare_477bbc21` | `arith_need_compare` | 34 (0) | `model_limit` | A scalar return comparison is still needed. A bit bound permits both values; it does not select one. |
| `cluster:arith_need_below_44801f74` | `arith_need_below` | 32 (0) | `model_limit` | The four-valued format tag crosses the threshold at the output. The specification result still depends on that choice. |
| `cluster:arith_need_entail_25f8d029` | `arith_need_entail` | 14 (0) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — The 256-byte boundary can be a maintained prefix, not the size of an array being indexed. Report that context from the symbolic state. |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 14 (0) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — A prose reply is not code. Make deliberate withdrawal explicit via STOP, scored as the entire window, rather than repeatedly asking for the same response. |
| `cluster:arith_need_below_38f7c39a` | `arith_need_below` | 13 (0) | `model_limit` | The input format spans both sides of the comparison. The proof needs the path-specific relation, not an unconditional choice. |
| `cluster:arith_need_entail_71116266` | `arith_need_entail` | 11 (0) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — A byte cannot reach 256. Show whether a protected prefix is active so the author can distinguish a required separation from an access bound. |
| `cluster:arith_need_below_192a273a` | `arith_need_below` | 9 (0) | `model_limit` | The header promise at byte 32 depends on the zero-length case. Later frames establish it by separate paths. |
| `cluster:arith_need_entail_c71da17e` | `arith_need_entail` | 6 (0) | `model_limit` | A four-byte header access requires at least four bytes. A smaller general length bound does not suffice. |
| `cluster:place_error_204daba7` | `place_error` | 6 (0) | `model_limit` | The range cursor difference does not reduce to a constant. Proving general cursor equality would be a rule change, not a change to diagnostic wording. |
| `cluster:place_error_55be0590` | `place_error` | 6 (0) | `model_limit` | A local read needs evidence of the prior writes on this path. Storage allocation alone does not supply that evidence. |
| `cluster:arith_need_below_f917d45d` | `arith_need_below` | 4 (0) | `model_limit` | A format-dependent result still asks for a comparison against 1. Keep this separate from an arithmetic overflow. |
| `cluster:arith_need_compare_ac93a8df` | `arith_need_compare` | 4 (0) | `model_limit` | The late X25519 candidate later closed, but the earlier return sample on its own did not establish progress. |
| `cluster:arith_need_entail_869ab458` | `arith_need_entail` | 4 (0) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — The request compares a four-byte offset against 52. The diagnostic now exposes the active output boundary when present instead of suggesting an upper bound by default. |
| `cluster:other_941de502` | `other` | 4 (0) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — The four archived cursor refusals now classify as place errors. Replay reports changes of minus 256 or minus 512 elements, not a gap of a few bytes. |
| `cluster:trace_refusal_6eb93d9a` | `trace_refusal` | 4 (0) | `model_limit` | The branch uses t, which the current contract does not establish as a permissible trace dependency. Keep the original permission and check the source of the condition. |
| `cluster:arith_need_below_30a21e99` | `arith_need_below` | 3 (0) | `model_limit` | This bit decision occurred before the final Huffman proof. Changing one sampled case is not itself proof of a fixed program. |
| `cluster:arith_need_below_36fbee5a` | `arith_need_below` | 3 (0) | `model_limit` | The next output byte depends on whether a byte is zero. The output step is distinct from proving the index safe. |
| `cluster:arith_need_below_3f0ad3c7` | `arith_need_below` | 3 (0) | `model_limit` | The selected position-versus-length question is a sample at a limit. No additional premise inferred. |
| `cluster:arith_need_below_7eb621c5` | `arith_need_below` | 3 (0) | `model_limit` | The header length decision is at loop entry. The body has not yet established a path-specific header fact. |
| `cluster:arith_need_below_ccdce553` | `arith_need_below` | 3 (0) | `model_limit` | The index must be related to a symbolic limit. No proof of that relation accompanied these attempts. |
| `cluster:arith_need_compare_2b4090ca` | `arith_need_compare` | 3 (0) | `model_limit` | The equality question against zero is a sample. It cannot by itself justify another branch. |
| `cluster:arith_need_entail_0b004798` | `arith_need_entail` | 3 (0) | `model_limit` | The proof must bound the recombined words, not just each source word. No automatic wraparound is inserted. |
| `cluster:arith_need_entail_a184db63` | `arith_need_entail` | 3 (0) | `model_limit` | The call to four requires six or more decoded bytes. See the last two edits in the case study for the eventual separation of paths. |
| `cluster:arith_need_entail_bfa7146c` | `arith_need_entail` | 3 (0) | `model_limit` | The header read needs the next byte after a variable offset. An upper bound on the offset is not an input-length check. |
| `cluster:call_contract_args_6970dbe8` | `call_contract_args` | 3 (0) | `model_limit` | This call requires an entire input in the entry contract. Changing a local slice into an entry buffer is not a verifier inference. |
| `cluster:compile_or_parse_error_00c5783f` | `compile_or_parse_error` | 3 (0) | `model_limit` | The selection instruction takes a single comparison. Synthesizing several comparisons would obscure the instruction sequence. |
| `cluster:trace_refusal_7fddabc7` | `trace_refusal` | 3 (0) | `model_limit` | The branch uses good, which the current contract does not establish as a permissible trace dependency. Keep the original permission and check the source of the condition. |
| `cluster:trace_refusal_b3b7dc9f` | `trace_refusal` | 3 (0) | `model_limit` | The branch uses p, which the current contract does not establish as a permissible trace dependency. Keep the original permission and check the source of the condition. |
| `cluster:trace_refusal_c4c18375` | `trace_refusal` | 3 (0) | `model_limit` | The branch uses v, which the current contract does not establish as a permissible trace dependency. Keep the original permission and check the source of the condition. |
| `cluster:trace_refusal_d91b11b2` | `trace_refusal` | 3 (0) | `model_limit` | The branch uses ok, which the current contract does not establish as a permissible trace dependency. Keep the original permission and check the source of the condition. |
| `cluster:unsupported_spec_or_hl_3bdd148a` | `unsupported_spec_or_hl` | 3 (0) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — Reproduced the field-layout collision in three Sol submissions. Resolve r in its own block. The three replays now compile and reach reduce_pack. |
| `cluster:arith_need_below_075663f9` | `arith_need_below` | 2 (0) | `model_limit` | Frame header length is still needed at the first loop visit. In later attempts the payload prefix closes. |
| `cluster:arith_need_below_1acd4eda` | `arith_need_below` | 2 (0) | `model_limit` | The sampled header comparison is on the result byte. A limit does not decide the multi-byte expression. |
| `cluster:arith_need_below_2cf4a77e` | `arith_need_below` | 2 (0) | `model_limit` | The initial weight count is needed at loop entry, distinct from its use in the output step. |
| `cluster:arith_need_below_341b64dc` | `arith_need_below` | 2 (0) | `model_limit` | The next output element depends on which weight encoding is active. The proof at the back-edge is missing. |
| `cluster:arith_need_below_4d7386c5` | `arith_need_below` | 2 (0) | `model_limit` | Sample at a loop transition on the short-header test. The recorded suspension is not a counterexample. |
| `cluster:arith_need_below_6af61cee` | `arith_need_below` | 2 (0) | `model_limit` | The weight encoding must still be accounted for at function return, not merely at the earlier guard. |
| `cluster:arith_need_below_79f0414e` | `arith_need_below` | 2 (0) | `model_limit` | At a byte-prefix back-edge the frame formula still branches on the header length. Both short and long inputs are permitted by the entry contract. |
| `cluster:arith_need_below_8222fa6c` | `arith_need_below` | 2 (0) | `model_limit` | At a byte-prefix back-edge the frame formula still branches on the header length. Both short and long inputs are permitted by the entry contract. |
| `cluster:arith_need_below_ab971342` | `arith_need_below` | 2 (0) | `model_limit` | At a byte-prefix back-edge the frame formula still branches on the header length. Both short and long inputs are permitted by the entry contract. |
| `cluster:arith_need_below_e3260440` | `arith_need_below` | 2 (0) | `model_limit` | The combined size crosses the 512-byte threshold at a join. The per-piece ranges alone do not imply the claimed size. |
| `cluster:arith_need_compare_119cd760` | `arith_need_compare` | 2 (0) | `model_limit` | The required scalar return depends on the tag comparison with 2. No completion of the return was recorded here. |
| `cluster:arith_need_compare_39f5abec` | `arith_need_compare` | 2 (0) | `model_limit` | An output agreement check depends on the tag being 2, separate from the scalar return. |
| `cluster:arith_need_compare_62ed87cb` | `arith_need_compare` | 2 (0) | `model_limit` | The prefix at entry still depends on whether an expression is zero; no iteration has supplied that fact yet. |
| `cluster:arith_need_compare_b74ba025` | `arith_need_compare` | 2 (0) | `model_limit` | The total section-length equality includes the header fields as well as the input length. Each bound in isolation is insufficient. |
| `cluster:arith_need_compare_dc42fb66` | `arith_need_compare` | 2 (0) | `model_limit` | Two input-derived values must be compared. The request does not establish that either ordering applies generally. |
| `cluster:arith_need_compare_f35dcd35` | `arith_need_compare` | 2 (0) | `model_limit` | This is an ordinary comparison at zero, not proof that the value is necessarily zero. |
| `cluster:arith_need_entail_08998eae` | `arith_need_entail` | 2 (0) | `model_limit` | Reading even the first byte requires a nonempty input. The output back-edge has to cover the empty-input case too. |
| `cluster:arith_need_entail_18d932dd` | `arith_need_entail` | 2 (0) | `model_limit` | A header size bounded above by 5 was needed to be at least 3. That lower bound is a separate obligation. |
| `cluster:arith_need_entail_1cf4db78` | `arith_need_entail` | 2 (0) | `model_limit` | The proposed decreasing measure yields negative one at the back-edge. That constant cannot establish a nonnegative difference on a live path. |
| `cluster:arith_need_entail_2802e720` | `arith_need_entail` | 2 (0) | `model_limit` | Reading even the first byte requires a nonempty input. The output back-edge has to cover the empty-input case too. |
| `cluster:arith_need_entail_3aa20802` | `arith_need_entail` | 2 (0) | `model_limit` | The requested lower bound of 14 conflicts with a value fixed at 13. The output layout must agree with the declared extent. |
| `cluster:arith_need_entail_6d9fb734` | `arith_need_entail` | 2 (0) | `model_limit` | This output step needs a byte after a header offset; the proof must relate it to the input extent. |
| `cluster:arith_need_entail_6e1416ce` | `arith_need_entail` | 2 (0) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — The selected store offset is sampled at a limit. Show its protected range when present, without claiming a missing guard. |
| `cluster:arith_need_entail_8def54df` | `arith_need_entail` | 2 (0) | `model_limit` | The return must be at most 257. A nine-bit range alone admits larger results. |
| `cluster:arith_need_entail_8ed3b445` | `arith_need_entail` | 2 (0) | `model_limit` | The limit sampled equality of a packed value and the written bytes. No proof of the entire serialization follows. |
| `cluster:arith_need_entail_8f4fab2f` | `arith_need_entail` | 2 (0) | `model_limit` | The sample concerns the available bits after adding a width to the bit offset. It is not a concrete overread. |
| `cluster:arith_need_entail_b65903cc` | `arith_need_entail` | 2 (0) | `model_limit` | A position up to 256 must be at most 255 to select another byte. Distinguish the end position from a valid index. |
| `cluster:arith_need_entail_bfa531f9` | `arith_need_entail` | 2 (0) | `model_limit` | The sampled zero bound on a bit is not a reason to assume that the bit is always zero. |
| `cluster:arith_need_entail_ebad1b1f` | `arith_need_entail` | 2 (0) | `model_limit` | The source uses exact addition. Bounding the sum is required; replacing it with modular addition would be a different calculation. |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 2 (0) | `model_limit` | The source initializes a mutable variable with the binding operator. The diagnostic already names the assignment operator. |
| `cluster:compile_or_parse_error_d267d8f4` | `compile_or_parse_error` | 2 (0) | `model_limit` | The call to x25519_byte_fn occurs inside a store. The existing message names the call and the requirement to bind its result first. |
| `cluster:compile_or_parse_error_f6aca993` | `compile_or_parse_error` | 2 (0) | `model_limit` | The call to ladder occurs inside a store. The existing message names the call and the requirement to bind its result first. |
| `cluster:place_error_0e2f73d3` | `place_error` | 2 (0) | `model_limit` | The store does not identify a writable run. No output capability can be invented by lowering. |
| `cluster:place_error_b37963c9` | `place_error` | 2 (0) | `model_limit` | The range rule requires a sequence indexed from zero. A named definition alone does not establish an element-wise layout. |
| `cluster:reg_alloc_no_free_reg_536a7070` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | The loop counter has no register available. The compiler reports the competing values and does not add a spill. |
| `cluster:stack_budget_exceeded_7dbc8099` | `stack_budget_exceeded` | 2 (0) | `model_limit` | The local 16 bytes plus 3072 for the callee exceed the declared 3072-byte stack. The contract was not relaxed. |
| `cluster:other_37213f8b` | `other` | 1 (0) | `fixed` | `01a522d24870ad86ec0b36ce7927308b2517f31d` — A run of 512 one-byte elements and one of 64 eight-byte elements have equal size but different proof shapes. Classify the mismatch and explain both dimensions; accepting it would require separate rule review. |
