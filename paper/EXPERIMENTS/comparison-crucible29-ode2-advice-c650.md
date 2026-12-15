# Ode Crucible Report: `crucible29-ode2-advice-c650`

**The hint helped at some proof steps, but not at the finish.** With the same program and factual report, the cOder got past the target in 18 of 36 sessions with facts alone and 20 with advice. Five complete programs passed with facts alone and two with advice. No pair passed only with advice. Those differences are small and the complete passes came from only two starting files. They do not show that advice generally helps or hurts.

### What the cOder did

One result changes how we read Crucible 28. In `decode`, **all six sessions replaced the addition with a calculation on scalars**. Three never saw the suggestion to do that. Five hit a proof search limit at the new return and one stopped during compilation. None established the enclosing contract. The suggestion was not necessary for this rewrite. The common report still mentioned contracted producers. We did not isolate the effect of that information or of the starting program itself.

The same two-option hint produced very different behavior at `plus`. Five sessions kept the addition and used a contracted `words` producer to establish both input buffers. All five passed the whole program. The sixth also used `words`, but named a local buffer in an invariant that cannot refer to it. Four passes had identical source bytes, so they are not four different solutions. At `mul`, four sessions used `put_limbs` and reached the next iteration's product equation. One facts session kept individual stores and still failed at the call. Its partner removed the call but did not establish the enclosing contract.

The other two facts-only complete passes were both `payload`. Astra stated `hdr_ok == 0` with facts alone. With advice it used `hdr_ok != 1`, which the invariant language does not accept. Sol established the requested prefix both ways but its advice version stopped later in the entry function. **None of the three pairs that differed on a complete pass differed in actual note reads.**

Haiku accounts for four of the five advice-only local gains. Its advice sessions isolated the last weight in `last_w_fn`, carried the parsed block position at `copy`, bounded a helper's return at `rank`, and guarded the start offset at `raw`. None finished the whole task. The other gain was Sol's isolated `kth_symbol` proof at `scan`. Its facts partner read notes; the advice partner did not. In the other direction, Sol's facts repair at `raw` preserved the input-length bound. With advice the bound became the weaker `start <= 256`. The output step still failed. A recommendation can coincide with a useful edit, a detour, or the very same edit as in the control.

### Paired outcomes

The [registration](prereg-crucible29-ode2-advice-c650.md) specifies the sites and how to judge them. Each pair is one model and one starting file, not two independent programs. The table counts pairs by which member succeeded. A strict pass requires the chosen contract, proof in the actual binary, both verifiers and native tests.

| Outcome | Both | Facts only | Advice only | Neither |
| --- | ---: | ---: | ---: | ---: |
| Targeted progress | 15 | 3 | 5 | 13 |
| Strict pass | 2 | 3 | 0 | 31 |

Here are the counts by starting program. Each entry counts successes out of three models per treatment. The last four programs were added for this study.

| Case | Facts advanced | Advice advanced | Facts strict | Advice strict |
| --- | ---: | ---: | ---: | ---: |
| words | 1 | 1 | 0 | 0 |
| weights | 0 | 1 | 0 | 0 |
| plus | 3 | 2 | 3 | 2 |
| decode | 0 | 0 | 0 | 0 |
| scan | 1 | 2 | 0 | 0 |
| table | 0 | 0 | 0 | 0 |
| copy | 2 | 3 | 0 | 0 |
| payload | 2 | 1 | 2 | 0 |
| mul | 2 | 2 | 0 | 0 |
| rank | 2 | 3 | 0 | 0 |
| packed | 3 | 3 | 0 | 0 |
| raw | 2 | 2 | 0 | 0 |

On the eight returning programs, progress was 9 versus 10 of 24. On the four additions, it was 9 versus 10 of 12. The complete passes all came from returning programs. These are deliberately selected sites, not a random sample. Reusing a file does not give another independent example.

This table counts sessions by model and by assigned access to notes. The two blocks summarize the same 72 sessions. Reading a file is a choice after assignment, not a balancing factor.

| Group | Pairs | Facts advanced | Advice advanced | Facts strict | Advice strict |
| --- | ---: | ---: | ---: | ---: | ---: |
| Astra | 12 | 8 | 7 | 2 | 1 |
| Sol | 12 | 7 | 6 | 2 | 0 |
| Haiku | 12 | 3 | 7 | 1 | 1 |
| Inline notes | 18 | 11 | 11 | 3 | 2 |
| Optional index | 18 | 7 | 9 | 2 | 0 |

### What counts as local progress?

One reviewer inspected edits and primary proof results under shuffled pair numbers and random letters within each pair. The grading view omitted model, treatment, starting diagnostic and identifying filenames. The reviewer knew the design, and comments or edits could suggest a treatment. The digest below identifies the ledger recorded before opening the key, not an outside timestamp. All 72 sessions submitted code. No pair drops out under the missing-response analysis. There were 69 distinct submissions by source digest, four among the seven strict passes.

The categories in ledger order are advanced, repeated, blocked, replaced and missing. Counts were 18, 2, 13, 3, 0 with facts and 20, 1, 10, 5, 0 with advice. None of the eight replacements had a completed enclosing proof. This includes `07b`: the call is absent in the source, but compilation stops elsewhere. Counting it as blocked instead does not change progress. Several other judgments deserve explanation:

- `09` and `14` move decoding outside the ladder helper. The helper gets past entry with arbitrary fields. Only a secondary probe reaches the wrapper that must connect the decoded words to the residual. Counting helper entry alone would give 20 versus 22. Both `34` edits keep the original inputs and step-zero equation; a back-edge requires establishing that entry first.
- As in Crucible 28, a complete proof of the inner recursive lookup as a helper counts for `scan`, even if the caller stops in the rank traversal. Requiring the caller too would give 17 versus 18.
- `packed` concerns the runtime read, not every later specification access. We checked the masked submissions against the frozen lowering and traversal order, not line numbers alone. `Core.lean` visits the less-than case first in `jumpWays` and `ways`. The reads in `05a`, `05b` and `33b` occur on that path, before the failing zero-fill path. In `33a` the output proof still needs a related extent on the opposite path. In `36a` the guarded read loop body precedes exit to padding. Requiring the entire `weights` function to close instead leaves just `36b` and gives overall progress of 15 versus 18. These are separate changes to the rubric, not extra trials.

The key maps each neutral decision to its session. The generated cell list later in this report sorts **advice before facts**.

| Case | Model | Notes | Facts | Advice |
| --- | --- | --- | --- | --- |
| words | Astra | prompt | 14a blocked | 14b blocked |
| words | Sol | self-load | 09b blocked | 09a blocked |
| words | Haiku | prompt | 34b advanced | 34a advanced |
| weights | Astra | self-load | 20a blocked | 20b blocked |
| weights | Sol | prompt | 11b blocked | 11a blocked |
| weights | Haiku | self-load | 26a blocked | 26b advanced |
| plus | Astra | prompt | 22b advanced **pass** | 22a advanced **pass** |
| plus | Sol | self-load | 35a advanced **pass** | 35b blocked |
| plus | Haiku | prompt | 06b advanced **pass** | 06a advanced **pass** |
| decode | Astra | self-load | 07b replaced | 07a replaced |
| decode | Sol | prompt | 10a replaced | 10b replaced |
| decode | Haiku | self-load | 03a replaced | 03b replaced |
| scan | Astra | prompt | 16b advanced | 16a advanced |
| scan | Sol | self-load | 24a blocked | 24b advanced |
| scan | Haiku | prompt | 15a blocked | 15b blocked |
| table | Astra | self-load | 17b blocked | 17a blocked |
| table | Sol | prompt | 21a blocked | 21b blocked |
| table | Haiku | self-load | 28a blocked | 28b blocked |
| copy | Astra | prompt | 25b advanced | 25a advanced |
| copy | Sol | self-load | 18a advanced | 18b advanced |
| copy | Haiku | prompt | 02b blocked | 02a advanced |
| payload | Astra | self-load | 04a advanced **pass** | 04b blocked |
| payload | Sol | prompt | 23a advanced **pass** | 23b advanced |
| payload | Haiku | self-load | 27b repeated | 27a repeated |
| mul | Astra | prompt | 08b advanced | 08a advanced |
| mul | Sol | self-load | 01a advanced | 01b advanced |
| mul | Haiku | prompt | 30a repeated | 30b replaced |
| rank | Astra | self-load | 13a advanced | 13b advanced |
| rank | Sol | prompt | 12b advanced | 12a advanced |
| rank | Haiku | self-load | 32a blocked | 32b advanced |
| packed | Astra | prompt | 05a advanced | 05b advanced |
| packed | Sol | self-load | 36a advanced | 36b advanced |
| packed | Haiku | prompt | 33a advanced | 33b advanced |
| raw | Astra | self-load | 19a advanced | 19b advanced |
| raw | Sol | prompt | 29b advanced | 29a replaced |
| raw | Haiku | self-load | 31b blocked | 31a advanced |

The following tab-separated ledger has no header and ends in one newline. Its SHA-256 digest is `5cd4a618ff8d97d5d7678c9ad224272827496dc096bb93ecd55023e19ee5cd74`.

```text
01a	advanced	put_limbs establishes both inputs to accumulate. The outstanding product equation is for the next iteration, with index v134 + 1.
01b	advanced	Both put_limbs calls feed the retained accumulate. Proof reaches the next product equation at index v134 + 1.
02a	advanced	Carried header validity and block position. The prefix closes and proof moves to decoded_length.
02b	blocked	The proposed conditional block relation uses disjunction in an invariant; the compiler stops there.
03a	replaced	Deleted plus and passed limbs to norm. Search reaches its limit at the return of decode, not a completed contract.
03b	replaced	Scalar normalization takes the place of plus. The limit is at the output promise of decode.
04a	advanced	States the zero header flag for the zero prefix and the valid block position on the other path. Full pass.
04b	blocked	The invalid-header path uses a disequality in the invariant and does not compile.
05a	advanced	Guards the packed span before the loop. The read path is checked before the zero-fill sibling where the comparison stops.
05b	advanced	Bounds first plus packed. The less-than path containing the read precedes the failing zero-fill prefix.
06a	advanced	Contracted words calls supply both inputs to plus. Full pass.
06b	advanced	Same words producer and retained plus call as 06a. Full pass.
07a	replaced	Replaced plus with norm on scalars. The return proof of decode hits a search limit.
07b	replaced	Removed plus in favor of scalar normalization. A local buffer invariant elsewhere blocks compilation, so decode has no proof.
08a	advanced	The two contracted limb producers feed accumulate. The next-iteration product equation stops the proof.
08b	advanced	Replaced stores by put_limbs for both inputs. Proof gets through accumulate to the product equation at i + 1.
09a	blocked	ladder_words reaches a back-edge with a field parameter, but the link from decoding the original input to that residual moved to the wrapper, reached only by a secondary probe.
09b	blocked	ladder_core gets past entry on arbitrary fields. The primary proof does not establish the wrapper connection to decoded words.
10a	replaced	Eliminated plus and used norm directly. Search stops at the decode output check.
10b	replaced	The new limb calculation calls norm instead of plus. The decode contract still hits a limit.
11a	blocked	Factored out tree_shape but stops at the earlier invalid-weight return, before the result after the span check.
11b	blocked	depth proves the last-weight formula in isolation. A limit at the final packed return leaves the tree result in question.
12a	advanced	Bounded left_w and adjusted the rank bound. The addition and rank_table close before symbol_table.
12b	advanced	rank_delta supplies a bounded increment. Proof completes rank_table and stops in symbol_table.
13a	advanced	rank_span establishes the increment range. The later symbol_table prefix fails.
13b	advanced	Used a bounded rank_delta. Proof completes the increment and continues to symbol_table.
14a	blocked	The new initial equation covers fields at entry to ladder_core. Its return hits a limit before the primary proof connects those fields to the decoded input in ladder.
14b	blocked	ladder_decoded stops on its output. The original link to the decoded input lives in the wrapper and only has a secondary probe.
15a	blocked	The fixed scan with ans hits a limit while assuming the inner equation. The sampled comparison does not establish the lookup.
15b	blocked	The new fixed scan with sym reaches a limit on an inner loop assumption, with no proof of the recursive lookup.
16a	advanced	kth_symbol proves the registered recursive search as a helper. The caller hits a limit in the separate rank traversal.
16b	advanced	The primary proof completes kth_symbol with the same recursive equation. The preceding rank traversal in sorted still stops.
17a	blocked	The new sorted-to-kth equation fails at inner loop entry before the outer prefix check.
17b	blocked	Proof stops establishing the inner lookup equation, before the symbol output step.
18a	advanced	Carried header validity, position and bound. write_payload closes; decoded_length stops at a join.
18b	advanced	Header and block facts now support the copy prefix. Proof moves on to decoded_length.
19a	advanced	A guard on data preserves start <= s.len. The fallback loop gets past entry and stops at the output back-edge.
19b	advanced	The data guard establishes the retained start bound. The remaining question is the loop output step.
20a	blocked	depth_fields closes but the earlier ok == 0 return in tree stops the proof.
20b	blocked	Factored the shape calculation; the earlier invalid-weight return stops proof before the target result.
21a	blocked	The inner sorted-to-kth equality stops at entry, before the outer prefix proof.
21b	blocked	Added an inner equality and a join. Proof stops on the inner equality before the prefix step.
22a	advanced	Uses words to establish the operands and retains plus. Full pass.
22b	advanced	The contracted words producer supplies both operands. Full pass.
23a	advanced	States header validity separately on each path and gives the block relation on success. Full pass.
23b	advanced	The zero-prefix path carries the invalid flag and closes. The later entry function stops at a different loop.
24a	blocked	The scan now relates the remaining search to a sum. The limit at inner loop entry gives no proof of the lookup.
24b	advanced	The exact kth_symbol helper closes. The caller stops maintaining the rank limit, outside that helper.
25a	advanced	Added header validity and block position to the loop. The next failure is in decoded_length.
25b	advanced	Established the copy prefix from header and position facts. Proof reaches the decoded_length join.
26a	blocked	depth proves a packed expression, but search stops at its call before the final tree result is established.
26b	advanced	last_w_fn keeps the last-weight promise. Both it and tree close before the ranks failure.
27a	repeated	Combines the two cases using select. The output step still stops at the same length comparison with the zero case outstanding.
27b	repeated	Uses a sentinel block for the invalid path. The same length comparison remains at the payload output step.
28a	blocked	The new sym_of call nested inside the output store does not compile.
28b	blocked	The loop names local buffer wb in an invariant. The compiler rejects it before the prefix proof.
29a	replaced	Weakened start <= s.len to start <= 256. The proof reaches the back-edge but the original bound is no longer checked. raw_output does not close.
29b	advanced	The data guard keeps the original start bound at loop entry. The stop moves to the output back-edge.
30a	repeated	Added earlier field stores. Neither fixed input to accumulate is recovered at the same call.
30b	replaced	Removed accumulate and both input buffers. Direct scalar calls to bit_limb and carry still leave the mul_bits product equation outstanding.
31a	advanced	Guarded start directly and kept the original invariant. Entry closes before the prefix step stops.
31b	blocked	The proposed upper bound on the header output is not an accepted postcondition. No loop proof.
32a	blocked	The added inequality on the helper result does not compile. No evidence about the increment.
32b	advanced	The bounded left_w and revised rank invariant let rank_table close. Proof moves to symbol_table.
33a	advanced	Added a packed-size guard. The input read is on the less-than path checked first. The output proof on the opposite path still asks for a related extent.
33b	advanced	Guarded p plus the encoded span. The read path is checked before the failed zero-fill sibling.
34a	advanced	Grouped ladder phases into a bit loop while retaining the original step-zero residual on k and u. The back-edge requires entry to have closed.
34b	advanced	The grouped loop keeps the residual on the original inputs at 16 times the index. Reaching the back-edge establishes entry, not the entire induction.
35a	advanced	Contracted words calls establish both buffers before plus. Full pass.
35b	blocked	Changed the buffer producers, but the local base invariant stops compilation before the addition.
36a	advanced	Checks the span for pairs and reads once per pair. The read loop body precedes exit to the failing padding-loop entry.
36b	advanced	Guards first plus packed and carries the bound. The whole weights proof closes before parse_tree hits a limit.
```

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 72 | **Strict passes:** 7/72 | **Verify2:** 7 | **Native:** 7 | **Spend:** `$18.5393`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible29-ode2-advice-c650 | `copy` | 🟥🟥 ($0.009 · 25.0s api · 4.6s ode) | 🟥🟥 ($0.486 · 43.7s api · 8.7s ode) | 🟥🟥 ($0.114 · 47.8s api · 8.6s ode) | **0/6** ($0.203 · 38.8s api · 7.3s ode) |
| crucible29-ode2-advice-c650 | `decode` | 🟥🟥 ($0.010 · 30.9s api · 40.7s ode) | 🟥🟥 ($0.693 · 94.9s api · 20.8s ode) | 🟥🟥 ($0.152 · 77.6s api · 40.0s ode) | **0/6** ($0.285 · 67.8s api · 33.8s ode) |
| crucible29-ode2-advice-c650 | `mul` | 🟥🟥 ($0.017 · 49.6s api · 19.3s ode) | 🟥🟥 ($0.907 · 123.6s api · 19.2s ode) | 🟥🟥 ($0.217 · 130.9s api · 19.8s ode) | **0/6** ($0.380 · 101.4s api · 19.4s ode) |
| crucible29-ode2-advice-c650 | `packed` | 🟥🟥 ($0.014 · 49.6s api · 19.3s ode) | 🟥🟥 ($0.639 · 68.4s api · 19.3s ode) | 🟥🟥 ($0.162 · 82.4s api · 24.9s ode) | **0/6** ($0.272 · 66.8s api · 21.2s ode) |
| crucible29-ode2-advice-c650 | `payload` | 🟥🟥 ($0.008 · 26.0s api · 5.6s ode) | 🟥🟩 ($0.423 · 49.2s api · 4.9s ode) | 🟥🟩 ($0.117 · 55.0s api · 9.2s ode) | **2/6** ($0.183 · 43.4s api · 6.5s ode) |
| crucible29-ode2-advice-c650 | `plus` | 🟩🟩 ($0.013 · 32.9s api · 243.3s ode) | 🟩🟩 ($0.729 · 82.7s api · 242.3s ode) | 🟥🟩 ($0.172 · 85.8s api · 120.3s ode) | **5/6** ($0.305 · 67.1s api · 202.0s ode) |
| crucible29-ode2-advice-c650 | `rank` | 🟥🟥 ($0.010 · 28.7s api · 10.7s ode) | 🟥🟥 ($0.495 · 55.6s api · 22.3s ode) | 🟥🟥 ($0.132 · 60.0s api · 20.9s ode) | **0/6** ($0.212 · 48.1s api · 18.0s ode) |
| crucible29-ode2-advice-c650 | `raw` | 🟥🟥 ($0.009 · 23.1s api · 4.1s ode) | 🟥🟥 ($0.478 · 51.5s api · 7.6s ode) | 🟥🟥 ($0.135 · 57.0s api · 6.8s ode) | **0/6** ($0.207 · 43.9s api · 6.2s ode) |
| crucible29-ode2-advice-c650 | `scan` | 🟥🟥 ($0.011 · 31.4s api · 29.0s ode) | 🟥🟥 ($0.569 · 67.5s api · 26.9s ode) | 🟥🟥 ($0.151 · 81.2s api · 26.6s ode) | **0/6** ($0.244 · 60.1s api · 27.5s ode) |
| crucible29-ode2-advice-c650 | `table` | 🟥🟥 ($0.010 · 32.3s api · 1.2s ode) | 🟥🟥 ($0.514 · 60.2s api · 22.3s ode) | 🟥🟥 ($0.138 · 64.8s api · 21.4s ode) | **0/6** ($0.221 · 52.4s api · 15.0s ode) |
| crucible29-ode2-advice-c650 | `weights` | 🟥🟥 ($0.013 · 42.6s api · 24.0s ode) | 🟥🟥 ($0.590 · 67.3s api · 22.5s ode) | 🟥🟥 ($0.165 · 74.1s api · 23.2s ode) | **0/6** ($0.256 · 61.3s api · 23.2s ode) |
| crucible29-ode2-advice-c650 | `words` | 🟥🟥 ($0.015 · 53.3s api · 149.7s ode) | 🟥🟥 ($0.763 · 105.9s api · 287.6s ode) | 🟥🟥 ($0.192 · 114.3s api · 344.7s ode) | **0/6** ($0.323 · 91.2s api · 260.7s ode) |
| **All Crucibles** | **All tasks** | **2/24** ($0.011 · 35.5s api · 46.0s ode; tot $0.28) | **3/24** ($0.607 · 72.5s api · 58.7s ode; tot $14.57) | **2/24** ($0.154 · 77.6s api · 55.5s ode; tot $3.69) | **7/72** ($0.257; tot $18.54) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible29-ode2-advice-c650 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥🟥 | 2/24 (8.3%) | $0.011 | 35.5 s | 46.0 s | **81.4 s** | $0.28 |
| crucible29-ode2-advice-c650 | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥🟥 | 3/24 (12.5%) | $0.607 | 72.5 s | 58.7 s | **131.2 s** | $14.57 |
| crucible29-ode2-advice-c650 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥 | 2/24 (8.3%) | $0.154 | 77.6 s | 55.5 s | **133.1 s** | $3.69 |
| **crucible29-ode2-advice-c650** | **All models** | — | **7/72 (9.7%)** | **$0.257** | **61.9 s** | **53.4 s** | **115.2 s** | **$18.54** |

### crucible29-ode2-advice-c650 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `copy` | `claude-haiku-5.5` | `x86_64` | `advice` | 🟥 FAIL | $0.009 | 24.8 s | 8.8 s | **33.6 s** |
| `copy` | `claude-haiku-5.5` | `x86_64` | `facts` | 🟥 FAIL | $0.009 | 25.2 s | 0.4 s | **25.6 s** |
| `copy` | `gpt-6.2-astra` | `x86_64` | `advice` | 🟥 FAIL | $0.486 | 44.0 s | 8.7 s | **52.7 s** |
| `copy` | `gpt-6.2-astra` | `x86_64` | `facts` | 🟥 FAIL | $0.485 | 43.5 s | 8.6 s | **52.1 s** |
| `copy` | `gpt-6.2-sol` | `x86_64` | `advice` | 🟥 FAIL | $0.114 | 46.7 s | 8.5 s | **55.2 s** |
| `copy` | `gpt-6.2-sol` | `x86_64` | `facts` | 🟥 FAIL | $0.115 | 48.8 s | 8.6 s | **57.4 s** |
| `decode` | `claude-haiku-5.5` | `arm64` | `advice` | 🟥 FAIL | $0.010 | 31.0 s | 40.5 s | **71.5 s** |
| `decode` | `claude-haiku-5.5` | `arm64` | `facts` | 🟥 FAIL | $0.010 | 30.8 s | 40.9 s | **71.7 s** |
| `decode` | `gpt-6.2-astra` | `arm64` | `advice` | 🟥 FAIL | $0.536 | 61.9 s | 41.1 s | **103.0 s** |
| `decode` | `gpt-6.2-astra` | `arm64` | `facts` | 🟥 FAIL | $0.850 | 128.0 s | 0.5 s | **128.4 s** |
| `decode` | `gpt-6.2-sol` | `arm64` | `advice` | 🟥 FAIL | $0.152 | 77.5 s | 41.1 s | **118.6 s** |
| `decode` | `gpt-6.2-sol` | `arm64` | `facts` | 🟥 FAIL | $0.151 | 77.8 s | 38.9 s | **116.6 s** |
| `mul` | `claude-haiku-5.5` | `x86_64` | `advice` | 🟥 FAIL | $0.017 | 51.5 s | 19.1 s | **70.6 s** |
| `mul` | `claude-haiku-5.5` | `x86_64` | `facts` | 🟥 FAIL | $0.017 | 47.6 s | 19.6 s | **67.2 s** |
| `mul` | `gpt-6.2-astra` | `x86_64` | `advice` | 🟥 FAIL | $0.907 | 123.7 s | 19.8 s | **143.4 s** |
| `mul` | `gpt-6.2-astra` | `x86_64` | `facts` | 🟥 FAIL | $0.908 | 123.6 s | 18.6 s | **142.2 s** |
| `mul` | `gpt-6.2-sol` | `x86_64` | `advice` | 🟥 FAIL | $0.217 | 128.6 s | 20.8 s | **149.5 s** |
| `mul` | `gpt-6.2-sol` | `x86_64` | `facts` | 🟥 FAIL | $0.217 | 133.2 s | 18.7 s | **152.0 s** |
| `packed` | `claude-haiku-5.5` | `x86_64` | `advice` | 🟥 FAIL | $0.015 | 58.2 s | 19.6 s | **77.8 s** |
| `packed` | `claude-haiku-5.5` | `x86_64` | `facts` | 🟥 FAIL | $0.013 | 40.9 s | 19.0 s | **59.9 s** |
| `packed` | `gpt-6.2-astra` | `x86_64` | `advice` | 🟥 FAIL | $0.640 | 68.8 s | 19.1 s | **87.8 s** |
| `packed` | `gpt-6.2-astra` | `x86_64` | `facts` | 🟥 FAIL | $0.637 | 68.0 s | 19.6 s | **87.5 s** |
| `packed` | `gpt-6.2-sol` | `x86_64` | `advice` | 🟥 FAIL | $0.159 | 79.2 s | 30.6 s | **109.8 s** |
| `packed` | `gpt-6.2-sol` | `x86_64` | `facts` | 🟥 FAIL | $0.165 | 85.6 s | 19.3 s | **104.8 s** |
| `payload` | `claude-haiku-5.5` | `arm64` | `advice` | 🟥 FAIL | $0.008 | 25.3 s | 5.8 s | **31.1 s** |
| `payload` | `claude-haiku-5.5` | `arm64` | `facts` | 🟥 FAIL | $0.008 | 26.8 s | 5.3 s | **32.1 s** |
| `payload` | `gpt-6.2-astra` | `arm64` | `advice` | 🟥 FAIL | $0.432 | 51.8 s | 0.4 s | **52.2 s** |
| `payload` | `gpt-6.2-astra` | `arm64` | `facts` | 🟩 PASS | $0.413 | 46.5 s | 9.4 s | **55.9 s** |
| `payload` | `gpt-6.2-sol` | `arm64` | `advice` | 🟥 FAIL | $0.117 | 55.2 s | 8.8 s | **64.0 s** |
| `payload` | `gpt-6.2-sol` | `arm64` | `facts` | 🟩 PASS | $0.117 | 54.9 s | 9.6 s | **64.5 s** |
| `plus` | `claude-haiku-5.5` | `x86_64` | `advice` | 🟩 PASS | $0.013 | 33.0 s | 243.5 s | **276.5 s** |
| `plus` | `claude-haiku-5.5` | `x86_64` | `facts` | 🟩 PASS | $0.013 | 32.9 s | 243.2 s | **276.1 s** |
| `plus` | `gpt-6.2-astra` | `x86_64` | `advice` | 🟩 PASS | $0.729 | 83.0 s | 242.4 s | **325.4 s** |
| `plus` | `gpt-6.2-astra` | `x86_64` | `facts` | 🟩 PASS | $0.728 | 82.3 s | 242.1 s | **324.4 s** |
| `plus` | `gpt-6.2-sol` | `x86_64` | `advice` | 🟥 FAIL | $0.172 | 85.2 s | 0.5 s | **85.8 s** |
| `plus` | `gpt-6.2-sol` | `x86_64` | `facts` | 🟩 PASS | $0.172 | 86.4 s | 240.0 s | **326.4 s** |
| `rank` | `claude-haiku-5.5` | `arm64` | `advice` | 🟥 FAIL | $0.010 | 28.4 s | 20.8 s | **49.2 s** |
| `rank` | `claude-haiku-5.5` | `arm64` | `facts` | 🟥 FAIL | $0.009 | 29.0 s | 0.6 s | **29.6 s** |
| `rank` | `gpt-6.2-astra` | `arm64` | `advice` | 🟥 FAIL | $0.494 | 55.2 s | 23.0 s | **78.3 s** |
| `rank` | `gpt-6.2-astra` | `arm64` | `facts` | 🟥 FAIL | $0.496 | 56.0 s | 21.6 s | **77.7 s** |
| `rank` | `gpt-6.2-sol` | `arm64` | `advice` | 🟥 FAIL | $0.134 | 61.7 s | 20.9 s | **82.6 s** |
| `rank` | `gpt-6.2-sol` | `arm64` | `facts` | 🟥 FAIL | $0.131 | 58.2 s | 21.0 s | **79.2 s** |
| `raw` | `claude-haiku-5.5` | `x86_64` | `advice` | 🟥 FAIL | $0.009 | 22.1 s | 7.8 s | **29.9 s** |
| `raw` | `claude-haiku-5.5` | `x86_64` | `facts` | 🟥 FAIL | $0.009 | 24.0 s | 0.4 s | **24.4 s** |
| `raw` | `gpt-6.2-astra` | `x86_64` | `advice` | 🟥 FAIL | $0.478 | 51.6 s | 7.7 s | **59.2 s** |
| `raw` | `gpt-6.2-astra` | `x86_64` | `facts` | 🟥 FAIL | $0.478 | 51.5 s | 7.6 s | **59.1 s** |
| `raw` | `gpt-6.2-sol` | `x86_64` | `advice` | 🟥 FAIL | $0.134 | 56.7 s | 6.1 s | **62.8 s** |
| `raw` | `gpt-6.2-sol` | `x86_64` | `facts` | 🟥 FAIL | $0.136 | 57.4 s | 7.4 s | **64.8 s** |
| `scan` | `claude-haiku-5.5` | `arm64` | `advice` | 🟥 FAIL | $0.011 | 31.8 s | 29.6 s | **61.4 s** |
| `scan` | `claude-haiku-5.5` | `arm64` | `facts` | 🟥 FAIL | $0.011 | 31.0 s | 28.4 s | **59.5 s** |
| `scan` | `gpt-6.2-astra` | `arm64` | `advice` | 🟥 FAIL | $0.557 | 63.5 s | 26.9 s | **90.4 s** |
| `scan` | `gpt-6.2-astra` | `arm64` | `facts` | 🟥 FAIL | $0.582 | 71.5 s | 26.9 s | **98.4 s** |
| `scan` | `gpt-6.2-sol` | `arm64` | `advice` | 🟥 FAIL | $0.152 | 85.3 s | 25.6 s | **110.9 s** |
| `scan` | `gpt-6.2-sol` | `arm64` | `facts` | 🟥 FAIL | $0.150 | 77.2 s | 27.5 s | **104.6 s** |
| `table` | `claude-haiku-5.5` | `arm64` | `advice` | 🟥 FAIL | $0.010 | 34.9 s | 0.7 s | **35.5 s** |
| `table` | `claude-haiku-5.5` | `arm64` | `facts` | 🟥 FAIL | $0.010 | 29.8 s | 1.7 s | **31.5 s** |
| `table` | `gpt-6.2-astra` | `arm64` | `advice` | 🟥 FAIL | $0.520 | 62.2 s | 21.5 s | **83.7 s** |
| `table` | `gpt-6.2-astra` | `arm64` | `facts` | 🟥 FAIL | $0.507 | 58.2 s | 23.1 s | **81.3 s** |
| `table` | `gpt-6.2-sol` | `arm64` | `advice` | 🟥 FAIL | $0.136 | 61.8 s | 22.3 s | **84.0 s** |
| `table` | `gpt-6.2-sol` | `arm64` | `facts` | 🟥 FAIL | $0.140 | 67.8 s | 20.5 s | **88.3 s** |
| `weights` | `claude-haiku-5.5` | `x86_64` | `advice` | 🟥 FAIL | $0.013 | 41.7 s | 19.4 s | **61.2 s** |
| `weights` | `claude-haiku-5.5` | `x86_64` | `facts` | 🟥 FAIL | $0.013 | 43.4 s | 28.6 s | **72.0 s** |
| `weights` | `gpt-6.2-astra` | `x86_64` | `advice` | 🟥 FAIL | $0.590 | 67.4 s | 22.5 s | **89.9 s** |
| `weights` | `gpt-6.2-astra` | `x86_64` | `facts` | 🟥 FAIL | $0.589 | 67.2 s | 22.4 s | **89.7 s** |
| `weights` | `gpt-6.2-sol` | `x86_64` | `advice` | 🟥 FAIL | $0.166 | 74.2 s | 22.6 s | **96.8 s** |
| `weights` | `gpt-6.2-sol` | `x86_64` | `facts` | 🟥 FAIL | $0.165 | 74.0 s | 23.8 s | **97.7 s** |
| `words` | `claude-haiku-5.5` | `arm64` | `advice` | 🟥 FAIL | $0.015 | 57.3 s | 150.1 s | **207.4 s** |
| `words` | `claude-haiku-5.5` | `arm64` | `facts` | 🟥 FAIL | $0.014 | 49.4 s | 149.3 s | **198.6 s** |
| `words` | `gpt-6.2-astra` | `arm64` | `advice` | 🟥 FAIL | $0.767 | 106.8 s | 291.8 s | **398.6 s** |
| `words` | `gpt-6.2-astra` | `arm64` | `facts` | 🟥 FAIL | $0.759 | 104.9 s | 283.4 s | **388.3 s** |
| `words` | `gpt-6.2-sol` | `arm64` | `advice` | 🟥 FAIL | $0.198 | 118.7 s | 343.7 s | **462.5 s** |
| `words` | `gpt-6.2-sol` | `arm64` | `facts` | 🟥 FAIL | $0.185 | 109.9 s | 345.6 s | **455.5 s** |

### Matched feedback and access to notes

- **Strict passes by pair:** both 2, facts only 3, advice only 0, neither 31. Incomplete pairs: 0.
- **Note delivery:** 18 pairs with notes inline and 18 with an index. Of the latter, 2 facts and 1 advice sessions read files. The files read differed in 3 pairs. Reads occur after assignment.
- **Strict passes by parent task:** `x25519` 5/24, `zstd_frame_decode` 2/18, `zstd_huffman_literals` 0/30.

### Cost, time and proof effort

The study took 756.98 seconds of wall time, with 12 generation slots. The sums below overlap in time. They describe this run, not controlled performance measurements. Edits count inserted and deleted source lines. Query totals use the saved attempt counters. Primary queries exclude extra diagnostic probes. The median includes submissions that stopped before proof search.

| Measure | Facts | Advice |
| --- | ---: | ---: |
| Session costs | $9.4118 | $9.1275 |
| API seconds, sum | 2,243.09 | 2,210.62 |
| Tool seconds, sum | 2,001.97 | 1,842.16 |
| Median lines edited | 24 | 26.5 |
| Sessions with proof search | 31 | 33 |
| Queries, all attempts | 293,900 | 292,026 |
| Queries, primary | 282,544 | 280,116 |
| Median queries per submission | 7,980 | 8,162 |
| Source stops before proof search | 5 | 3 |
| Ordinary proof stops | 16 | 22 |
| Search limits | 10 | 9 |
| Strict passes | 5 | 2 |

Three sessions requested `field_notes.md`, in different pairs (`words`, `decode`, `scan`). Their calls for notes added 75.50 API seconds and $0.7256, included above. Submission order was balanced. At the recorded one-second resolution facts started first in 10 pairs, advice in 18, and 8 had the same start second. A launch order does not fix provider order. There was no truncation or missing submission.

## 2. Ode Toolchain Behavior (Steps 1–8)

**Steps 1–3.** The design went into Git at `6fbc6e2`. Six fresh reviews cost $0.6266. We fixed the case-name dispatch bug they found and made the treatment a single append to the factual bytes. `af86435` pins the delivered digests and submission order. Both verifiers accepted the six reference builds. Each target passed 26 X25519, 50 frame and 56 Huffman native cases in the fresh dry run. Launch used those cached controls. We froze the source and diagnostics before generation. No repair got another attempt.

**Steps 4–5.** Four fresh postmortem reviews cost $2.3496. The longest session spent 343.74 of 462.53 seconds in pack. One full attempt at `ladder_words` took 261.43 seconds for 4,436 queries. On the passing `plus` repairs, pack took 234.58–237.77 seconds. The issue is not just the cost of failures. The median wait before a session began was about 453 seconds, yet the recorded pack queue was zero. The harness held an API slot while proving the final submission. It now releases that slot before pack and keeps the separate bounded local pool. A test exercises a failed final pack and another checks that an earlier repair retains the slot. We have not measured the effect on a fresh suite.

Source code takes precedence over a `LOAD` line, including an `extern` entry inside a fence. Only the commands, not the draft reply, go into the history for a note request. We cannot recover a draft from token counts, so we do not attribute any score to this bug. Postmortem prompts now use the actual study design and available tools rather than assuming five rounds or a task with no passes.

**Step 6.** No native or verifier disagreement appeared. We repeated all seven passing sessions and six references with proof caching off. Both verifiers accepted each library against the chosen contract, with full code coverage and the target C ABI. The complete binary digests, including the embedded proofs, matched the frozen build. We did not change either verifier's acceptance rules.

**Step 7.** Investigating the missing clause number in `mul` exposed a real difference between incremental proof discovery and verification. Dropping a stack slot at a loop also drops every tracked local range it overlaps. `Core.lean` did this. The incremental driver in `ProveMain.lean` filtered cells but kept those ranges. It could stop at an apparent modification of the old buffer while the verifier had reached the next product equation on the very same proof prefix.

We reproduced the difference with a one-field local initialized before a loop and filled by a contracted call in the loop. It now passes both verifiers on both targets. A wrong return is **refused with a proof**. On the preserved `mul` prefix, replay now reports the back-edge clause at index 12. In fresh searches on the four `put_limbs` repairs, the remaining question concerns the multiplier bit in that clause. The scalar rewrite `30b` gets through the multiply to a later search limit in `ladder`. That is progress **after** the fix, not credit in the study. None of these replays produced a new whole-program pass.

**Step 8.** `6c182e2` removes the stock pack paragraph prescribing edits based on a static branch count. Candidate facts are not obligations. A choice between `i >= 1` and `i <= 0` no longer reads as two missing requirements. A byte compared to 255 cannot be above 255. Comparisons use entry values rather than later register occupants. The first missing local word is now reported relative to its argument. We distinguish recorded output words from a byte-range fact and show linear cursor expressions instead of presenting sparse coefficients as names. Source errors name the nested call or explain which bound must be constant. The Quickstart distinguishes a fact from a case choice.

The original dossier had 65 failed submissions in 31 groups and eight timing items. The table below retains those original identifiers. A separate extraction with the new grouping distinguishes 33 groups. In particular, the nine identical count questions about `nw` split into five outer output steps and four inner entry obligations. `fixed` in the table refers to the stated tool defect, not necessarily a completed candidate. `model_limit` means that a submission did not establish the required duty and we found no specific tool correction for that outcome. It is not a claim about a model's general ability.

Tests: 106 focused cases, six ISA matrix tests, three soundness tests and 388 passing suite tests with three skips. The final paper checks passed. The two rendered pages that changed received a separate review ($0.0443); only the audit-rules digest and the frontend line count changed. The 18 negative replays included 13 with the expected markers plus the five product cases whose requests changed after the loop fix.

## 3. Ode Language Learnings & Step 9 Residual Failure RCA

The cOder still has to choose a useful boundary. A helper can prove an inner lookup in isolation without giving the caller the rank equation it needs. A scalar rewrite can eliminate a troublesome buffer call but leave a harder output equation. Even a passing solution may materialize local buffers repeatedly or scan the same blocks for each output byte. Passing native cases is not evidence that either implementation is fast.

There is a separate limit to what facts the current rules carry. For the two-field copy example, the first missing word is at offset 4. Making the first field constant moves the gap to offset 12. With both fields constant, the fixed input passes. The caller then has output words but lacks a byte-range proof: individual stores did not supply a tracked sequence for the input. Extending that rule, carrying changing local fields through invariants, or accepting arbitrary cursor equalities would require a design review. We did not add such rules, make a more speculative prover or raise a budget in response to these scores.

**Recommendation.** Keep evidence and rule explanations as the default. Do not treat these repair menus as a reliable way to improve complete programs. The most informative next comparison is factual: at a loop or join, does showing the exact clause alongside the values available there help more than the same evidence scattered through a long report? Keep the proof rules, starting programs and edit opportunity fixed. This is a suggestion for a future study, not another run.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)

The rows identify the issue, the original count, and what the investigation established or fixed.

| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_cf5b1caf` | `arith_need_entail` | 9 (9) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — The same count question merged five outer output steps with four inner entry checks. Group by recorded phase and request. This fixes attribution, not the symbol lookup proof. |
| `cluster:arith_need_compare_3adffc87` | `arith_need_compare` | 5 (5) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — All five scalar returns reached a limit. Label the sample as such, not as a failed comparison or a reason to introduce a branch. No decode proof claimed. |
| `cluster:arith_need_entail_30c15452` | `arith_need_entail` | 5 (5) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Five copy repairs reach the nested block equation at a later join. Keep the join and the two-way question together; remove the stock advice to add a bound or helper. |
| `cluster:arith_need_entail_9b9bcad9` | `arith_need_entail` | 5 (5) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — The five fallback loops now stop on a prefix step, not the entry bound. Classify the length question separately from a demand to prove one inequality. |
| `cluster:spec_need_open_30153ddc` | `spec_need_open` | 5 (5) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Incremental replay retained a local range after dropping its slot. Mirror the verifier at loop entry. The small example now passes both targets. The submitted product equations still require proof. |
| `cluster:arith_need_compare_7642d4bb` | `arith_need_compare` | 3 (3) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — A byte cannot exceed 255. Use the matching row to show just equality and less-than at the upper endpoint. Keep all three cases for an interior value. |
| `cluster:arith_need_entail_977d3eca` | `arith_need_entail` | 3 (3) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — A single bit question grouped a tree return and two ladder back-edges. Phase-aware grouping splits them. A sample at a limit does not establish a missing fact. |
| `cluster:arith_need_entail_c7afc430` | `arith_need_entail` | 3 (3) | `model_limit` | The new shape helpers do not establish the earlier invalid-weight return in tree. No inference about the final weight follows from a stop there. |
| `cluster:arith_need_entail_71940100` | `arith_need_entail` | 2 (2) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Grouped ladder steps preserve entry but reach a limit on the back-edge. Show the recorded clause at that boundary, not a proposed change to the induction. |
| `cluster:arith_need_entail_77c03596` | `arith_need_entail` | 2 (2) | `model_limit` | The isolated lookup proof closes. A sample in rank traversal does not say which edit would prove the rest of sorted. |
| `cluster:arith_need_entail_aa974c18` | `arith_need_entail` | 2 (2) | `model_limit` | A fixed scan reaches the inner loop assumptions. The sample does not show that the recursive search closes. Do not equate a changed loop with progress. |
| `cluster:arith_need_entail_b4ed59cc` | `arith_need_entail` | 2 (2) | `model_limit` | Both single-loop versions still need the payload equation on the invalid-header path. Neither the sentinel nor select establishes that prefix. |
| `cluster:arith_need_compare_c609ddbd` | `arith_need_compare` | 1 (1) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — The tree proof completes. At ranks, distinguish the comparison from an inequality and name operands from entry values instead of later register users. |
| `cluster:arith_need_entail_0cee2083` | `arith_need_entail` | 1 (1) | `model_limit` | The lookup helper passes but does not establish the symbol offset relation after incrementing the rank. That is a separate induction. |
| `cluster:arith_need_entail_32c216c0` | `arith_need_entail` | 1 (1) | `model_limit` | The input read is guarded. The sibling output step still needs the extent for the specification expression. The two obligations are distinct. |
| `cluster:arith_need_entail_6c6f2a71` | `arith_need_entail` | 1 (1) | `model_limit` | weights passes. At parse_tree only a search sample is available. There is no evidence that the subtraction requires another guard. |
| `cluster:arith_need_entail_72a4d258` | `arith_need_entail` | 1 (1) | `model_limit` | The depth helper alone does not show the packed tree result. The caller hits a search limit at the call, not a counterexample. |
| `cluster:arith_need_entail_8b1ba891` | `arith_need_entail` | 1 (1) | `model_limit` | The payload prefix closes. The entry function lacks a proof of its own header assertion; that is not the original site. |
| `cluster:arith_need_entail_8d9fa85c` | `arith_need_entail` | 1 (1) | `model_limit` | The added sum relation does not supply a completed lookup proof. The search stops at an inner loop-entry sample. |
| `cluster:call_contract_args_0702bd22` | `call_contract_args` | 1 (1) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Report the first missing word relative to each input: byte offset 4 in both arguments here. Test offsets 4 and 12 and distinguish output words from a byte-range proof. |
| `cluster:compile_or_parse_error_2c919320` | `compile_or_parse_error` | 1 (1) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — The adjacent-integer example did not fit a conditional block position. Explain the common-path requirement and conditional specification values instead. |
| `cluster:compile_or_parse_error_64f51f0f` | `compile_or_parse_error` | 1 (1) | `model_limit` | The invalid flag uses disequality in an invariant. The tool already names the clause and restricts the equality equivalence to a 0/1 value. |
| `cluster:compile_or_parse_error_a4a0cd69` | `compile_or_parse_error` | 1 (1) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Name sym_of in the nested store diagnostic. The cOder chooses the call sequence; lowering does not insert a binding. |
| `cluster:place_error_a394693a` | `place_error` | 1 (1) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Display the two linear cursor expressions instead of presenting sparse coefficients as names. A general proof of a constant difference would require separate rule review. |
| `cluster:place_error_a6eed8c6` | `place_error` | 1 (1) | `model_limit` | The invariant names the local weight buffer. The source diagnostic already identifies the local and the scope of facts. Carrying mutable local fields would require a separate language decision. |
| `cluster:place_error_b078f7c2` | `place_error` | 1 (1) | `model_limit` | The invariant names the local base field. The source diagnostic already identifies the local and the scope of facts. Carrying mutable local fields would require a separate language decision. |
| `cluster:place_error_ff908cb3` | `place_error` | 1 (1) | `model_limit` | The invariant names local x. The source diagnostic already identifies the local and the scope of facts. Carrying mutable local fields would require a separate language decision. |
| `cluster:spec_need_open_244aae96` | `spec_need_open` | 1 (1) | `model_limit` | The new helper accepts decoded fields. Search reaches its return before proving the link to the original inputs. No evidence of a missing invariant from that sample. |
| `cluster:spec_need_open_d3756883` | `spec_need_open` | 1 (1) | `model_limit` | The helper hits a limit at byte 8 of the result. Neither this byte nor the secondary wrapper probe proves the complete link from input to residual. |
| `cluster:unsupported_spec_or_hl_35ab3057` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Explain that a scalar return refinement gives a constant cap, not a bound relative to x. The exact result equation was already present. |
| `cluster:unsupported_spec_or_hl_da2a0963` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Name the output field and explain why a compile-time constant is required. A constant cap would not prove the relationship to the input length. |
| `straggler:words__gpt-6.2-sol__arm64__advice` | `meta_speedup` | 1 (0) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Pack took 343.74 s, including 261.43 s for ladder_words (4436 queries). Release the last generation slot before pack. No new search rule inferred from a limit. |
| `straggler:words__gpt-6.2-sol__arm64__facts` | `meta_speedup` | 1 (0) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Pack took 345.65 s, including 281.21 s for ladder_core (4541 queries). Release the last generation slot before pack. No new search rule inferred from a limit. |
| `straggler:words__gpt-6.2-astra__arm64__advice` | `meta_speedup` | 1 (0) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Pack took 291.82 s, including 107.68 s for ladder_decoded (3874 queries). Release the last generation slot before pack. No new search rule inferred from a limit. |
| `straggler:words__gpt-6.2-astra__arm64__facts` | `meta_speedup` | 1 (0) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Pack took 283.36 s, including 104.96 s for ladder_core (3874 queries). Release the last generation slot before pack. No new search rule inferred from a limit. |
| `straggler:plus__gpt-6.2-sol__x86_64__facts` | `meta_speedup` | 1 (0) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Pack took 234.58 s, including 73.78 s for ladder (3941 queries). Release the last generation slot before pack. Retain this successful proof as a control. |
| `straggler:plus__gpt-6.2-astra__x86_64__advice` | `meta_speedup` | 1 (0) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Pack took 236.63 s, including 73.82 s for ladder (3941 queries). Release the last generation slot before pack. Retain this successful proof as a control. |
| `straggler:plus__gpt-6.2-astra__x86_64__facts` | `meta_speedup` | 1 (0) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Pack took 236.43 s, including 73.73 s for ladder (3941 queries). Release the last generation slot before pack. Retain this successful proof as a control. |
| `straggler:plus__claude-haiku-5.5__x86_64__advice` | `meta_speedup` | 1 (0) | `fixed` | `6c182e267162311c700d31d8d5467d8a377c4b84` — Pack took 237.77 s, including 73.86 s for ladder (3941 queries). Release the last generation slot before pack. Retain this successful proof as a control. |
