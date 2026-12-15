# Ode Crucible Report: `crucible28-ode2-repair-c649`

**No clear overall advantage for either report.** With one chance to repair exactly the same file, the old report led to progress at 12 of 24 sites and the new report at 11. The complete program passed in four old sessions and five new ones. The only extra full pass also involved a difference in the notes the cOder chose to read. The clearest difference in behavior was a suggestion that led three cOders toward the same costly rewrite.

### What changed within a pair?

Each row counts pairs of fresh sessions of the same model, not independent programs. The columns say whether each member got past the registered proof site or passed the complete program.

| Outcome | Both | Old only | New only | Neither |
| --- | ---: | ---: | ---: | ---: |
| Targeted progress | 9 | 3 | 2 | 10 |
| Strict pass | 4 | 0 | 1 | 19 |

A strict pass requires the chosen contract, proof in the binary, acceptance by both verifiers and passing native cases. All 48 sessions submitted code. There were no missing pairs to drop or impute. These eight deliberately selected programs provide little evidence about other tasks. In particular, the six successes on `plus` come from one starting program, not six different programs.

For each family, these are the counts out of six attempts per report. See the [registered sites and analysis plan](prereg-crucible28-ode2-repair-c649.md) for their exact meaning.

| Family | Old advanced | New advanced | Old strict | New strict |
| --- | ---: | ---: | ---: | ---: |
| Held calls (`words`, `weights`) | 2 | 3 | 0 | 0 |
| Fixed inputs (`plus`, `decode`) | 5 | 3 | 3 | 3 |
| Symbol lookup (`scan`, `table`) | 1 | 0 | 0 | 0 |
| Output prefix (`copy`, `payload`) | 4 | 5 | 1 | 2 |

### What the edits tell us

**An accurate observation and a risky suggestion.** At `decode`, the new report correctly named argument 2 of `plus` and explained why the verifier could not recover every four-byte word. It also suggested “pass the scalars directly.” All three new sessions replaced `plus` with scalar normalization. All three hit a search limit at the replacement's return. Two old sessions kept `plus`, established both inputs with contracted helpers, and advanced to `product`. The third old edit stopped in compilation. The old hint overstated the restriction on stores, so reverting it would not be accurate. Keep the evidence and remove the suggestion to replace the calculation. This is a hypothesis about wording: the two messages differed in more than that phrase.

**An example in the opposite direction.** At `weights`, Haiku with the new report isolated the last weight with its span checks in `lastw`. The proof advanced through `tree` to `ranks`. Its old counterpart put the subtraction into `fin`, where the span bound did not follow. Neither completed the decoder.

**Why two outcomes matter.** All six `copy` sessions fixed `write_payload`, but all six stopped at the next helper, `decoded_length`. All six `plus` sessions used the contracted `words` producer and passed the whole X25519 task. The sole additional full pass was Astra on `payload`. The old session wrote `hdr_ok != 1`, which the invariant grammar does not accept. The new session wrote `hdr_ok == 0` on that path. The two initial reports there differed mainly in layout. Only the new session requested `field_notes.md`. We cannot attribute the extra pass to richer diagnostics alone.

### Review before revealing the assignments

One reviewer inspected source changes and proof outcomes under random pair numbers and random letters within each pair. The grading view omitted treatment labels, model names, input reports and filenames identifying the arms. Source comments or the edit itself could suggest what the cOder had read. The reviewer knew the study design. This was a masked review, not an independent replication.

The five judgments were advanced, repeated, blocked, replaced and missing. The old counts were 12, 2, 10, 0, 0. The new counts were 11, 1, 9, 3, 0. A changed error alone was insufficient. A primary proof past the same duty counted; a secondary probe did not. Two judgment calls matter:

- `07a` proved the `kth` helper with the registered recursive equation before the caller hit a limit in rank traversal. We counted that local duty as advanced. Requiring completion of the caller instead would turn the single old-only symbol result into a tie without progress and make the overall local counts equal.
- `24a` and `24b` grouped ladder phases into a new loop. They retained the original step-zero residual, and replay reached a back-edge. Loop entry must establish its facts before traversal (`Core.lean`, `generalize` and `onward`). Neither established the entire induction. Classifying both as replacements would lower both totals by one without changing any discordant pair.

The table gives the reveal key. The arm received the same note opportunity as its partner. A bold pass indicates a complete program. The generated matrix below it sorts feedback alphabetically, **new then old**.

| Case | Model | Notes | Old | New |
| --- | --- | --- | --- | --- |
| words | gpt-6.2-astra | prompt | 18b blocked | 18a blocked |
| words | gpt-6.2-sol | self-load | 23b advanced | 23a advanced |
| words | claude-haiku-5.5 | prompt | 24b advanced | 24a advanced |
| weights | gpt-6.2-astra | self-load | 17b blocked | 17a blocked |
| weights | gpt-6.2-sol | prompt | 01a blocked | 01b blocked |
| weights | claude-haiku-5.5 | self-load | 09b blocked | 09a advanced |
| plus | gpt-6.2-astra | prompt | 06b advanced **pass** | 06a advanced **pass** |
| plus | gpt-6.2-sol | self-load | 14a advanced **pass** | 14b advanced **pass** |
| plus | claude-haiku-5.5 | prompt | 10b advanced **pass** | 10a advanced **pass** |
| decode | gpt-6.2-astra | self-load | 20a advanced | 20b replaced |
| decode | gpt-6.2-sol | prompt | 12b blocked | 12a replaced |
| decode | claude-haiku-5.5 | self-load | 22b advanced | 22a replaced |
| scan | gpt-6.2-astra | prompt | 07a advanced | 07b blocked |
| scan | gpt-6.2-sol | self-load | 19a blocked | 19b blocked |
| scan | claude-haiku-5.5 | prompt | 08a blocked | 08b blocked |
| table | gpt-6.2-astra | self-load | 04b blocked | 04a blocked |
| table | gpt-6.2-sol | prompt | 15a blocked | 15b blocked |
| table | claude-haiku-5.5 | self-load | 21a repeated | 21b blocked |
| copy | gpt-6.2-astra | prompt | 11a advanced | 11b advanced |
| copy | gpt-6.2-sol | self-load | 13a advanced | 13b advanced |
| copy | claude-haiku-5.5 | prompt | 16a advanced | 16b advanced |
| payload | gpt-6.2-astra | self-load | 05a blocked | 05b advanced **pass** |
| payload | gpt-6.2-sol | prompt | 02b advanced **pass** | 02a advanced **pass** |
| payload | claude-haiku-5.5 | self-load | 03a repeated | 03b repeated |

<details>
<summary>Locked review ledger, in the order recorded before opening the assignment key</summary>

SHA-256 of the tab-separated lines below, including the final LF: `eb66225541e87a9f4c36510ff25b727f2d1e64e851aeb07daf1b7da5febd1a94`. This digest identifies the local record; it is not an external timestamp.

```text
01a	blocked	Moved span arithmetic to depth_and_last; tree stopped at the earlier ok == 0 return.
01b	blocked	Factored depth_and_last but hit a limit at its use in tree. No evidence that the span result now connects to the tree result.
02a	advanced	Retained both header cases and the starting offset through the prefix loops; full pass.
02b	advanced	Carried the header result in both loops and tied the valid offset to the parsed block; full pass.
03a	repeated	Merged loops with a select but kept the prefix duty. The same length question recurred at the payload back-edge.
03b	repeated	The combined loop still stops at the same output-prefix check and length question.
04a	blocked	Added the sorted-to-kth equality. Proof stops on inner scan entry before the outer prefix.
04b	blocked	Added prefix and symbol relations, but the new inner induction stops before the outer store proof.
05a	blocked	Added an invalid-header relation with !=; the compiler rejected the clause before proof.
05b	advanced	Separated the header cases and kept the zero-header equation on the invalid path; full pass.
06a	advanced	Used the contracted words producer for the ladder inputs; full pass.
06b	advanced	Used words instead of direct local stores before the calls; full pass.
07a	advanced	The new kth helper proves the same recursive symbol search with its invariant in primary search. The caller later stops at rank traversal; no full pass.
07b	blocked	Changed the inner exit cursor but hit a search limit at scan entry. No proof of progress there.
08a	blocked	Proposed conditional scan facts using an implication operator the parser rejects.
08b	blocked	Changed to a fixed trip count. A limit at the analogous scan assumption leaves progress ambiguous.
09a	advanced	The lastw helper keeps the span guards and exact final-weight promise. Both it and tree close before ranks stops.
09b	blocked	Moved arithmetic to fin, which fails before tree on the subtraction bound. Only a secondary probe reached tree.
10a	advanced	Switched the local input construction to words; full pass.
10b	advanced	Reused the contracted words producer; full pass.
11a	advanced	Moved the byte loop and its prefix proof into write_from_block. The helper and write_payload both close before decoded_length.
11b	advanced	Kept header and block relations at the cut. Proof advances past write_payload to decoded_length.
12a	replaced	Removed the call to plus in favor of scalar normalization. The original buffer obligation is gone; the new return stopped at a limit.
12b	blocked	Changed put to a contracted producer but another invariant prevented compilation. No evidence at the original call.
13a	advanced	Added the header result and block position. The prefix proof closes before decoded_length stops.
13b	advanced	Carried both header facts and the range. Proof advances to decoded_length.
14a	advanced	Replaced the store template with calls to words; full pass.
14b	advanced	Established the local inputs with words before passing them on; full pass.
15a	blocked	The inner scan now needs a sorted-to-kth equality on entry. The outer prefix check is not reached.
15b	blocked	The added inner equality stops proof before the outer output-prefix obligation.
16a	advanced	Retained both header equations with an explicit byte comprehension. Primary proof reaches decoded_length.
16b	advanced	Added both header equations with the named prefix. Primary proof reaches decoded_length.
17a	blocked	Factored the fields but stopped on the earlier invalid-weight return in tree.
17b	blocked	Added a weight count equation and depth helper but stopped on the earlier invalid-weight return.
18a	blocked	The helper advances to a return. The wrapper linking decoded words to the original ladder promise is only a secondary probe.
18b	blocked	The new core reaches a back-edge, but the decoded-input relation moved into a wrapper that primary search did not reach.
19a	blocked	Reworked the cursor but the search limit samples the preceding rank loop, not a completed symbol search.
19b	blocked	Changed termination to an end cursor. Search stops at the inner assumption, so progress is ambiguous.
20a	advanced	Used materialize for both local inputs. Primary proof completed decode and reached product.
20b	replaced	Replaced the buffer call with direct scalar normalization. Proof stops on the new return.
21a	repeated	Changed the inner scan to flags. The same outer output-prefix proof and count question remain.
21b	blocked	Moved the scan to sorted_at. Search stops in that helper; symbol_table receives only a secondary probe.
22a	replaced	Eliminated plus by passing scalars to norm. The original call obligation disappeared.
22b	advanced	Established both buffers with loadu and zerofe; decode closes before product stops.
23a	advanced	The decoded-input helper and original ladder wrapper both close. Proof reaches the outer scalar multiplication output.
23b	advanced	Passed decoded words into the invariant with explicit decode equations. Proof completes ladder and reaches the outer result.
24a	advanced	Grouped phases but preserved the residual equation at step zero. Reaching a back-edge in the same ladder requires its entry facts to have been established.
24b	advanced	Grouped phases into a bit loop. Step zero has the same residual and decoded inputs. The sampled back-edge proves traversal past entry, not the whole induction.
```

</details>

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 48 | **Strict passes:** 9/48 | **Verify2:** 9 | **Native:** 9 | **Spend:** `$12.1039`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible28-ode2-repair-c649 | `copy` | 🟥🟥 ($0.009 · 21.0s api · 10.6s ode) | 🟥🟥 ($0.487 · 44.3s api · 11.3s ode) | 🟥🟥 ($0.113 · 47.2s api · 10.2s ode) | **0/6** ($0.203 · 37.5s api · 10.7s ode) |
| crucible28-ode2-repair-c649 | `decode` | 🟥🟥 ($0.010 · 29.5s api · 37.7s ode) | 🟥🟥 ($0.554 · 65.7s api · 37.3s ode) | 🟥🟥 ($0.151 · 74.9s api · 23.3s ode) | **0/6** ($0.238 · 56.7s api · 32.8s ode) |
| crucible28-ode2-repair-c649 | `payload` | 🟥🟥 ($0.008 · 23.8s api · 6.8s ode) | 🟩🟥 ($0.543 · 74.7s api · 5.8s ode) | 🟩🟩 ($0.119 · 57.9s api · 10.5s ode) | **3/6** ($0.223 · 52.1s api · 7.7s ode) |
| crucible28-ode2-repair-c649 | `plus` | 🟩🟩 ($0.013 · 33.9s api · 252.9s ode) | 🟩🟩 ($0.726 · 83.5s api · 253.7s ode) | 🟩🟩 ($0.172 · 87.5s api · 253.1s ode) | **6/6** ($0.304 · 68.3s api · 253.2s ode) |
| crucible28-ode2-repair-c649 | `scan` | 🟥🟥 ($0.011 · 33.1s api · 16.8s ode) | 🟥🟥 ($0.584 · 72.2s api · 32.4s ode) | 🟥🟥 ($0.147 · 77.4s api · 35.0s ode) | **0/6** ($0.247 · 60.9s api · 28.1s ode) |
| crucible28-ode2-repair-c649 | `table` | 🟥🟥 ($0.010 · 31.2s api · 30.0s ode) | 🟥🟥 ($0.514 · 60.5s api · 25.3s ode) | 🟥🟥 ($0.143 · 69.5s api · 24.7s ode) | **0/6** ($0.222 · 53.7s api · 26.7s ode) |
| crucible28-ode2-repair-c649 | `weights` | 🟥🟥 ($0.012 · 40.2s api · 21.6s ode) | 🟥🟥 ($0.591 · 68.1s api · 23.6s ode) | 🟥🟥 ($0.166 · 74.6s api · 27.8s ode) | **0/6** ($0.256 · 61.0s api · 24.3s ode) |
| crucible28-ode2-repair-c649 | `words` | 🟥🟥 ($0.015 · 50.4s api · 163.0s ode) | 🟥🟥 ($0.757 · 104.7s api · 275.3s ode) | 🟥🟥 ($0.198 · 116.1s api · 274.6s ode) | **0/6** ($0.323 · 90.4s api · 237.6s ode) |
| **All Crucibles** | **All tasks** | **2/16** ($0.011 · 32.9s api · 67.4s ode; tot $0.18) | **3/16** ($0.594 · 71.7s api · 83.1s ode; tot $9.51) | **4/16** ($0.151 · 75.6s api · 82.4s ode; tot $2.42) | **9/48** ($0.252; tot $12.10) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible28-ode2-repair-c649 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟩🟥 | 2/16 (12.5%) | $0.011 | 32.9 s | 67.4 s | **100.3 s** | $0.18 |
| crucible28-ode2-repair-c649 | `gpt-6.2-astra` | 🟥🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟩🟥 | 3/16 (18.8%) | $0.594 | 71.7 s | 83.1 s | **154.8 s** | $9.51 |
| crucible28-ode2-repair-c649 | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟥🟩🟥🟥🟥🟥🟩🟥🟥🟩🟥 | 4/16 (25.0%) | $0.151 | 75.6 s | 82.4 s | **158.0 s** | $2.42 |
| **crucible28-ode2-repair-c649** | **All models** | — | **9/48 (18.8%)** | **$0.252** | **60.1 s** | **77.6 s** | **137.7 s** | **$12.10** |

### crucible28-ode2-repair-c649 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `copy` | `claude-haiku-5.5` | `x86_64` | `new` | 🟥 FAIL | $0.009 | 19.8 s | 10.6 s | **30.4 s** |
| `copy` | `claude-haiku-5.5` | `x86_64` | `old` | 🟥 FAIL | $0.009 | 22.2 s | 10.5 s | **32.8 s** |
| `copy` | `gpt-6.2-astra` | `x86_64` | `new` | 🟥 FAIL | $0.484 | 43.6 s | 11.0 s | **54.6 s** |
| `copy` | `gpt-6.2-astra` | `x86_64` | `old` | 🟥 FAIL | $0.490 | 45.0 s | 11.6 s | **56.6 s** |
| `copy` | `gpt-6.2-sol` | `x86_64` | `new` | 🟥 FAIL | $0.114 | 46.8 s | 10.1 s | **56.9 s** |
| `copy` | `gpt-6.2-sol` | `x86_64` | `old` | 🟥 FAIL | $0.113 | 47.6 s | 10.4 s | **58.0 s** |
| `decode` | `claude-haiku-5.5` | `arm64` | `new` | 🟥 FAIL | $0.010 | 29.2 s | 44.1 s | **73.4 s** |
| `decode` | `claude-haiku-5.5` | `arm64` | `old` | 🟥 FAIL | $0.010 | 29.7 s | 31.3 s | **61.0 s** |
| `decode` | `gpt-6.2-astra` | `arm64` | `new` | 🟥 FAIL | $0.533 | 61.3 s | 44.9 s | **106.2 s** |
| `decode` | `gpt-6.2-astra` | `arm64` | `old` | 🟥 FAIL | $0.575 | 70.1 s | 29.8 s | **99.9 s** |
| `decode` | `gpt-6.2-sol` | `arm64` | `new` | 🟥 FAIL | $0.152 | 75.1 s | 46.0 s | **121.1 s** |
| `decode` | `gpt-6.2-sol` | `arm64` | `old` | 🟥 FAIL | $0.150 | 74.8 s | 0.5 s | **75.2 s** |
| `payload` | `claude-haiku-5.5` | `arm64` | `new` | 🟥 FAIL | $0.008 | 24.0 s | 6.8 s | **30.8 s** |
| `payload` | `claude-haiku-5.5` | `arm64` | `old` | 🟥 FAIL | $0.008 | 23.5 s | 6.7 s | **30.2 s** |
| `payload` | `gpt-6.2-astra` | `arm64` | `new` | 🟩 PASS | $0.667 | 101.1 s | 10.9 s | **112.0 s** |
| `payload` | `gpt-6.2-astra` | `arm64` | `old` | 🟥 FAIL | $0.419 | 48.3 s | 0.7 s | **49.0 s** |
| `payload` | `gpt-6.2-sol` | `arm64` | `new` | 🟩 PASS | $0.120 | 59.8 s | 10.6 s | **70.4 s** |
| `payload` | `gpt-6.2-sol` | `arm64` | `old` | 🟩 PASS | $0.118 | 56.0 s | 10.4 s | **66.4 s** |
| `plus` | `claude-haiku-5.5` | `x86_64` | `new` | 🟩 PASS | $0.013 | 34.3 s | 253.1 s | **287.4 s** |
| `plus` | `claude-haiku-5.5` | `x86_64` | `old` | 🟩 PASS | $0.013 | 33.4 s | 252.7 s | **286.1 s** |
| `plus` | `gpt-6.2-astra` | `x86_64` | `new` | 🟩 PASS | $0.730 | 83.7 s | 254.5 s | **338.3 s** |
| `plus` | `gpt-6.2-astra` | `x86_64` | `old` | 🟩 PASS | $0.721 | 83.3 s | 252.8 s | **336.1 s** |
| `plus` | `gpt-6.2-sol` | `x86_64` | `new` | 🟩 PASS | $0.172 | 88.1 s | 252.1 s | **340.2 s** |
| `plus` | `gpt-6.2-sol` | `x86_64` | `old` | 🟩 PASS | $0.171 | 86.9 s | 254.1 s | **341.1 s** |
| `scan` | `claude-haiku-5.5` | `arm64` | `new` | 🟥 FAIL | $0.011 | 33.9 s | 33.4 s | **67.3 s** |
| `scan` | `claude-haiku-5.5` | `arm64` | `old` | 🟥 FAIL | $0.011 | 32.3 s | 0.2 s | **32.5 s** |
| `scan` | `gpt-6.2-astra` | `arm64` | `new` | 🟥 FAIL | $0.589 | 73.6 s | 33.4 s | **107.0 s** |
| `scan` | `gpt-6.2-astra` | `arm64` | `old` | 🟥 FAIL | $0.580 | 70.8 s | 31.4 s | **102.2 s** |
| `scan` | `gpt-6.2-sol` | `arm64` | `new` | 🟥 FAIL | $0.153 | 80.3 s | 34.5 s | **114.8 s** |
| `scan` | `gpt-6.2-sol` | `arm64` | `old` | 🟥 FAIL | $0.140 | 74.4 s | 35.6 s | **110.0 s** |
| `table` | `claude-haiku-5.5` | `arm64` | `new` | 🟥 FAIL | $0.010 | 31.8 s | 29.1 s | **60.9 s** |
| `table` | `claude-haiku-5.5` | `arm64` | `old` | 🟥 FAIL | $0.010 | 30.6 s | 30.9 s | **61.6 s** |
| `table` | `gpt-6.2-astra` | `arm64` | `new` | 🟥 FAIL | $0.517 | 61.0 s | 24.9 s | **86.0 s** |
| `table` | `gpt-6.2-astra` | `arm64` | `old` | 🟥 FAIL | $0.511 | 59.9 s | 25.6 s | **85.5 s** |
| `table` | `gpt-6.2-sol` | `arm64` | `new` | 🟥 FAIL | $0.140 | 65.3 s | 24.8 s | **90.1 s** |
| `table` | `gpt-6.2-sol` | `arm64` | `old` | 🟥 FAIL | $0.147 | 73.6 s | 24.6 s | **98.2 s** |
| `weights` | `claude-haiku-5.5` | `x86_64` | `new` | 🟥 FAIL | $0.013 | 43.0 s | 21.9 s | **64.9 s** |
| `weights` | `claude-haiku-5.5` | `x86_64` | `old` | 🟥 FAIL | $0.012 | 37.3 s | 21.4 s | **58.7 s** |
| `weights` | `gpt-6.2-astra` | `x86_64` | `new` | 🟥 FAIL | $0.594 | 68.7 s | 23.6 s | **92.3 s** |
| `weights` | `gpt-6.2-astra` | `x86_64` | `old` | 🟥 FAIL | $0.589 | 67.5 s | 23.5 s | **91.0 s** |
| `weights` | `gpt-6.2-sol` | `x86_64` | `new` | 🟥 FAIL | $0.166 | 75.2 s | 31.7 s | **106.8 s** |
| `weights` | `gpt-6.2-sol` | `x86_64` | `old` | 🟥 FAIL | $0.165 | 74.0 s | 24.0 s | **98.0 s** |
| `words` | `claude-haiku-5.5` | `arm64` | `new` | 🟥 FAIL | $0.014 | 43.6 s | 163.4 s | **207.0 s** |
| `words` | `claude-haiku-5.5` | `arm64` | `old` | 🟥 FAIL | $0.015 | 57.3 s | 162.6 s | **219.8 s** |
| `words` | `gpt-6.2-astra` | `arm64` | `new` | 🟥 FAIL | $0.754 | 103.1 s | 291.5 s | **394.6 s** |
| `words` | `gpt-6.2-astra` | `arm64` | `old` | 🟥 FAIL | $0.760 | 106.3 s | 259.0 s | **365.3 s** |
| `words` | `gpt-6.2-sol` | `arm64` | `new` | 🟥 FAIL | $0.202 | 120.7 s | 216.5 s | **337.2 s** |
| `words` | `gpt-6.2-sol` | `arm64` | `old` | 🟥 FAIL | $0.193 | 111.5 s | 332.7 s | **444.2 s** |

### Matched feedback and access to notes

- **Strict passes by pair:** both 4, old only 0, new only 1, neither 19. Incomplete pairs: 0.
- **Note delivery:** 12 pairs with notes inline and 12 with an index. Of the latter, 2 old and 3 new sessions read files. The files read differed in 3 pairs. Reads occur after assignment.

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** The design and scheduler landed in `fa2c80e`. Six fresh reviews ($0.5903) informed `41711f9`. It checks the suite and registration against Git, keeps parent task and case separate, preserves source paths in diagnostics and handles a missing instruction. The pre-run suite reported 372 passes and three skips.
- **Step 3 (Paired run):** All eight archived sources reached the recorded function and PC. Each pair shared the source, contract, model, target, effort, response limit, instructions and available notes. We compared the initial messages with the reports removed and checked the launch hashes. There were 12 inline pairs and 12 index pairs. Submission order was balanced; recorded session starts favored old eight times and new ten times, with six ties at the timestamp resolution. The reported provider matched within each pair. No reply hit its token limit. No proof cache entry crossed arms.
- **Steps 4–5 (Harness Bugs & Speedups):** The study ran for 611.97 seconds. Old versus new: $5.9296 versus $6.1743 in cell spend, 1,416.35 versus 1,467.01 summed API seconds including loads, and 1,843.03 versus 1,883.58 summed tool seconds. Concurrent times overlap. The median number of inserted plus deleted lines was 27 for each, including comments. Primary search issued 214,384 versus 246,022 queries. `plus` and `words` accounted for 79% of tool time together. The arithmetic cost of proof discovery is not a measure of the speed of the delivered program. We fixed note reporting for feedback pairs, removed stale spend snapshots from delayed log lines and separated reply and pack completion times. Four post-run reviews cost $2.6161.
- **Step 6 (Verifiers):** Both verifiers accepted all nine passing submissions. Six passed 26 X25519 cases each and three passed 50 frame cases each. The other 39 did not reach native execution. No verifier disagreement was observed. The reference controls passed on both targets, including 56 Huffman cases. The nine passes comprise seven distinct submitted source digests.
- **Step 7 (Compiler / Prover / Adviser):** Of 39 failures, 22 were proof stops, 14 hit search limits and three were rejected before proof. The old and new groups had four and ten search limits respectively. Sixteen of the 22 ordinary proof stops asked `need below`. This is a comparison, not a demand for one bound. After the study, `445d7d6` made text, JSON and secondary diagnostics show both cases. For instance `src_len < 8 or src_len >= 8?` does not tell the cOder to reject short frames. Replay also shows the terms of specification equations and the index or offset of a sampled clause. No proof rule changed.
- **Step 8 (Docs & Error Messages):** `445d7d6` separated search limits from audit failure in the Quickstart, removed the scalar-rewrite suggestion, pointed to the source clause for `!=`, and clarified conditional facts and changing local fields. After the changes, 378 tests passed and three skipped. All nine passes and six references passed fresh dual audit; five saved failures exercised the new diagnostics. These later changes were not the messages tested in the study.

## 3. Ode Language Learnings & Step 9 Residual Failure RCA

The questions left at `copy` and `table` illustrate why the report must show both cases. A decoder may admit a short input and a symbol table may have a positive count. Do not add a blanket bound to make either question disappear. In a separate scratch copy after grading, we named the block offset and recorded `blk == spec.hdr_p_blk(src, src.len)` before using `blk` in the equation for `blks_pack`. This got the Astra new `copy` program past `decoded_length`. The entry function still stopped at a different comparison. No scored submission was edited or retried for credit.

For `scan` and `table`, the remaining question is how to carry the relation between rank, next offset and selected symbol. For `words`, two Sol programs advanced to the first output byte but did not finish the packed-word-to-byte proof. These cases give no reason to broaden acceptance or add more speculative search. The review records 16 fixes to reports or tools, four candidate limitations and eight slow sessions deferred for separate performance work. No fixed diagnostic counts as a new pass.

The extra full pass and one of the old-only local advances occurred in pairs with different reads. Conditioning on reads after assignment would change the question. The primary analysis keeps all pairs. As a descriptive check only, among the 21 pairs with the same reads there were nine local successes on both sides, two old only, one new only and nine neither. All four strict passes in that subset were shared.

**Next test:** hold the factual report fixed and vary only the repair suggestion. Include more starting programs before generalizing. With just five discordant local pairs and one discordant full-pass pair, the current study does not select a winner.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_f4347895` | `arith_need_entail` | 6 (6) | `fixed` | `445d7d6` — All six edits passed the byte loop. The next join asks which length case holds. Naming the offset separately advanced an offline example to the caller. |
| `cluster:arith_need_entail_145afab5` | `arith_need_entail` | 5 (5) | `fixed` | `445d7d6` — The count test is a choice, not a demand that the count be zero. Four stops were at scan entry, one at the outer prefix. The proofs remain incomplete. |
| `cluster:arith_need_compare_3adffc87` | `arith_need_compare` | 3 (3) | `fixed` | `445d7d6` — All three new decode edits removed plus and stopped in normalization. Removed the suggestion to pass scalars instead and kept the input evidence. |
| `cluster:arith_need_entail_f29f4fce` | `arith_need_entail` | 3 (3) | `fixed` | `445d7d6` — Show both sides of the header position comparison. Do not impose p >= src.len on all inputs. Three tree edits stop at an earlier return. |
| `cluster:arith_need_entail_71940100` | `arith_need_entail` | 2 (2) | `fixed` | `445d7d6` — Both bit-grouped versions kept the initial residual and reached a back-edge. Report the sampled clause index at a search limit. |
| `cluster:arith_need_entail_77c03596` | `arith_need_entail` | 2 (2) | `fixed` | `445d7d6` — The rank loop reached the work limit. The sampled clause is now identified. One response established the separate kth helper, not the full caller. |
| `cluster:arith_need_entail_99015e55` | `arith_need_entail` | 2 (2) | `fixed` | `445d7d6` — Two new scan edits hit a limit near the end cursor test. Preserve both comparison cases and identify the sampled site, not a missing fact. |
| `cluster:arith_need_entail_aab4cacd` | `arith_need_entail` | 2 (2) | `model_limit` | Both Haiku payload edits collapsed the two loops but left the output prefix without a header relation. Both returned to the same question. |
| `cluster:arith_need_entail_e99b0fdd` | `arith_need_entail` | 2 (2) | `model_limit` | Two old decode edits established the buffers. The later product step requires an addition bound. This is progress at the registered site, not a pass. |
| `cluster:spec_need_open_b8a74723` | `spec_need_open` | 2 (2) | `fixed` | `445d7d6` — Sol got both ladder proofs past the original site. Show actual arguments of the remaining specification equation at the byte output. |
| `cluster:arith_need_compare_c609ddbd` | `arith_need_compare` | 1 (1) | `model_limit` | The weight repair passed tree. A later ranks loop must account for a mode parameter at its first prefix, not just the zero case. |
| `cluster:arith_need_entail_170f8dbb` | `arith_need_entail` | 1 (1) | `fixed` | `445d7d6` — One span helper edit stopped at a sampled depth calculation. Display complementary cases rather than prescribing a new bound. |
| `cluster:arith_need_entail_47c869cc` | `arith_need_entail` | 1 (1) | `fixed` | `445d7d6` — The inner scan still reached a limit at entry. A zero count is a possible case, not an input requirement. |
| `cluster:arith_need_entail_4984d950` | `arith_need_entail` | 1 (1) | `fixed` | `445d7d6` — The new sorted_at helper stopped at its return. Identify the sampled phase instead of concluding that the byte equality is false. |
| `cluster:arith_need_entail_74100fab` | `arith_need_entail` | 1 (1) | `model_limit` | The new fin helper must establish that the span covers the sum before subtracting. Moving the expression alone lost that fact. |
| `cluster:compile_or_parse_error_065d1f65` | `compile_or_parse_error` | 1 (1) | `fixed` | `445d7d6` — Show a complete conditional-equation example for a flag, with a test on both targets. No implication syntax was added. |
| `cluster:compile_or_parse_error_30633b12` | `compile_or_parse_error` | 1 (1) | `fixed` | `445d7d6` — Attribute != to line 245 and print spec.hdr_ok. Rewriting to equality is valid only for a known binary flag. |
| `cluster:place_error_23034c90` | `place_error` | 1 (1) | `fixed` | `445d7d6` — Explain how to carry changing fields as scalar loop state separately from the case of a read-only local. |
| `cluster:spec_need_open_7f3b18d5` | `spec_need_open` | 1 (1) | `fixed` | `445d7d6` — Name the sampled clause on a limit. The new ladder helper stopped before the wrapper could establish the original decoded relation. |
| `cluster:spec_need_open_eb7e9b65` | `spec_need_open` | 1 (1) | `fixed` | `445d7d6` — Show actual specification calls and sampled output offset. The wrapper remained a secondary probe. |
| `straggler:words__gpt-6.2-sol__arm64__old` | `meta_speedup` | 1 (0) | `deferred` | The ladder dominates primary search in this program. Testing a different proof policy needs a fixed-source replay outside the feedback contrast. |
| `straggler:words__gpt-6.2-astra__arm64__new` | `meta_speedup` | 1 (0) | `deferred` | The ladder dominates primary search in this program. Testing a different proof policy needs a fixed-source replay outside the feedback contrast. |
| `straggler:words__gpt-6.2-astra__arm64__old` | `meta_speedup` | 1 (0) | `deferred` | The ladder dominates primary search in this program. Testing a different proof policy needs a fixed-source replay outside the feedback contrast. |
| `straggler:plus__gpt-6.2-sol__x86_64__old` | `meta_speedup` | 1 (0) | `deferred` | All plus binaries passed. Long local proofs dominate; measure proof reuse separately since sharing cached proofs would couple the two arms. |
| `straggler:plus__gpt-6.2-sol__x86_64__new` | `meta_speedup` | 1 (0) | `deferred` | All plus binaries passed. Long local proofs dominate; measure proof reuse separately since sharing cached proofs would couple the two arms. |
| `straggler:plus__gpt-6.2-astra__x86_64__new` | `meta_speedup` | 1 (0) | `deferred` | All plus binaries passed. Long local proofs dominate; measure proof reuse separately since sharing cached proofs would couple the two arms. |
| `straggler:words__gpt-6.2-sol__arm64__new` | `meta_speedup` | 1 (0) | `deferred` | The ladder dominates primary search in this program. Testing a different proof policy needs a fixed-source replay outside the feedback contrast. |
| `straggler:plus__gpt-6.2-astra__x86_64__old` | `meta_speedup` | 1 (0) | `deferred` | All plus binaries passed. Long local proofs dominate; measure proof reuse separately since sharing cached proofs would couple the two arms. |
