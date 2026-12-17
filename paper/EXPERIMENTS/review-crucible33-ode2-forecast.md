# Crucible 33: what stopped the authors and what changed

[Main results](comparison-crucible33-ode2-forecast.md) · [Study protocol](prereg-crucible33-ode2-forecast.md) · [Sessions](results-crucible33-ode2-forecast.json)

An author had a proof of the spelling reader after 217 seconds. The next model reply took 461 seconds. The six-minute window closed without a submission. That is a missed delivery, not a failed proof.

Would cycle estimates help an author produce faster machine code? Two language models, GPT-6.2 Astra and Sol, tried to speed up five components of a proof reader and one BLAKE3 compression function on x86-64 and AArch64. This report examines what happened on the way to **87 deliveries in 96 sessions**.

In [Workshop](workshop.py) a preview checks the current program or helper locally. A submission asks to deliver it. A delivery needs a proof that the machine code meets the customer’s chosen contract. Both verifiers must accept the proof and the program must pass native tests, all inside 360 seconds.

## The nine misses

Each pair (`p00` through `p47`) used the same model, task and target for both sessions. One author saw the assembly listing (L); the other also saw cycle forecasts (F). A service policy stopped four sessions. Four replies and one local proof finished too late. None of these nine authors submitted a program. In each case the other side delivered.

**Previews** counts successful local proofs of the entry function; the same file can contribute more than once. **Finish** is the actual session length, including work past the deadline. Every miss counts as 360 seconds of waiting in the comparison.

| Pair | Task | Model | Target | Workflow | Previews | Finish, s | Last event |
| --- | --- | --- | --- | --- | ---: | ---: | --- |
| p02 | Line end | Sol | Arm | Listing | 13 | 428.45 | Late reply |
| p05 | Compression | Sol | Arm | Forecast | 1 | 27.06 | Service policy |
| p07 | Compression | Sol | x86-64 | Forecast | 8 | 272.08 | Service policy |
| p08 | Cancellation | Sol | x86-64 | Listing | 2 | 41.07 | Service policy |
| p12 | Decimal | Sol | Arm | Forecast | 1 | 379.79 | Late reply |
| p17 | Spelling | Sol | x86-64 | Listing | 5 | 678.29 | Late reply |
| p33 | Hex | Sol | x86-64 | Listing | 1 | 399.48 | Late reply |
| p37 | Hex | Astra | Arm | Forecast | 20 | 372.25 | Local proof |
| p39 | Line end | Sol | Arm | Forecast | 0 | 17.84 | Service policy |

In `p17` the service took 646.13 seconds in all; tools took 31.95. These two subtotals account for all but 0.21 seconds of the session. Time in the queue before the session started is separate. Three of the four late replies reached the reply length limit. Neither the length nor the policy responses tell us which text caused a delay or a stop.

In `p37` the author had a successful preview at 340.62 seconds. A further proof request reached the tool at 342.80 and finished at 372.25.

The experiment also recorded a reply that reached its 32,768-token limit **inside** the window. It applied no partial edit. The author delivered the saved file at 317.55 seconds in `p25`, listing. The forecast side of that pair submitted twice: a search stop, then a delivery at 310.41 seconds. That accounts for the only submission that did not pass.

## What the reviewers saw

Four independent model sessions reviewed the recorded run. One examined the experiment and its costs, one the compiler and prover, one the instructions and diagnostics for authors, and one the language choices in the deliveries. Each used 14 turns. Across 347 tool requests, one asked for a diagnostic that did not exist: the reply had stopped before a tool ran. The language reviewer looked at 51 of 87 successful sources, some in part.

Their original dossier contained five failing rounds, including the four service responses. It required three decisions: the policy responses, the reply that reached the token limit and the `p17` delay. It did not cover all the local stops. We expanded the accounting and inspected **all 87 successful bodies** and **all 1,911 stopped local actions**. We used the same four reports; there was no second panel or change to the score.

Of 198 local groups, 113 required a decision. Adding four observations outside that grouping gave **117 required decisions**, including the original three. We also examined the other 85 groups, each a single event.

A fix addresses a tool or reporting issue. A reviewed decision gives a reason for keeping a proof rule as it is. Other cases concern what the author wrote or the service returned. The token-limit event also appears as a local action; the table counts decisions, not distinct attempts.

| Scope | Fix | Reviewed decision | Author or service limit | Total |
| --- | ---: | ---: | ---: | ---: |
| Required local groups | 82 | 24 | 7 | 113 |
| Stopped submission and service responses | 1 | 0 | 1 | 2 |
| Reply length and long session | 2 | 0 | 0 | 2 |
| **Required subtotal** | **85** | **24** | **8** | **117** |
| Additional local groups | 38 | 27 | 20 | 85 |
| **All decisions** | **123** | **51** | **28** | **202** |

For example, the report distinguishes time spent waiting for a late reply from the 360-second charge. This fixes the accounting, not the delay. None of the changes adds to the recorded deliveries.

## The engineering record

The numbers follow the [Crucible process](CRUCIBLE-LOOP.md), from preparation through the review of proof rules. The [revision index](#record-of-decisions) gives the full commit IDs.

### 1–3. Before the first author

Two reviews of the production tools preceded the study. One response ended early; a complete review replaced it. Two more pairs of readers examined simplicity, one pair with recent changes and the other without. They received the Quickstart and excerpts of the language report. The original prompts did not include the entire report. The review tool now includes the full document in those views.

- **Selected blocks and proof records.** A local `x` in a constant branch could replace the outer `x`. Keep the lexical block through renaming. A hexadecimal byte needs two digits. The two readers now agree that `+A` and `00+A` are not byte sequences. A missing field also stops. These tests cover both targets (`366eaca5`).
- **One path is not the whole function.** A missing helper could look like a return. A jump over twenty additions still charged the additions. The adviser now distinguishes complete paths, follows flag dependencies and withholds a whole-function estimate when exploration stops early (`366eaca5`).
- **Copies and registers.** Count template calls, callbacks and repeated blocks before copying, separately on each target. Two target arms with 4,097 copies each fit; a single expanding tree of empty calls must still obey the 8,192-copy allowance. A temporary can use a vector register outside its live range. Tests still reject that request while all 32 wide values are live (`05fe05ef`).
- **The comparison.** Both authors got the same working library, listings, notes index and proof service. Only the display of the model’s costs differed. The rehearsal included matching native tests, 309,710 cases per architecture, and identical manifests from two builds. We registered all inputs before the first candidate (`23233bff`, `8614ae29`).

### 4–5. Where a turn went

Workshop records local action `W` separately from submission round `R`. A stopped local proof can be useful work. It must be visible to a reviewer even if the author never submits. The [review tool](crucible_postmortem.py) now counts local stops, partial replies, work past the deadline and the scope of the loaded notes. Tests distinguish a provider response, a proof stop, a disagreement between verifiers and a failed native test. The operator’s notification script also stopped treating a rehearsal notice as a live result. The actual run was retrieved once (`266ce733`).

There were 44 submissions per workflow. Outside those submissions there were 2,483 local actions with listing and 2,835 with forecast. Computing the 1,734 estimates after previews took 45.876 seconds of tool work **summed over sessions**.

The prover already reused proofs within a session. Counting the main proof request for each function separately from diagnostic searches, we found 1,351 cache hits in 3,702 requests (36.5%): 1,254 at a later `PROVE` and 97 at `SUBMIT`. A hit still left work to do, including replay by both verifiers.

In 85 of the 96 sessions an identical question about identical source gave the same report more than once. The table counts just the repeats. Preview time here includes the simulation, so the two totals overlap.

| Repeated work in 85 sessions | Requests | Aggregate tool seconds |
| --- | ---: | ---: |
| Assembly listing | 898 | 503.825 |
| Successful entry preview | 817 | 783.430 |
| **Repeated requests** | **1,715** | **1,287.255** |

These are not measured savings in elapsed time. Sessions ran in parallel. Workshop now reuses a successful preview or listing only for a matching request and snapshot within the session. It marks the reply as a repeat. It also avoids a separate static simulation just to print a listing. Of 1,789 assembly requests, 834 gave reports longer than the display limit. `SHOW Wn PAGE` lets the author read the rest (`ea136850`).

An author can now choose `SUBMIT Wn` for a saved entry that met the chosen contract. For example, the compression preview in `p30` that proved a different contract would not qualify. A change to the saved file stops that request. The checks for delivery still run in full. The time-left reminder distinguishes submitting from asking for one more preview. We retained the original effort and token allowances. A shorter reply budget can discard a useful edit. The observations do not show it improves delivery. Shortening a proof by a wall-clock cutoff would also make the outcome depend on machine load.

Of 52 review turns that used tools, 45 requested several files together. We kept that interface and shortened the evidence packet. The [matrix generator](crucible.py) keeps a mark for every workflow and wave, not just the last one on each target. It preserves each study’s recorded grades. Its brief counts observations, not distinct patches or proposals (`e6b86e26`).

### 6. What the recipient can verify

All 87 deliveries and twelve starts passed both verifiers on the study tools. With proof reuse disabled, fresh builds reproduced the delivered objects and their 101 proof sections. Each function contributes one section: 74 deliveries had one, twelve had two and one had three. The twelve starts had 14 sections in total. A different expected ID or an empty certificate stopped each audit. There was no observed disagreement on a delivery.

Closer inspection during the review found real disagreements on **other inputs**:

- Rust treated `n == len(s)` as a numeric equation when arriving at a join but as a function call when leaving it. It lost the number. The readers now keep the same meaning on both sides. Tests cover a constant call too, shadowed names, extra evidence at a vector clause, register lists, entry conditions and a feature argument at 2⁶³ − 1. The diagnostic replay uses the same entry and result checks as the Lean verifier (`b368c20b`).
- A trailing zero could disappear during sparse conversion in Rust before the reader checked the width. The [row decision](../PROPOSALS/row-end.md) requires the shortest coefficient list. All four reviewers preferred it. Each implementation shares its row and decimal step readers between libraries and executables. There was agreement on 528 variations, including malformed widths, missing evidence and changes to divisors. The original objects contained 53,041 `r`, 70 `k` and 41,573 `s` records. No row needed conversion (`7f76b49f`).

The [mathematical receipt](../../examples/reading/receive.py) also connects each of the six chosen orders with its own answer. It refused 52 changes to the example objects and claims. In native tests the six entries together read 182,479 lines, decoded 2,124,197 small decimal fields or candidates for the general reader, and performed 7,938 block compressions. The caller tested each result. These checks are separate from timing (`7f881ddd`).

### 7. Proof discovery, compilation and cost estimates

**Why should toggling bits in a character give the value of a digit?** The ASCII codes 48 through 57 all have bits 4 and 5 set. XOR with 48 flips just those bits and maps the interval to 0 through 9. Flipping them again recovers the character. One author used that fact. The proof tools knew bounds on XOR, but not enough about the exact value.

To find problems like this we grouped the 1,911 local stops by the question the tool reported. Excluding 39 invalid actions left 1,872 questions. Matching target, source bytes, entry or helper and operation gave **1,585 distinct questions to replay**. At `95d49063`, both verifiers accepted the proofs for 547 of them. Another 75 produced listings, 828 gave `no proof found`, 133 stopped in source or name handling and two gave concrete discrepancies. The 547 include helpers, not just entry functions.

A second, targeted pass at `5e5d003e` used 262 of the earlier stops involving decimal multiplication or the bit that changes letter case. It gave `shown` on 134 decimal and 63 hex questions, `no proof found` on 61 and source errors on four. Search also changed between these snapshots. The 197 new proofs describe that subset and the combined changes.

Each new arithmetic fact has a soundness proof in Lean and independent replay in Rust. The compiler adds no implicit instruction sequence.

- **Masks and suffixes.** Split a constant mask into disjoint runs. Check each byte’s high bit separately when the loaded word admits that decomposition. A return can use both signs of a difference to distinguish less, equal and greater. The prover can reuse the shape of an earlier return proof at a new suffix; both readers still check every step. Six saved examples passed on both targets and gave 711,492 native comparisons (`1902b26d`).
- **Byte shuffle.** `pshufb(data, selectors)` lowers to one x86 instruction. Both readers test the 16 actual selectors for a common byte rotation within each word. The identity case required relating a word store to an exact byte copy. Swapped operands, wrong widths and changed equations distinguish those cases. Of 93 distinct questions in the largest shuffle group, 75 obtained listings and 18 proofs (`95d49063`).
- **Products and bits.** Scale by a known factor before projecting a wrapping product to 64 bits. For a literal mask `m`, the sum `x + m` counts common bits twice. Subtract `x & m` once for OR, twice for XOR. For instance, `d = c ^ 48` gives `d < 10` exactly for ASCII digits and leaves their value in `d`. Two further helpers and a whole hex decoder passed both readers on both targets. The decoder passed 159,260 native comparisons (`5e5d003e`, `59ea6ab7`).
- **Byte filters.** A byte with bit 5 or 6 set cannot be a line feed (LF, code 10). Project these bits from an OR and a shift in either direction. If the filter cannot exclude LF in every position, inspect the bytes in order. Proof search now considers a new recursive suffix before older equations, uses known quotients and checks whether a narrow interval contains any integer at all. Seven development programs passed both architectures and 758,392 native examples (`4113270e`).
- **Scope and result.** Adding a separate module could drop a processor requirement from the caller. One scope traversal replaced two extra walks. A selected target block in a template could return from its caller, skipping a later addition. The corrected compression draft passed 4,096 tests per target (`83a36e09`, `f71575ac`).
- **Missing work.** An empty identity function happened to meet its order on AArch64 because `x0` holds both the first argument and the result. Now a scalar path must supply its expression. An `else if` must keep its whole test when a template introduces a local. Calls in loop bounds must contribute their stack and processor requirements. Two stopped drafts needed only an explicit final return. Both then passed both targets and 348,478 native checks (`d50b1931`).
- **Prediction.** Count a memory comparison once even if it sets two flags, include implicit x86 return-slot reads, keep the load port on a fused comparison and distinguish when an address is ready from when its data arrives. Read each character in the Intel port list `23A` as a hexadecimal digit: ports 2, 3 and 10. The 792 original paths had 197,001 instructions. The dynamic instruction counts matched the sealed reports. None used the comparison that counted one read twice. These repairs do not explain the ranking misses (`7b7af9a5`).

An explicit check for compiler effects used copies of all 87 delivered sources and their original certificates. All 87 objects matched across the change at `d50b1931`. Compared with the study build, only the 14 compression images differed. The two compilers immediately before and after `95d49063` reproduced each difference: a compound vector input could use the destination register. No measurements moved to the new code.

### 8. A diagnosis is not a guess about the proof

A search budget counts work. The old phrase “steps at one goal” counted steps without a new maximum proof depth, even when the question changed. The report now puts counters first, labels the sampled question, keeps the full context in JSON and names the clause at its actual instruction. Two annotations on one instruction still conflict. A real counterexample takes priority over a sample (`bbe1523d`).

The concrete probe for a four-byte helper tried sixteen inputs. None met its length and position conditions. The generator now chooses them together and still checks every precondition. It exercised sixteen admissible cases on each target and caught a changed index in a control. Zero admissible cases mean no test result. Agreement on sixteen is still not a proof.

### 9. Limits and choices

A `join` lets an author prove the rest of a function once. Every incoming path must establish its clauses. The [case decision](../PROPOSALS/cases-at-a-join.md) leaves proof cases at returns. It documents the cost of an alternative and distinguishes a pending equality from a missing index or accumulator bound. Neither a new case at a join nor a larger search budget establishes how a carry crosses packed bytes. Nor does either justify assuming the converse of a one-way bit bound. The reader still has to establish the first match, every allowed length, each term of a sum and the trace conditions.

Each design review had four fresh readers. Two saw a focused diff; two saw the language without that history. Both pairs saw the proposal and the same numbered source. The case review used 27 ranges, the row review 29. We checked the ranges against their revisions. A test of the review tool had passed by finding a function name in a proposal instead of the numbered excerpt. It now checks the exact live lines and a real difference between two source trees. Explicit ranges that do not fit stop before a review starts (`e6b86e26`).

How much more must a reader inspect? The table compares the registration with `e6b86e26`. Line counts include comments and blank lines. The eleven protected theorem statements and the standard Lean dependencies passed their tests. No new proof tag, implicit optimization or higher search allowance was needed. There is no new measurement of verification speed.

| Size | At registration | After repairs |
| --- | ---: | ---: |
| Language report, pages | 16 | 16 |
| Appendix B, productions | 64 | 64 |
| Quickstart, words | 3,473 | 3,487 |
| `Core.lean`, lines | 8,222 | 8,330 |
| Lean verifier and model, including `Core.lean` | 16,191 | 16,315 |
| Independent Rust verifier | 19,014 | 18,950 |
| Lean soundness proofs | 60,753 | 61,068 |
| Shared Python front end | 13,902 | 13,925 |

## Costs

The comparison uses **$174.3468** for the two workflows, including misses. The table gives the recorded API charges at their reported precision. Its subtotal stops before editorial review of this report.

| Work | US dollars |
| --- | ---: |
| Listing sessions | 79.8470 |
| Forecast sessions | 94.4998 |
| Service checks | 0.0004 |
| Preparation reviews | 1.418541 |
| Four post-mortem reviews | 2.5861 |
| Two proposal reviews, four readers each | 1.4375 |
| Page reviews through the last tool change | 0.968068 |
| **Subtotal** | **180.757409** |

## Record of decisions

We checked the three original decisions and the 117 decisions in the expanded dossier. Each item needs a note, each fix a commit and each proposal a recorded dual review. Neither list has a deferral.

Code and proof tests used both architectures. In the main regression suite 656 tests passed and three were skipped. The other suites passed 14 lowering tests, three checks of the protected theorems, 15 report tests, 41 Rust tests and 137 experiment tests. These counts are by suite, not a sum of distinct tests.

<details>
<summary>The four decisions outside local work groups</summary>

The expanded review added the first submission in `p25 F` to the original three observations. Its diagnostic also occurred locally. The two scopes have separate decisions. A commit in the table identifies the repair.

| Observation | Decision | Reason |
| --- | --- | --- |
| Four policy responses | Service limit | The service stopped before compilation. All four count as misses. No cause in the text was established. |
| Spelling, first submission in p25 F | `1902b26d` | Reuse a return proof pattern at a new suffix and replay each copy. The original first source then passed both targets in development. Only the second submission was delivered. |
| Spelling, reply limit in p25 L | `ea136850` | Keep the last complete file, explain the atomic rejection and allow the author to submit an earlier entry explicitly. |
| Spelling, late response in p17 L | `266ce733` | Report the actual finish after the window separately from worker admission, time in tools and the 360-second charge. |

</details>

<details>
<summary>Revision index</summary>

These are the exact commits for the preparation, registration, repairs and tests in this record. The measurements refer to the registration, not to a later compiler.

| Subject | Commit |
| --- | --- |
| Scope, hex pairs and paths | `366eaca518798bb22ed40ec4b87a31ad89d9e5aa` |
| Template budgets and vector registers | `05fe05efc79e175f3abe122502e47d47b990520c` |
| Forecast and measurement tools | `23233bff543dd42b2d756edfcf231c6eb5b5dffb` |
| Registration | `8614ae29b331b887d3c31d3ac955d36d9930cba0` |
| Review coverage | `266ce7338de677c1110de8105764817a2358587e` |
| Workshop snapshots | `ea136850be7b6e2efb437d6f3f5421a6a65896f6` |
| Masks and comparisons | `1902b26df2e7d1b0f3d09f8a548f083f5f4fbb07` |
| Byte shuffle and copies | `95d49063570e47847271ef358c48b77b751e849b` |
| Five readers and six mathematical answers | `7f881ddd1ce5b88c99a0faa1eb88e842c00d1fb1` |
| Constant multiplication and OR | `5e5d003e075a64bdaa7037a053968494e8b7fe66` |
| Memory and branch accounting | `7b7af9a59b9cd2ccee93f97d7c14fa6c40d72329` |
| Bit filters and suffix proofs | `4113270e700e23212ba2cd1f62d48aebd53b3952` |
| Target requirements | `83a36e09123394d71b3fb1eff2d01011778a526b` |
| Diagnostics and concrete inputs | `bbe1523de88cfb9d0dfad3c13eb33d715b997124` |
| Verifier agreement and replay | `b368c20b01cf2c9dcf425d5559f899a1d6b9617f` |
| Two design reviews and proof records | `7f76b49fbf7f13eebb14d4391a9d26d62f82395c` |
| Returns in target blocks | `f71575ac15a631dab42f22237092f7dbc217661a` |
| Scalar exits and tests in templates | `d50b19314e4ba3a89cb7b1c46ce74adb8891d93f` |
| Literal XOR | `59ea6ab79a9e5bc4f8114316dc4fd26dc0f5023a` |
| Matrices, briefs and review inputs | `e6b86e26e85a378adfcd56dcb740e103a21471f5` |

</details>

## Local work: all 198 groups

A group collects the same diagnostic after the [review tool](crucible_postmortem.py) replaces details such as register numbers. Repetitions count. A group is not a program or an author. For example, a byte comparison can occur in both decimal and hex code. The five sections below give our findings rather than quoting model messages.

The following totals count local actions by the subject of the review. The last column counts the subset that reached a search limit.

| Subject | Groups | Stops | At limit |
| --- | ---: | ---: | ---: |
| Letters, numbers and bit operations | 31 | 1,406 | 68 |
| Recursive proofs and diagnostics | 37 | 99 | 98 |
| Where a proof must establish a fact | 51 | 229 | 22 |
| Compilation and editing | 52 | 137 | 1 |
| Author errors with an existing rule | 27 | 40 | 0 |
| **Total** | **198** | **1,911** | **189** |

- **Group × stops.** The last eight hexadecimal digits of each group ID identify it uniquely among these 198 groups. A count after `×` marks a required group. For example, `56f6dc46×1` reached a limit once. A suffix alone, such as `f931d912`, means one stop without a limit. Several groups share a row when the decision is the same.
- **Limit.** This column counts the subset of the row’s stops where search reached a limit. Of 1,911 actions, 189 reached a search limit. A sampled question does not necessarily explain why search stopped.
- **Required.** Every group with more than one stop or any limit was required: 113 groups with 1,826 stops. The other 85 are the additional single occurrences.
- **Decision.** A commit identifies a repair to the reported problem. **Cases** refers to the [decision on proof cases and its limits](../PROPOSALS/cases-at-a-join.md); it does not assert that another case would have solved the entire question. **Author** means a source or command error for which the existing rule and diagnostic sufficed.

<details>
<summary>Letters, numbers and bit operations · 31 groups, 1,406 stops</summary>

68 of these stops reached a search limit. Each row gives the issue, its disposition and the groups it covers.

| Finding and response | Decision | Stops | Limit | Group × stops |
| --- | --- | ---: | ---: | --- |
| A mask can select several fields, not just one run of bits. Separate them in both verifiers. The original stop says nothing about later carries or the position of a line feed. | `1902b26d` | 553 | 2 | `857b70d1×553` |
| A wrapping digit test takes bytes below 48 and above 57 down one failure path. The return proof can split the two cases without adding a branch to the program. | `1902b26d` | 194 | 0 | `ee873d05×194` |
| Letters and numerals leave separate ways to fail. Reuse a proof pattern at each new suffix, checking each copy. The first development pass established 102 of 103 distinct questions in the first group and 44 of 46 in the second. | `1902b26d` | 213 | 53 | `8da6f91e×160` `e83c9178×53` |
| The same return cases help at the last positions of a spelling. The first development pass still reached the search limit on three of the larger expansions. | `1902b26d` | 34 | 12 | `0764c3bc×22` `169e80ed×10`<br>`f9cd1d70×2` |
| A pair sum can be less than, equal to or greater than 256. Prove three alternatives with two ordinary cuts where the return needs them. | `1902b26d` | 13 | 0 | `e4339c8c×8` `aaa03d02×5` |
| Return alternatives sufficed for these two hex questions in the first replay. Neither called for a new operation. | `1902b26d` | 2 | 1 | `56f6dc46×1` `f931d912` |
| Give `pshufb(data, selectors)` a one-instruction encoding. Check all 16 selectors for a common rotation within each word. The 93 distinct questions produced 75 listings and 18 proofs. | `95d49063` | 179 | 0 | `85d816db×179` |
| A wrapping multiply by ten lost the scale of the decimal prefix. Scale first, then take the low 64 bits. Fixed quotients also help with nine-digit inputs. | `5e5d003e` | 96 | 0 | `f0c4e070×43` `a7c52da7×38`<br>`ddaeaf9f×15` |
| Preserve the same product relation for groups of digits and for arithmetic on the original character codes. A longer expression can still reach the search limit. | `5e5d003e` | 46 | 0 | `37111203×14` `50723b7e×12`<br>`8c1f6d19×12` `c5b1bd9f×5`<br>`e3e1f347×2` `39d97516` |
| Setting the case bit adds 32 only if that bit was clear. Account for the overlap to prove the letter offset, including on paths that reject a byte. | `5e5d003e` | 73 | 0 | `5cbcc72b×27` `befb0f13×17`<br>`d81fdb02×14` `821b996f×8`<br>`a3c4ec16×3` `be6adcc2×3`<br>`0e23427f` |
| Toggling bits with XOR 48 or 96 needs twice the overlap subtracted from the sum. The two helper questions and the complete decoder now pass both readers on each target. | `59ea6ab7` | 3 | 0 | `11e77c2d` `4b76469f`<br>`bad315a2` |

</details>

<details>
<summary>Recursive proofs and diagnostics · 37 groups, 99 stops</summary>

98 of these stops reached a search limit. Each row gives the issue, its disposition and the groups it covers.

| Finding and response | Decision | Stops | Limit | Group × stops |
| --- | --- | ---: | ---: | --- |
| A decimal prefix or error result must agree with the recursive call at the next position. Follow that call first. A sampled length test does not establish a missing premise. | `4113270e` | 10 | 10 | `901c0cc7×8` `6feb91ce×1`<br>`94311a72×1` |
| A cancellation proof must connect the prefix, bulk and tail. Match companion cursor expressions and fixed quotients before reopening older equations. A large expansion can still exhaust its search allowance. | `4113270e` | 23 | 23 | `abab4331×6` `fd7712cb×5`<br>`5909d49d×3` `1782e80a×3`<br>`97d4f716×3` `57efc5fd×2`<br>`247d3834×1` |
| For the hex error value or a weighted sum of digits, follow the local suffix first. Keep the equation and its arguments explicit. | `4113270e` | 13 | 13 | `276d775e×6` `092c299f×3`<br>`553c6522×2` `29f954bd×1`<br>`ab2906e3×1` |
| A word filter must exclude LF in every byte it skips. The direct OR filter is proved. A further reduction by shifts and ANDs still needs evidence for each byte. | `4113270e` | 3 | 3 | `a84e9635×3` |
| A flat 32-way scan can exceed the available openings even with better ordering. The example reader uses groups of sixteen, four and one. | `4113270e` | 1 | 1 | `3d11eeea×1` |
| A search stopped while considering a digit or letter boundary. Report work used first, then the sampled question. Do not infer that another comparison is required. | `bbe1523d` | 31 | 31 | `6debb528×9` `3a1352fa×7`<br>`fbc9955e×6` `04c735e4×3`<br>`c49b0e0a×2` `1177cdf8×1`<br>`2d7e905a×1` `ee835df4×1`<br>`3950807b×1` |
| The sample concerns a result bound, input length or last letter, not necessarily a failed read. Identify the site and keep the charged work separate. | `bbe1523d` | 10 | 10 | `87c8dc67×5` `8577109b×2`<br>`d497a8c2×1` `086e4bf0×1`<br>`6715d368×1` |
| A weighted expression at a work stop is not evidence of overflow. The structured record retains the complete expression and identifies a repeated clause by its instruction. | `bbe1523d` | 4 | 4 | `0be033fa×1` `167b57c6×1`<br>`b6d9ec2f×1` `f9011e4e×1` |
| The producer sampled a branch decision. Report it as a choice in a bounded search, not as a missing assumption. | `bbe1523d` | 3 | 3 | `3d47635d×3` |
| Comparing two suffix predicates can give equality when both are zero. The helper returned zero where it promised one. Put the concrete witness ahead of the mask or search diagnostic. | `bbe1523d` | 1 | 0 | `f8b169d6` |

</details>

<details>
<summary>Where a proof must establish a fact · 51 groups, 229 stops</summary>

22 of these stops reached a search limit. Each row gives the issue, its disposition and the groups it covers.

| Finding and response | Decision | Stops | Limit | Group × stops |
| --- | --- | ---: | ---: | --- |
| Below the letter base, a single path may contain digits and invalid bytes. A proof of one digit at a helper return is different from the proof of a whole pair or an inline calculation. | Cases | 82 | 0 | `ddf403a8×41` `ac3c60b5×26`<br>`d99c6742×7` `6cef8a78×3`<br>`be7dc359×3` `15767034×2` |
| Each path must supply its own evidence for the nibble or suffix equation **on arrival**. Cases at a shared return come too late. | Cases | 68 | 0 | `c8b88899×25` `c3d6cebb×23`<br>`0d633301×10` `c18f90e2×4`<br>`276f6c3a×2` `e993f7e9×2`<br>`1dab11ae` `c5fd9d85` |
| The sample at a merge suggests the same question. A smaller control isolates it with identical instructions and order. This does not explain every step charged to the search. | Cases | 18 | 18 | `8bd28d73×8` `ac3a76ab×7`<br>`08b63cf2×1` `a0470f39×1`<br>`aaa3ccd7×1` |
| A recursive equation is not a numeric interval. The shared state still needs bounds for the accumulator and digit before a shift, addition or return. | Cases | 20 | 1 | `fdc4da84×12` `c9ce3d8b`<br>`ce897bc8` `0bda288c`<br>`0f0bb8c5` `23db965f`<br>`a868f4e6×1` `c5254de9`<br>`f949af28` |
| Establish length, cursor and operand bounds where the expression is evaluated. A later fact cannot authorize an earlier read. The proof of an equality is a separate question. | Cases | 28 | 3 | `94ef2566×11` `e936310f×5`<br>`fd839de7×2` `1a44551c`<br>`20c74dad` `26b3e5d1`<br>`8e609c11` `e3b8ce10`<br>`53417909` `59de0630`<br>`6c709b07` `906a4846`<br>`aacc0998×1` |
| Pairs of digits, nested tests and the last character of a spelling can require several alternatives. Retain ordinary signed cases at returns, not a special classifier rule. | Cases | 6 | 0 | `4a6d91c0` `4b42de9a`<br>`64298ed9` `93612069`<br>`f845ca7a` `39f7f508` |
| A one-way bound on a union of bits is not an equivalence. A split on an arriving call does not prove the converse for computed masks. One spelling predicate passed an arithmetic test of all 256 bytes but still lacked a proof. | Cases | 5 | 0 | `4c8ad73b×4` `4cd95fbf` |
| A join after each byte of a short scan must preserve enough to establish the first match. Reaching the final return does not reestablish earlier byte facts. | Cases | 1 | 0 | `8f19103f` |
| Normalization and the digit specification are both calls. A rule confined to equality of one call and one number would not cover their equality. | Cases | 1 | 0 | `abee31af` |

</details>

<details>
<summary>Compilation and editing · 52 groups, 137 stops</summary>

One stop reached a search limit. Each row gives the issue, its disposition and the groups it covers.

| Finding and response | Decision | Stops | Limit | Group × stops |
| --- | --- | ---: | ---: | --- |
| Two drafts omitted a final return. Name the path instead of leaving the author to interpret a bound on a register. Adding only the missing return gave both proofs in each case. | `d50b1931` | 2 | 1 | `1169f2a9×1` `4961e3b1` |
| After adding the byte shuffle we found that a target block could return a vector from its scalar caller. Keep the result inside the template. The original draft now passes both targets. | `f71575ac` | 1 | 0 | `3eab2a30` |
| A file constant here needs an integer. Distinguish table data from an equation and point to the condition in a misplaced `if` expression. | `f71575ac` | 4 | 0 | `23d28ce2` `2e9bb6a7`<br>`f5509b3c` `fea3abfa` |
| Identify the actual source form: a power written with `**`, a `void` annotation or a slice used as a local value. Explain the valid alternative at the token. | `f71575ac` | 3 | 0 | `dc21591b` `e60bfa22`<br>`e012934d` |
| Show the actual callable entries for a missing name. Do not choose the nearest spelling for the author. | `f71575ac` | 3 | 0 | `0f267742` `75ec8ae1`<br>`eac17a6f` |
| A template has no independent instruction sequence. Distinguish a request to list it from a name error, and point to its caller. | `f71575ac` | 2 | 0 | `d1df7fb8` `ffca07af` |
| Two proof places name one instruction. Show the two sets of clauses and distinguish a loop head from a second join. Insert no extra instruction. | `bbe1523d` | 36 | 0 | `afc23ca6×10` `c8c98d8d×6`<br>`6ab3c6c4×4` `8492e8ad×4`<br>`fab60a02×4` `202e2da3×2`<br>`31bcef9d×2` `621c1197×2`<br>`6a41b619×2` |
| The same conflict at other source lines also needs the exact instruction, including when the same statement was copied several times. Keep both obligations visible. | `bbe1523d` | 15 | 0 | `0c6653a9` `0e9c77a0`<br>`21a09e60` `231c6c24`<br>`2c7c853a` `3887506c`<br>`67801918` `7dbf7853`<br>`9052c315` `94ee0276`<br>`a97c6e59` `b031de05`<br>`bd2ce4d8` `cada44b1`<br>`ea4a0cfd` |
| Distinguish a local `let` from a typed file constant. Identify `assert` as a statement error and distinguish loop facts from a merge. | `bbe1523d` | 18 | 0 | `9190880f×8` `e6027e4a×7`<br>`ceebec96×2` `083f9a21` |
| A statement followed the closing brace of a function. Identify the statement and direct the author to the enclosing block. | `bbe1523d` | 11 | 0 | `33fd49e7×4` `37cb2006×3`<br>`597a76e2×2` `9214f9e7×2` |
| A request for `shuffle_bytes` now points to the single spelling `pshufb(data, selectors)`. | `bbe1523d` | 3 | 0 | `3e988106×3` |
| Report the first misplaced command, a conflicting whole-file edit or both overlapping ranges. Apply no part of the edit. | `bbe1523d` | 38 | 0 | `bd1175ab×29` `dffd8a35×7`<br>`5c65ec8f×2` |
| The reply limit interrupted one edit. Keep the file intact and offer a small edit or explicit selection of the saved entry. This is the same token event as in p25 L. | `ea136850` | 1 | 0 | `5855c374` |

</details>

<details>
<summary>Author errors with an existing rule · 27 groups, 40 stops</summary>

None of these stops reached a search limit. Each row gives the issue, its disposition and the groups it covers.

| Finding and response | Decision | Stops | Limit | Group × stops |
| --- | --- | ---: | ---: | --- |
| The invariant attempted a general disequality or disjunction. The tool identifies the permitted conjunction of facts. The review did not add a connective. | Author | 11 | 0 | `da896a77×6` `21454dd7`<br>`4041e9a5` `4ecbffde`<br>`a92f62f8` `e80b0131` |
| A runtime branch inside a template cannot exit the caller. Assign the result in the branch and return once, or use a callable function. | Author | 16 | 0 | `9f2b0a6f×3` `d314ca4b×3`<br>`1465afee×2` `23358eb2×2`<br>`5e05c4ac×2` `4b973dd6`<br>`4ee400d3` `65daed93`<br>`c9776289` |
| The join followed a change of the loop measure. The diagnostic already identifies both sites and the progress obligation. | Author | 3 | 0 | `f61c9a2a×2` `b3203a42` |
| The test admitted `8`: the low byte of 4 × 56 + 56 is 24, inside the bound of 25. Only digits `2` through `7` may appear in this base-32 spelling. This is a source observation, not a machine verdict. | Author | 1 | 0 | `eddf38d6` |
| One file called `digit` without defining it. Another contained an extra closing brace. Both diagnostics already identified the error. | Author | 2 | 0 | `827a409c` `ef476b01` |
| A helper promised the whole suffix predicate but tested only part of it. Its precondition also allowed a four-byte read at offset 49 in a 52-byte buffer. | Author | 1 | 0 | `227622fb` |
| The contract attempted a relation outside the scalar equation and constant bound forms. The tool must not substitute a different promise. | Author | 3 | 0 | `ca6c0952` `7300169f`<br>`ad04859d` |
| A load used an offset that could depend on values kept out of the trace. Preserve the trace obligation. | Author | 3 | 0 | `b60883d4` `cf72ed70`<br>`f6b1c035` |

</details>
