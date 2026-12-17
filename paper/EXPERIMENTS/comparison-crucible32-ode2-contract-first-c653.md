# Crucible 32: does offering a contract-first step bring verified software sooner?

**No clear difference, and nobody took the offer up.** Half the cOders were offered a new step: declare a helper's contract with no body, and prove the caller against it before writing the helper. In 48 sessions it was used zero times. Verified deliveries inside twelve minutes were 34 of 48 without the offer and 33 of 48 with it. The run cannot say whether working contract-first helps, because nobody worked that way.

The tar task accounted for 1,260 of 2,516 failed actions. A recurring problem was stating the lowest position a helper could return. That is one cause we could isolate, not an explanation of all 1,260 failures. Section 3 separates the observations from the later repair.

![Cumulative deliveries and mean waits for the six tasks](delivery-crucible32-ode2-contract-first-c653.svg)

**The study.** Six tasks (a Radix-64 decoder with CRC-24, a tar header reader, a zlib stored block, X25519, Zstandard Huffman literals and a Zstandard frame), two models (`gpt-6.2-astra`, `gpt-6.2-sol`), x86-64 and ARM64, two waves: 48 matched pairs, 96 sessions. Each session had 720 seconds of wall-clock time, from before the first prompt to both verifiers and the native tests. Both workflows had the persistent editor, helper proofs and the repaired proof cache. The only difference was the offer of `HEADER`. The design, the scoring and the five questions below were registered before the run.

## 1. Meta: the five questions asked before the run

### How much sooner does verified working software arrive?

Each column counts deliveries out of 48 by that deadline. The mean uses the actual wait for each delivery and 720 seconds for each miss.

| Workflow | Mean wait | By 2 min | By 5 min | By 10 min | By 12 min |
| --- | ---: | ---: | ---: | ---: | ---: |
| Current | 342.7 s | 19 | 26 | 31 | 34 |
| With the offer | 329.3 s | 19 | 27 | 32 | 33 |

The offer's sessions waited 13.45 seconds less on average, 3.9%. Each workflow was earlier in 18 pairs, with 12 ties. Under the hypothesis that the offer changes no outcome, 10,640,128 of 16,777,216 possible label flips across the 24 two-wave blocks give at least this large a difference in either direction (63.4%). The data give little reason to distinguish the workflows on this measure. They do not establish equal performance. Shared service load could also affect the comparison.

The times to 25% and 50% of assignments were 37.96 and 271.14 seconds without the offer, 38.67 and 200.27 seconds with it. Only the current workflow reached 70%, at 657.33 seconds. Neither reached 90%. There were no late passes, service losses or spending interventions.

Two sessions of the current workflow lost a turn each to a storage fault in the harness (below). Dropping the two affected pairs leaves 33 against 32 of 46, and mean waits of 331.5 and 314.7 seconds: the same picture.

### What can now be built that failed before?

In 31 pairs both delivered, in 3 only the current workflow delivered, in 2 only the offer did, and in 12 neither did. The next table breaks down outcomes and mean waits by task.

| Task | Current, of 8 | With the offer, of 8 | Mean wait, current | Mean wait, offer |
| --- | ---: | ---: | ---: | ---: |
| Zlib stored | 8 | 8 | 25.8 s | 27.6 s |
| Radix-64 + CRC | 8 | 8 | 42.4 s | 48.2 s |
| Zstd frame | 8 | 7 | 174.9 s | 223.4 s |
| Tar header | 6 | 7 | 492.9 s | 402.1 s |
| X25519 | 3 | 3 | 611.8 s | 554.4 s |
| Zstd Huffman | 1 | 0 | 708.6 s | 720.0 s |

X25519 passed in 6 of 8 Astra sessions and in none of 8 Sol sessions. Huffman passed once in 16. The tar reader passed 13 times in 16 but took much longer than the other new tasks.

<details>
<summary>Where the time difference came from</summary>

Positive numbers mean fewer seconds with the offer. Shared successes saved 929.48 seconds in total, successes only with the offer saved 810.76, successes only without it cost 1,094.78, and pairs with no delivery contributed zero. The table gives averages per pair within each group.

| Group | Pairs | Current delivered | Offer delivered | Seconds saved |
| --- | ---: | ---: | ---: | ---: |
| New tasks | 24 | 22 | 23 | +27.72 |
| Returning anchor: frame | 8 | 8 | 7 | −48.54 |
| Returning frontier: X25519 and Huffman | 16 | 4 | 3 | +23.02 |
| Astra | 24 | 19 | 18 | +23.32 |
| Sol | 24 | 15 | 15 | +3.58 |
| x86-64 | 24 | 17 | 16 | +29.29 |
| ARM64 | 24 | 17 | 17 | −2.40 |
| First wave | 24 | 16 | 18 | +42.14 |
| Second wave | 24 | 18 | 15 | −15.25 |

Leaving one task out at a time gives a mean saving of −2.02 seconds without tar, +4.65 without X25519, +16.49 without zlib, +17.31 without Radix-64, +18.41 without Huffman and +25.84 without the frame. The 48 pairs represent six problems.

</details>

### Did the workflow improve design decisions?

There were 1,834 local proof requests, but no reply used or even mentioned `HEADER`. There was no proof against a missing body and no such interface revision to compare. Authors checked a helper before writing the entry in 21 sessions without the offer and 23 with it. The other 27 and 25 sessions met neither definition in the registration.

With the offer, authors checked their entry before any submission 49 times in 13 sessions, against 2 times in 2 sessions without it. They took 1,171 local actions against 805 and submitted whole programs 394 times against 753. The first prompt was 251 tokens longer and described the entry-first idea. The observations do not isolate the effect of the text, let alone the effect of using a tool nobody ran.

### Progress toward Accord

Every session had one author writing both sides of each helper contract. The earlier controlled Base64 example and the later [tar demonstration](results-tar-delivery.md) test separate builds. Neither is evidence of independent authors in this study.

Both readers audited all 67 deliveries again from the object alone against the customer's chosen contract. Fresh builds reproduced all 67 byte for byte. All stopped on the wrong contract or a missing proof. Native tests passed on the matching hardware: 33 on x86-64 and 34 on Apple ARM64. Lean covers the decoded program; the customer relies on the shared Python front end for the connection to the object and the contract.

### Costs and tradeoffs

The run cost $167.94 and took 3,520 seconds. Including misses, costs were $1.75 per session in both groups and $2.47 per timely delivery without the offer versus $2.55 with it. Astra delivered 37 of 48 at $2.47 a session and Sol 30 of 48 at $1.03. Mean API waits were 177.68 and 171.08 seconds for current and offer respectively. Mean tool times were 166.21 and 162.28 seconds and native test times 1.78 and 0.87. These are recorded subtotals, not the scored waits. API time includes service delays.

In the 31 pairs where both delivered, current and offer programs contained 90,224 and 88,209 code bytes in total, and 4,291,250 and 3,858,826 proof bytes. These sums exclude pairs with a miss.

In quiet timing of 15 matched x86-64 pairs under the bench lock, the offer's library was faster in 6, slower in 4 and level in 5. The programs differed markedly. One X25519 multiplication ran 32 ladders and 16 inversions without the offer (28.2 billion modeled instructions; 1.19 s and 5.13 billion cycles measured), versus 8 ladders and one inversion with it (1.43 billion instructions; 58 ms and 250 million cycles). In an ARM64 pair the modeled counts went the other way, 5.93 versus 22.66 billion instructions. We did not time ARM64. The Huffman delivery took 710 million modeled instructions to produce 15 bytes. The contracts fixed the results, not the work. None of these differences can be attributed to using `HEADER`.

### A fault in the harness

Two sessions failed to create a small file in the proof workspace. The error was "no space left on device" while 226 GiB stayed free; checked afterwards, the scratch volume had 993 of its 1,048,576 file slots left. One of them passed nine submissions later; the other did not deliver. No session was rerun. Workshop files now live on the run's own volume, a storage stop is counted as an incident and not shown to the cOder as a source error, and the postmortem lists such stops.

## 2. Ode Toolchain: what the run exposed and what was repaired

### Where the tools' time went

These are counts and tool seconds for four outcomes of local checks and submissions. A single action may involve many searches.

| Outcome of a tool run | Count | Total | Mean |
| --- | ---: | ---: | ---: |
| Proof search ended at its limit | 245 | 6,345 s | 25.9 s |
| Proof stopped with a named need | 1,925 | 7,260 s | 3.8 s |
| Proof shown | 484 | 1,695 s | 3.5 s |
| Compile or contract error | 219 | 162 s | 0.7 s |

The 245 actions that hit a search limit took 40% of tool time and 19% of elapsed session time. The longest took 135.27 seconds. The 160.56-second action ended at a named proof need, not at the limit. All eight longest sessions (Sol on X25519 or Huffman) spent most of their time in tools. Only three spent most of it in actions ending at a search limit. No limit was tuned for this run. A work budget chosen by the cOder is a candidate for a later experiment.

### Repairs

The table describes the effect at each revision. The result-range rule changed again after the study, as described in section 3.

| Commit | Repair | Evidence |
| --- | --- | --- |
| `c55158f` (before the run) | Translation had dropped the lower end of a result range such as `u64<1..3>`. Both readers had then accepted a function returning zero. This revision stopped such ranges at translation and receipt. | Both original objects refused under the true contract |
| `de73c1e` | Workshop files on the run volume; storage stops counted; postmortem packets cut from 186,690 to 106,539 characters with the same facts | Red to green; 472 passed |
| `02665d9` | Both verifiers kept a width bound for AND, XOR and OR only at 1, 8, 16 and 32 bits, so a 24-bit CRC step kept the bound 2^32-1. They now take the common width from the operands, with soundness proofs in Lean. | 32 errors in 36 cases before; green at 7 to 47 bits; all 67 receipts and 12 references replay to identical bytes |
| `8a08917` | Two stops about a called function's result now say where they come from | Four of six cases failed before; 474 passed |

The two fresh-context code reviews before the run cost $0.29, the four language reviews $0.53, the four postmortem reviewers $2.60 and the four proposal reviews $0.54. No disagreement between the Lean and Rust readers was recorded on any delivery.

## 3. Ode Language: what the tar reader needed

### Where the tar attempts stopped

At the study revision, a result type such as `u64<0..156>` promised a ceiling. It could not promise a positive floor. The tar header keeps a path prefix in bytes 345 to 499, and the customer asks for the end position minus 345. The task accounted for half of the study's failed actions, which comprised 1,415 local proof checks, 1,080 submissions and 21 malformed actions. We grouped the tar messages by wording:

- In 15 of 16 tar sessions authors tried to specify a positive floor. The tools refused such ranges 113 times.
- There were 422 messages about the lower bound or subtraction and 659 about a comparison with zero. Of the latter, 657 mention byte 345. Both families appeared in all 16 sessions.
- Another 18 concern the ceiling of 155. The remaining 48 include syntax and other errors. Thirteen sessions delivered after 2 to 109 submissions.

Five small programs isolate two distinct stops on both targets. With only a ceiling, the caller cannot justify subtracting 345. With the subtraction inside the helper's equation, the proof instead opens the definition of the field's end and asks about byte 345. A named equation or a scan in the caller worked. The fifth version, with the positive floor, stopped at translation.

**After the study.** The [reviewed proposal](../PROPOSALS/result-intervals.md) led to one interval for scalar results in `2bc8607`. The fifth version now passes on both targets. That change does not solve the separate problem of opening an equation inside arithmetic. No original outcome or score changed.

### Other boundaries the run met

These are recorded with their evidence and left for separate proposals:

- **Bit comparisons.** Of 150 messages in 18 sessions, 141 were on X25519, 5 on the frame and 4 on Huffman. In 37 cases the message was a sample at the search limit, not an established cause.
- **Small words in local buffers.** Of 70 reports about a missing run of bytes in 14 sessions, 69 arose on X25519 and one on Huffman. The ten 4-byte limbs in a 40-byte local buffer illustrate the difficulty of tracking frame memory in 8-byte cells.
- **Ranges of a local buffer across joins** (4 stops) and **computed arguments in an output equation** (29 stops).

The remaining 53 groups are properties of particular designs: a comparison no branch had decided, an input length not yet checked, a syntax slip that the message named.

### Decision

Keep the current workflow as the default. `HEADER` stays experimental. A study of contracts already in the workspace would ask a different question from this offer.

### Evidence and reproduction

- Registration: commit `400187e`, [design](prereg-crucible32-ode2-contract-first-c653.md) and [suite](suites/crucible32-ode2-contract-first-c653.json).
- Scores: [`results-crucible32-ode2-contract-first-c653.json`](results-crucible32-ode2-contract-first-c653.json), SHA-256 `2f4d4ce480419984a3fb5b33a462cef8580699058e725a50d9ef6f22dd6e1a88`, fetched once and published as fetched.
- Timing: pinned run `ode-c32-libraries-20261216T163513-e859f230`, 8 layouts, 16 quiet windows, x86-64 only.
- Modeled instruction counts: an emulator run of all 67 deliveries, which matched the proof-side trace exactly on the 60 deliveries both could finish.
- Proposal: commit `a26019b`, with its four reviews summarized in the file.
- Postmortem: 94 required groups, all decided below; a second extraction after the harness repair adds two storage stops and one reply cut at 32,768 tokens.

![Each matched pair](pairs-crucible32-ode2-contract-first-c653.svg)

## Appendix: recorded sessions and review decisions

<details>
<summary>Model by task, costs, recorded time subtotals and all 96 sessions</summary>

The following tables are the automatic extraction for this study. The API and tool sum is the historical accounting subtotal; it does not include native execution and is not the capped wait used to score deliveries.

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | ---: |
| crucible32-ode2-contract-first-c653 | `radix64_crc` | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.227 · 22.8s api · 3.9s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.187 · 46.1s api · 16.7s ode) | **16/16** ($0.207 · 34.5s api · 10.3s ode) |
| crucible32-ode2-contract-first-c653 | `ustar_file` | 🟩🟩🟩🟩🟥🟩🟩🟩 ($4.901 · 340.0s api · 158.4s ode) | 🟥🟩🟩🟩🟩🟩🟩🟥 ($1.100 · 302.9s api · 92.1s ode) | **13/16** ($3.001 · 321.5s api · 125.3s ode) |
| crucible32-ode2-contract-first-c653 | `x25519` | 🟩🟩🟩🟩🟩🟥🟩🟥 ($3.288 · 180.1s api · 257.4s ode) | 🟥🟥🟥🟥🟥🟥🟥🟥 ($1.368 · 234.5s api · 517.7s ode) | **6/16** ($2.328 · 207.3s api · 387.6s ode) |
| crucible32-ode2-contract-first-c653 | `zlib_stored` | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.182 · 17.9s api · 3.4s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.079 · 23.4s api · 7.9s ode) | **16/16** ($0.130 · 20.6s api · 5.7s ode) |
| crucible32-ode2-contract-first-c653 | `zstd_frame_decode` | 🟩🟩🟩🟥🟩🟩🟩🟩 ($1.794 · 98.9s api · 87.7s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.466 · 140.5s api · 69.8s ode) | **15/16** ($1.130 · 119.7s api · 78.8s ode) |
| crucible32-ode2-contract-first-c653 | `zstd_huffman_literals` | 🟥🟥🟥🟥🟥🟩🟥🟥 ($4.445 · 343.7s api · 366.1s ode) | 🟥🟥🟥🟥🟥🟥🟥🟥 ($2.956 · 341.8s api · 389.7s ode) | **1/16** ($3.700 · 342.8s api · 377.9s ode) |
| **All Crucibles** | **All tasks** | **37/48** ($2.473 · 167.2s api · 146.2s ode; tot $118.70) | **30/48** ($1.026 · 181.5s api · 182.3s ode; tot $49.24) | **67/96** ($1.749; tot $167.94) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible32-ode2-contract-first-c653 | `gpt-6.2-astra` | 🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟥🟥🟩🟥🟩🟩🟩🟥🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩🟩🟥🟩🟩🟥🟩🟩🟥 | 37/48 (77.1%) | $2.473 | 167.2 s | 146.2 s | **313.4 s** | $118.70 |
| crucible32-ode2-contract-first-c653 | `gpt-6.2-sol` | 🟩🟥🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟥🟥🟩🟩🟥 | 30/48 (62.5%) | $1.026 | 181.5 s | 182.3 s | **363.9 s** | $49.24 |
| **crucible32-ode2-contract-first-c653** | **All models** | — | **67/96 (69.8%)** | **$1.749** | **174.4 s** | **164.2 s** | **338.6 s** | **$167.94** |

### crucible32-ode2-contract-first-c653 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `radix64_crc` | `gpt-6.2-astra` | `arm64` | `current_w1` | 🟩 PASS | $0.252 | 23.9 s | 3.5 s | **27.3 s** |
| `radix64_crc` | `gpt-6.2-astra` | `arm64` | `current_w2` | 🟩 PASS | $0.102 | 23.3 s | 3.8 s | **27.1 s** |
| `radix64_crc` | `gpt-6.2-astra` | `arm64` | `headers_w1` | 🟩 PASS | $0.229 | 21.8 s | 3.6 s | **25.4 s** |
| `radix64_crc` | `gpt-6.2-astra` | `arm64` | `headers_w2` | 🟩 PASS | $0.103 | 24.1 s | 3.5 s | **27.6 s** |
| `radix64_crc` | `gpt-6.2-astra` | `x86_64` | `current_w1` | 🟩 PASS | $0.298 | 24.6 s | 4.5 s | **29.0 s** |
| `radix64_crc` | `gpt-6.2-astra` | `x86_64` | `current_w2` | 🟩 PASS | $0.270 | 20.7 s | 4.1 s | **24.8 s** |
| `radix64_crc` | `gpt-6.2-astra` | `x86_64` | `headers_w1` | 🟩 PASS | $0.292 | 23.1 s | 4.4 s | **27.4 s** |
| `radix64_crc` | `gpt-6.2-astra` | `x86_64` | `headers_w2` | 🟩 PASS | $0.271 | 21.0 s | 3.9 s | **24.8 s** |
| `radix64_crc` | `gpt-6.2-sol` | `arm64` | `current_w1` | 🟩 PASS | $0.103 | 31.7 s | 10.3 s | **41.9 s** |
| `radix64_crc` | `gpt-6.2-sol` | `arm64` | `current_w2` | 🟩 PASS | $0.100 | 34.8 s | 15.9 s | **50.7 s** |
| `radix64_crc` | `gpt-6.2-sol` | `arm64` | `headers_w1` | 🟩 PASS | $0.111 | 30.5 s | 7.3 s | **37.8 s** |
| `radix64_crc` | `gpt-6.2-sol` | `arm64` | `headers_w2` | 🟩 PASS | $0.234 | 58.0 s | 22.0 s | **80.1 s** |
| `radix64_crc` | `gpt-6.2-sol` | `x86_64` | `current_w1` | 🟩 PASS | $0.220 | 44.4 s | 21.0 s | **65.3 s** |
| `radix64_crc` | `gpt-6.2-sol` | `x86_64` | `current_w2` | 🟩 PASS | $0.184 | 45.3 s | 23.3 s | **68.6 s** |
| `radix64_crc` | `gpt-6.2-sol` | `x86_64` | `headers_w1` | 🟩 PASS | $0.285 | 72.5 s | 11.5 s | **83.9 s** |
| `radix64_crc` | `gpt-6.2-sol` | `x86_64` | `headers_w2` | 🟩 PASS | $0.259 | 52.0 s | 22.7 s | **74.8 s** |
| `ustar_file` | `gpt-6.2-astra` | `arm64` | `current_w1` | 🟩 PASS | $3.807 | 265.8 s | 213.6 s | **479.4 s** |
| `ustar_file` | `gpt-6.2-astra` | `arm64` | `current_w2` | 🟩 PASS | $6.380 | 429.6 s | 102.2 s | **531.8 s** |
| `ustar_file` | `gpt-6.2-astra` | `arm64` | `headers_w1` | 🟩 PASS | $6.462 | 444.7 s | 163.3 s | **608.0 s** |
| `ustar_file` | `gpt-6.2-astra` | `arm64` | `headers_w2` | 🟩 PASS | $3.590 | 266.4 s | 112.8 s | **379.2 s** |
| `ustar_file` | `gpt-6.2-astra` | `x86_64` | `current_w1` | 🟥 FAIL | $6.664 | 466.6 s | 252.8 s | **719.4 s** |
| `ustar_file` | `gpt-6.2-astra` | `x86_64` | `current_w2` | 🟩 PASS | $5.277 | 382.4 s | 274.2 s | **656.6 s** |
| `ustar_file` | `gpt-6.2-astra` | `x86_64` | `headers_w1` | 🟩 PASS | $2.366 | 149.9 s | 56.3 s | **206.2 s** |
| `ustar_file` | `gpt-6.2-astra` | `x86_64` | `headers_w2` | 🟩 PASS | $4.662 | 314.6 s | 92.1 s | **406.7 s** |
| `ustar_file` | `gpt-6.2-sol` | `arm64` | `current_w1` | 🟥 FAIL | $1.813 | 517.1 s | 202.2 s | **719.3 s** |
| `ustar_file` | `gpt-6.2-sol` | `arm64` | `current_w2` | 🟩 PASS | $0.594 | 178.2 s | 71.8 s | **250.0 s** |
| `ustar_file` | `gpt-6.2-sol` | `arm64` | `headers_w1` | 🟩 PASS | $0.914 | 307.0 s | 114.4 s | **421.4 s** |
| `ustar_file` | `gpt-6.2-sol` | `arm64` | `headers_w2` | 🟩 PASS | $0.314 | 92.6 s | 28.8 s | **121.3 s** |
| `ustar_file` | `gpt-6.2-sol` | `x86_64` | `current_w1` | 🟩 PASS | $1.116 | 207.5 s | 63.1 s | **270.6 s** |
| `ustar_file` | `gpt-6.2-sol` | `x86_64` | `current_w2` | 🟩 PASS | $0.990 | 226.1 s | 83.5 s | **309.5 s** |
| `ustar_file` | `gpt-6.2-sol` | `x86_64` | `headers_w1` | 🟩 PASS | $1.401 | 280.0 s | 67.5 s | **347.6 s** |
| `ustar_file` | `gpt-6.2-sol` | `x86_64` | `headers_w2` | 🟥 FAIL | $1.656 | 615.2 s | 105.7 s | **720.8 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `current_w1` | 🟩 PASS | $3.905 | 130.8 s | 269.6 s | **400.4 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `current_w2` | 🟩 PASS | $1.262 | 107.7 s | 165.5 s | **273.1 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `headers_w1` | 🟩 PASS | $1.450 | 100.2 s | 93.5 s | **193.7 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `headers_w2` | 🟩 PASS | $1.403 | 104.3 s | 63.3 s | **167.6 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `current_w1` | 🟩 PASS | $3.498 | 256.4 s | 318.4 s | **574.9 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `current_w2` | 🟥 FAIL | $7.262 | 317.1 s | 402.9 s | **720.0 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `headers_w1` | 🟩 PASS | $1.731 | 135.6 s | 310.6 s | **446.1 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `headers_w2` | 🟥 FAIL | $5.795 | 288.8 s | 435.7 s | **724.5 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `current_w1` | 🟥 FAIL | $0.689 | 121.5 s | 604.9 s | **726.4 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `current_w2` | 🟥 FAIL | $0.739 | 229.1 s | 537.1 s | **766.2 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `headers_w1` | 🟥 FAIL | $0.804 | 158.5 s | 582.2 s | **740.8 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `headers_w2` | 🟥 FAIL | $0.518 | 122.7 s | 612.6 s | **735.3 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `current_w1` | 🟥 FAIL | $3.698 | 341.2 s | 397.9 s | **739.1 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `current_w2` | 🟥 FAIL | $1.277 | 235.9 s | 502.3 s | **738.2 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `headers_w1` | 🟥 FAIL | $1.665 | 328.8 s | 388.2 s | **716.9 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `headers_w2` | 🟥 FAIL | $1.550 | 337.9 s | 516.5 s | **854.4 s** |
| `zlib_stored` | `gpt-6.2-astra` | `arm64` | `current_w1` | 🟩 PASS | $0.227 | 19.0 s | 3.4 s | **22.4 s** |
| `zlib_stored` | `gpt-6.2-astra` | `arm64` | `current_w2` | 🟩 PASS | $0.083 | 21.4 s | 3.0 s | **24.4 s** |
| `zlib_stored` | `gpt-6.2-astra` | `arm64` | `headers_w1` | 🟩 PASS | $0.229 | 19.6 s | 3.5 s | **23.1 s** |
| `zlib_stored` | `gpt-6.2-astra` | `arm64` | `headers_w2` | 🟩 PASS | $0.125 | 20.1 s | 5.0 s | **25.1 s** |
| `zlib_stored` | `gpt-6.2-astra` | `x86_64` | `current_w1` | 🟩 PASS | $0.308 | 16.4 s | 3.2 s | **19.6 s** |
| `zlib_stored` | `gpt-6.2-astra` | `x86_64` | `current_w2` | 🟩 PASS | $0.086 | 13.2 s | 3.2 s | **16.4 s** |
| `zlib_stored` | `gpt-6.2-astra` | `x86_64` | `headers_w1` | 🟩 PASS | $0.307 | 18.6 s | 3.1 s | **21.7 s** |
| `zlib_stored` | `gpt-6.2-astra` | `x86_64` | `headers_w2` | 🟩 PASS | $0.090 | 14.8 s | 3.0 s | **17.8 s** |
| `zlib_stored` | `gpt-6.2-sol` | `arm64` | `current_w1` | 🟩 PASS | $0.057 | 18.2 s | 2.9 s | **21.1 s** |
| `zlib_stored` | `gpt-6.2-sol` | `arm64` | `current_w2` | 🟩 PASS | $0.032 | 21.0 s | 4.0 s | **25.1 s** |
| `zlib_stored` | `gpt-6.2-sol` | `arm64` | `headers_w1` | 🟩 PASS | $0.099 | 27.9 s | 16.7 s | **44.6 s** |
| `zlib_stored` | `gpt-6.2-sol` | `arm64` | `headers_w2` | 🟩 PASS | $0.030 | 19.2 s | 3.9 s | **23.1 s** |
| `zlib_stored` | `gpt-6.2-sol` | `x86_64` | `current_w1` | 🟩 PASS | $0.152 | 25.8 s | 10.3 s | **36.1 s** |
| `zlib_stored` | `gpt-6.2-sol` | `x86_64` | `current_w2` | 🟩 PASS | $0.075 | 27.6 s | 10.1 s | **37.8 s** |
| `zlib_stored` | `gpt-6.2-sol` | `x86_64` | `headers_w1` | 🟩 PASS | $0.139 | 25.4 s | 9.3 s | **34.7 s** |
| `zlib_stored` | `gpt-6.2-sol` | `x86_64` | `headers_w2` | 🟩 PASS | $0.046 | 21.6 s | 5.9 s | **27.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `current_w1` | 🟩 PASS | $0.890 | 82.3 s | 32.3 s | **114.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `current_w2` | 🟩 PASS | $0.722 | 74.9 s | 50.1 s | **125.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `headers_w1` | 🟩 PASS | $0.684 | 72.6 s | 23.5 s | **96.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `headers_w2` | 🟥 FAIL | $7.930 | 262.7 s | 457.8 s | **720.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `current_w1` | 🟩 PASS | $0.875 | 67.2 s | 28.1 s | **95.3 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `current_w2` | 🟩 PASS | $1.291 | 83.8 s | 29.1 s | **112.9 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `headers_w1` | 🟩 PASS | $1.097 | 79.8 s | 53.8 s | **133.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `headers_w2` | 🟩 PASS | $0.866 | 67.5 s | 26.8 s | **94.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `current_w1` | 🟩 PASS | $0.493 | 128.9 s | 49.4 s | **178.3 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `current_w2` | 🟩 PASS | $0.287 | 86.7 s | 35.6 s | **122.3 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `headers_w1` | 🟩 PASS | $0.525 | 131.5 s | 137.3 s | **268.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `headers_w2` | 🟩 PASS | $0.400 | 121.1 s | 95.4 s | **216.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `current_w1` | 🟩 PASS | $0.678 | 156.9 s | 128.5 s | **285.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `current_w2` | 🟩 PASS | $0.526 | 322.8 s | 36.0 s | **358.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `headers_w1` | 🟩 PASS | $0.315 | 71.0 s | 28.9 s | **100.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `headers_w2` | 🟩 PASS | $0.502 | 105.4 s | 47.5 s | **152.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `current_w1` | 🟥 FAIL | $4.074 | 376.5 s | 350.3 s | **726.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `current_w2` | 🟥 FAIL | $3.218 | 339.7 s | 386.1 s | **725.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `headers_w1` | 🟥 FAIL | $5.529 | 336.2 s | 383.3 s | **719.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `headers_w2` | 🟥 FAIL | $4.614 | 334.5 s | 387.2 s | **721.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `current_w1` | 🟥 FAIL | $4.272 | 350.7 s | 370.2 s | **720.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `current_w2` | 🟩 PASS | $2.706 | 305.8 s | 299.0 s | **604.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `headers_w1` | 🟥 FAIL | $4.574 | 362.2 s | 371.1 s | **733.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `headers_w2` | 🟥 FAIL | $6.573 | 343.9 s | 381.5 s | **725.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `current_w1` | 🟥 FAIL | $3.905 | 297.6 s | 435.6 s | **733.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `current_w2` | 🟥 FAIL | $1.338 | 308.7 s | 423.6 s | **732.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `headers_w1` | 🟥 FAIL | $1.188 | 290.8 s | 473.9 s | **764.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `headers_w2` | 🟥 FAIL | $1.356 | 309.4 s | 410.7 s | **720.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `current_w1` | 🟥 FAIL | $5.003 | 357.4 s | 373.6 s | **731.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `current_w2` | 🟥 FAIL | $2.106 | 365.0 s | 362.3 s | **727.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `headers_w1` | 🟥 FAIL | $5.767 | 361.0 s | 358.4 s | **719.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `headers_w2` | 🟥 FAIL | $2.982 | 444.7 s | 279.9 s | **724.6 s** |

</details>

<details>
<summary>All 94 required decisions</summary>

The postmortem grouped the failed submissions by signature. Of its 94 required items, 2 identify a landed change, 25 point to the proposal, 14 name a boundary that needs its own proposal or experiment, and 53 describe limits of particular attempts. A proposal is not a solved task, and `model_limit` does not mean the model was at fault: it means the stop belongs to that design.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_compare_f35dcd35` | `arith_need_compare` | 410 (2) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The proof must evaluate `terminator(s,345,500)-345` and holds no number for the end of the field together with its floor, so it opens the definition and asks whether s[345] is zero. The sampled stops are at calls whose callee states the offset. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_below_c2c487ba` | `arith_need_below` | 8 (2) | `deferred` | The ladder step needs each value of the scalar bit, and a bit bound allows both. Covering both inside one obligation needs case evidence the proof language does not have. Boundary: proof-only cases, which need a proposal of their own. |
| `cluster:call_contract_args_0702bd22` | `call_contract_args` | 16 (1) | `deferred` | Ten 4-byte words in a 40-byte local buffer: the proof tracks frame memory in 8-byte cells, so the call cannot recover each word. Boundary: partial frame cells, a change to the memory model. |
| `cluster:arith_need_below_ea8a3179` | `arith_need_below` | 6 (1) | `deferred` | The ladder step needs each value of the scalar bit, and a bit bound allows both. Covering both inside one obligation needs case evidence the proof language does not have. Boundary: proof-only cases, which need a proposal of their own. |
| `cluster:arith_need_compare_f819fdef` | `arith_need_compare` | 5 (1) | `model_limit` | A comparison the proof needs here was not decided by a branch on the path, and the bounds of the value leave both answers open. The count groups stops in different functions. |
| `cluster:arith_need_entail_44515096` | `arith_need_entail` | 5 (1) | `model_limit` | A two-byte little-endian size is compared with zero. Byte bounds cannot show the sum is at most zero; that case needs both bytes known to be zero on the path. |
| `cluster:call_contract_args_086ab746` | `call_contract_args` | 5 (1) | `deferred` | The call rule could not bind computed arguments in the callee output equation. Boundary: forwarding computed arguments into an output equation. |
| `cluster:arith_need_below_7014e0c0` | `arith_need_below` | 3 (1) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_below_d202dd5d` | `arith_need_below` | 3 (1) | `model_limit` | The read needs at least 8 input bytes and the path reaching it had not compared `src_len` with 8. The report names the comparison. |
| `cluster:spec_need_open_12f068b2` | `spec_need_open` | 3 (1) | `model_limit` | The search opened a recursive definition at a loop edge or a join and reached its limit. The need shown is a sample from that search, not a root cause. |
| `cluster:arith_need_below_20ee7605` | `arith_need_below` | 2 (1) | `deferred` | The ladder step needs each value of the scalar bit, and a bit bound allows both. Covering both inside one obligation needs case evidence the proof language does not have. Boundary: proof-only cases, which need a proposal of their own. |
| `cluster:arith_need_below_a55fc30b` | `arith_need_below` | 2 (1) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_compare_665a5fc1` | `arith_need_compare` | 2 (1) | `model_limit` | A comparison the proof needs here was not decided by a branch on the path, and the bounds of the value leave both answers open. The count groups stops in different functions. |
| `cluster:arith_need_compare_737b0118` | `arith_need_compare` | 2 (1) | `model_limit` | A comparison the proof needs here was not decided by a branch on the path, and the bounds of the value leave both answers open. The count groups stops in different functions. |
| `cluster:arith_need_entail_aac085cd` | `arith_need_entail` | 2 (1) | `model_limit` | An exact addition must not wrap, and its two operands have only full-word bounds on this path. |
| `cluster:arith_need_entail_e0c0c3ff` | `arith_need_entail` | 2 (1) | `model_limit` | A read or a call needs more input bytes than the facts on the path guarantee. The report gives the missing inequality. |
| `cluster:repeat_submission_84c90df7` | `repeat_submission` | 2 (1) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The proof must evaluate `terminator(s,345,500)-345` and holds no number for the end of the field together with its floor, so it opens the definition and asks whether s[345] is zero. The sampled stops are at calls whose callee states the offset. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_below_44801f74` | `arith_need_below` | 1 (1) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_below_55d97380` | `arith_need_below` | 1 (1) | `model_limit` | The weight header has two formats chosen by comparing its first byte with 128. A byte bound allows both, and the function reached this obligation with no branch on that byte on the path. |
| `cluster:arith_need_below_66904d55` | `arith_need_below` | 1 (1) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_below_c8d85033` | `arith_need_below` | 1 (1) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_compare_4e10cd32` | `arith_need_compare` | 1 (1) | `model_limit` | A comparison the proof needs here was not decided by a branch on the path, and the bounds of the value leave both answers open. The count groups stops in different functions. |
| `cluster:arith_need_entail_0b004798` | `arith_need_entail` | 1 (1) | `model_limit` | A two-word value must fit in one word here, and the high word is not known to be zero on this path. |
| `cluster:arith_need_entail_32a4dc1c` | `arith_need_entail` | 1 (1) | `model_limit` | The search opened a recursive definition at a loop edge or a join and reached its limit. The need shown is a sample from that search, not a root cause. |
| `cluster:arith_need_entail_c5d2cfee` | `arith_need_entail` | 1 (1) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:reg_alloc_no_free_reg_bed5e5c4` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Every call-preserved register on x86-64 was in use. The report lists the live values and the choices; storage stays the choice of the cOder. |
| `cluster:spec_need_open_81b35181` | `spec_need_open` | 1 (1) | `model_limit` | The search opened a recursive definition at a loop edge or a join and reached its limit. The need shown is a sample from that search, not a root cause. |
| `cluster:arith_need_entail_ad3cb848` | `arith_need_entail` | 78 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:compile_or_parse_error_ad03c06f` | `compile_or_parse_error` | 61 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The cOder wrote `u64<345..501>` on a result and the rule that a result range starts at zero refused it: 113 refusals in 15 of the 16 sessions of this task. The proposal removes that rule for scalar results. |
| `cluster:arith_need_entail_5a218d91` | `arith_need_entail` | 55 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_entail_a2240374` | `arith_need_entail` | 51 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_entail_f25af7cc` | `arith_need_entail` | 26 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_entail_1957bc04` | `arith_need_entail` | 22 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_entail_003c9d7c` | `arith_need_entail` | 14 (0) | `fixed` | `02665d96ade65f74ea0f7d131ca819eaa4cef205` — The verifiers kept a width bound for AND, XOR and OR only at 1, 8, 16 and 32 bits, so a 24-bit CRC step kept the bound 2^32-1. Both readers now take the common width from the operands, with a test at 7 to 47 bits. |
| `cluster:arith_need_entail_960d8bb5` | `arith_need_entail` | 11 (0) | `fixed` | `02665d96ade65f74ea0f7d131ca819eaa4cef205` — The verifiers kept a width bound for AND, XOR and OR only at 1, 8, 16 and 32 bits, so a 24-bit CRC step kept the bound 2^32-1. Both readers now take the common width from the operands, with a test at 7 to 47 bits. |
| `cluster:arith_need_entail_ba5bc91b` | `arith_need_entail` | 9 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — Wrapping subtraction was used to get past the missing floor, and the offset then lost its ceiling of 155 at the next call. With a floor the exact subtraction is available. |
| `cluster:place_error_84632a61` | `place_error` | 9 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A guard for a position below 345, which cannot occur, returns before `out` is written. The guard exists only because the floor could not be stated. |
| `cluster:compile_or_parse_error_494a2aee` | `compile_or_parse_error` | 7 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The cOder wrote `u64<345..501>` on a result and the rule that a result range starts at zero refused it: 113 refusals in 15 of the 16 sessions of this task. The proposal removes that rule for scalar results. |
| `cluster:arith_need_entail_54b4caae` | `arith_need_entail` | 6 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_below_2b2d102f` | `arith_need_below` | 5 (0) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_below_ee6dd584` | `arith_need_below` | 5 (0) | `model_limit` | The weight header has two formats chosen by comparing its first byte with 128. A byte bound allows both, and the function reached this obligation with no branch on that byte on the path. |
| `cluster:arith_need_entail_541943c7` | `arith_need_entail` | 5 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_entail_741c1c30` | `arith_need_entail` | 5 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_entail_9d2f43d0` | `arith_need_entail` | 5 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:compile_or_parse_error_860a3aa0` | `compile_or_parse_error` | 5 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The cOder wrote `u64<345..501>` on a result and the rule that a result range starts at zero refused it: 113 refusals in 15 of the 16 sessions of this task. The proposal removes that rule for scalar results. |
| `cluster:arith_need_below_341b64dc` | `arith_need_below` | 4 (0) | `model_limit` | The weight header has two formats chosen by comparing its first byte with 128. A byte bound allows both, and the function reached this obligation with no branch on that byte on the path. |
| `cluster:arith_need_entail_b977aa3b` | `arith_need_entail` | 4 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — Wrapping subtraction was used to get past the missing floor, and the offset then lost its ceiling of 155 at the next call. With a floor the exact subtraction is available. |
| `cluster:spec_need_open_bbb323a5` | `spec_need_open` | 4 (0) | `model_limit` | The search opened a recursive definition at a loop edge or a join and reached its limit. The need shown is a sample from that search, not a root cause. |
| `cluster:arith_need_below_075663f9` | `arith_need_below` | 3 (0) | `model_limit` | The read needs at least 8 input bytes and the path reaching it had not compared `src_len` with 8. The report names the comparison. |
| `cluster:arith_need_below_ce2e3947` | `arith_need_below` | 3 (0) | `model_limit` | The read needs at least 8 input bytes and the path reaching it had not compared `src_len` with 8. The report names the comparison. |
| `cluster:arith_need_below_dd7f0be9` | `arith_need_below` | 3 (0) | `model_limit` | The read needs at least 8 input bytes and the path reaching it had not compared `src_len` with 8. The report names the comparison. |
| `cluster:arith_need_below_f836c874` | `arith_need_below` | 3 (0) | `model_limit` | The weight header has two formats chosen by comparing its first byte with 128. A byte bound allows both, and the function reached this obligation with no branch on that byte on the path. |
| `cluster:arith_need_below_fa51dccd` | `arith_need_below` | 3 (0) | `model_limit` | The read needs at least 8 input bytes and the path reaching it had not compared `src_len` with 8. The report names the comparison. |
| `cluster:arith_need_compare_119cd760` | `arith_need_compare` | 3 (0) | `model_limit` | A comparison the proof needs here was not decided by a branch on the path, and the bounds of the value leave both answers open. The count groups stops in different functions. |
| `cluster:arith_need_compare_79287bc1` | `arith_need_compare` | 3 (0) | `model_limit` | A comparison the proof needs here was not decided by a branch on the path, and the bounds of the value leave both answers open. The count groups stops in different functions. |
| `cluster:arith_need_entail_06de7310` | `arith_need_entail` | 3 (0) | `model_limit` | The result type promises a value below 258 and the value on this path is only known below 512. |
| `cluster:arith_need_entail_584b7e80` | `arith_need_entail` | 3 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:compile_or_parse_error_ea1b7c8e` | `compile_or_parse_error` | 3 (0) | `model_limit` | An `invariant` stated `!=`. The message states the rule and what to write, and the sessions moved on. |
| `cluster:place_error_000e4661` | `place_error` | 3 (0) | `deferred` | A join dropped an indexed range of a local buffer because an argument lies outside the scope the two paths share. Boundary: ranges of local buffers across joins. |
| `cluster:arith_need_below_79ec5d32` | `arith_need_below` | 2 (0) | `model_limit` | The weight header has two formats chosen by comparing its first byte with 128. A byte bound allows both, and the function reached this obligation with no branch on that byte on the path. |
| `cluster:arith_need_below_7eb621c5` | `arith_need_below` | 2 (0) | `model_limit` | The read needs at least 8 input bytes and the path reaching it had not compared `src_len` with 8. The report names the comparison. |
| `cluster:arith_need_below_9d2ff946` | `arith_need_below` | 2 (0) | `model_limit` | The read needs at least 8 input bytes and the path reaching it had not compared `src_len` with 8. The report names the comparison. |
| `cluster:arith_need_below_b00e0a1e` | `arith_need_below` | 2 (0) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_below_e22833a2` | `arith_need_below` | 2 (0) | `model_limit` | The weight header has two formats chosen by comparing its first byte with 128. A byte bound allows both, and the function reached this obligation with no branch on that byte on the path. |
| `cluster:arith_need_below_e23a3a88` | `arith_need_below` | 2 (0) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_below_eb7fe23e` | `arith_need_below` | 2 (0) | `model_limit` | A case the proof needs (a count against a small constant, or an index against a length) is open at this join, return or loop edge. Each is a property of that design. |
| `cluster:arith_need_compare_29b1c4ae` | `arith_need_compare` | 2 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The same expression in a loop invariant, in the entry contract or in a join invariant: evaluating it opens `terminator` at s[345], because no held value of the call carries the floor. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_compare_70d21e3b` | `arith_need_compare` | 2 (0) | `model_limit` | A comparison the proof needs here was not decided by a branch on the path, and the bounds of the value leave both answers open. The count groups stops in different functions. |
| `cluster:arith_need_compare_86773fbe` | `arith_need_compare` | 2 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The same expression in a loop invariant, in the entry contract or in a join invariant: evaluating it opens `terminator` at s[345], because no held value of the call carries the floor. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_compare_95472920` | `arith_need_compare` | 2 (0) | `model_limit` | A comparison the proof needs here was not decided by a branch on the path, and the bounds of the value leave both answers open. The count groups stops in different functions. |
| `cluster:arith_need_compare_b3fd32a6` | `arith_need_compare` | 2 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The same expression in a loop invariant, in the entry contract or in a join invariant: evaluating it opens `terminator` at s[345], because no held value of the call carries the floor. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_compare_d182ff2a` | `arith_need_compare` | 2 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A position returned by a helper has a ceiling and no floor, so `- 345` cannot be shown defined. Where a guard was added, its path below 345 cannot meet a contract that subtracts 345. A lower bound for a result is proposed; the report of this stop was also made plainer in 8a08917. |
| `cluster:arith_need_entail_509dc3f6` | `arith_need_entail` | 2 (0) | `model_limit` | A read or a call needs more input bytes than the facts on the path guarantee. The report gives the missing inequality. |
| `cluster:arith_need_entail_50aefe1f` | `arith_need_entail` | 2 (0) | `model_limit` | A read or a call needs more input bytes than the facts on the path guarantee. The report gives the missing inequality. |
| `cluster:arith_need_entail_b4836246` | `arith_need_entail` | 2 (0) | `model_limit` | A read or a call needs more input bytes than the facts on the path guarantee. The report gives the missing inequality. |
| `cluster:arith_need_entail_d428a16e` | `arith_need_entail` | 2 (0) | `model_limit` | A read or a call needs more input bytes than the facts on the path guarantee. The report gives the missing inequality. |
| `cluster:compile_or_parse_error_438c3103` | `compile_or_parse_error` | 2 (0) | `model_limit` | Two join invariants met at one instruction. The message names both lines and the facts held only in the first. |
| `cluster:compile_or_parse_error_78c48ad2` | `compile_or_parse_error` | 2 (0) | `model_limit` | Two join invariants met at one instruction. The message names both lines and the facts held only in the first. |
| `cluster:compile_or_parse_error_7a5c5100` | `compile_or_parse_error` | 2 (0) | `model_limit` | An `invariant` stated `!=`. The message states the rule and what to write, and the sessions moved on. |
| `cluster:compile_or_parse_error_8dffdc6c` | `compile_or_parse_error` | 2 (0) | `model_limit` | An `invariant` stated `!=`. The message states the rule and what to write, and the sessions moved on. |
| `cluster:compile_or_parse_error_bc338f49` | `compile_or_parse_error` | 2 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The same rule refused `u64<6..513>` on a Huffman helper. The proposal covers it. |
| `cluster:compile_or_parse_error_c308eb97` | `compile_or_parse_error` | 2 (0) | `model_limit` | A missing closing brace. The message names the line where the block began. |
| `cluster:compile_or_parse_error_c5f4d071` | `compile_or_parse_error` | 2 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — The cOder wrote `u64<345..501>` on a result and the rule that a result range starts at zero refused it: 113 refusals in 15 of the 16 sessions of this task. The proposal removes that rule for scalar results. |
| `cluster:place_error_151b200c` | `place_error` | 2 (0) | `model_limit` | A local buffer was named in an `invariant`. The message says which names are visible there and how to carry the fields. |
| `cluster:spec_need_open_235f30a3` | `spec_need_open` | 2 (0) | `model_limit` | The search opened a recursive definition at a loop edge or a join and reached its limit. The need shown is a sample from that search, not a root cause. |
| `cluster:other_46e4f8f2` | `other` | 1 (0) | `proposal` | `paper/PROPOSALS/result-intervals.md` — A self call was written on the same impossible branch. The refusal is right; the branch exists only because the floor could not be stated. |
| `straggler:x25519__gpt-6.2-sol__x86_64__headers_w2` | `meta_speedup` | 4 (0) | `deferred` | Of 855.0 s elapsed, tools took 516.4 s. The 3 actions ending at a search limit accounted for 158.9 s. Test a work budget chosen by the cOder separately. |
| `straggler:x25519__gpt-6.2-sol__arm64__current_w2` | `meta_speedup` | 6 (0) | `deferred` | Of 766.5 s elapsed, tools took 537.1 s. The 9 actions ending at a search limit accounted for 495.0 s. Test a work budget chosen by the cOder separately. |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__headers_w1` | `meta_speedup` | 2 (0) | `deferred` | Of 765.2 s elapsed, tools took 473.9 s. The 10 actions ending at a search limit accounted for 280.6 s. Test a work budget chosen by the cOder separately. |
| `straggler:x25519__gpt-6.2-sol__arm64__headers_w1` | `meta_speedup` | 2 (0) | `deferred` | Of 741.1 s elapsed, tools took 582.2 s. The 9 actions ending at a search limit accounted for 506.8 s. Test a work budget chosen by the cOder separately. |
| `straggler:x25519__gpt-6.2-sol__x86_64__current_w1` | `meta_speedup` | 7 (0) | `deferred` | Of 739.6 s elapsed, tools took 397.9 s. The 18 actions ending at a search limit accounted for 356.0 s. Test a work budget chosen by the cOder separately. |
| `straggler:x25519__gpt-6.2-sol__x86_64__current_w2` | `meta_speedup` | 9 (0) | `deferred` | Of 738.6 s elapsed, tools took 502.3 s. The 9 actions ending at a search limit accounted for 344.1 s. Test a work budget chosen by the cOder separately. |
| `straggler:x25519__gpt-6.2-sol__arm64__headers_w2` | `meta_speedup` | 3 (0) | `deferred` | Of 735.4 s elapsed, tools took 612.5 s. The 8 actions ending at a search limit accounted for 575.1 s. Test a work budget chosen by the cOder separately. |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__current_w1` | `meta_speedup` | 16 (0) | `deferred` | Of 733.8 s elapsed, tools took 435.6 s. The 15 actions ending at a search limit accounted for 276.2 s. Test a work budget chosen by the cOder separately. |

</details>
