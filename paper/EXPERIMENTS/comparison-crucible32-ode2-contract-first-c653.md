# Crucible 32: does offering a contract-first step bring verified software sooner?

**No clear difference, and nobody took the offer up.** Half the cOders were offered a new step: declare a helper's contract with no body, and prove the caller against it before writing the helper. In 48 sessions it was used zero times. Verified deliveries inside twelve minutes were 34 of 48 without the offer and 33 of 48 with it. The run cannot say whether working contract-first helps, because nobody worked that way.

What the run did show is where the time goes. One task produced half of all proof stops, and they trace to one missing promise in the language: a function cannot say that its result is at least some constant. That is now a reviewed proposal.

![Cumulative deliveries and mean waits for the six tasks](delivery-crucible32-ode2-contract-first-c653.svg)

**The study.** Six tasks (a Radix-64 decoder with CRC-24, a tar header reader, a zlib stored block, X25519, Zstandard Huffman literals and a Zstandard frame), two models (`gpt-6.2-astra`, `gpt-6.2-sol`), x86-64 and ARM64, two waves: 48 matched pairs, 96 sessions. Each session had 720 seconds of wall-clock time, from before the first prompt to both verifiers and the native tests. Both workflows had the persistent editor, helper proofs and the repaired proof cache. The only difference was the offer of `HEADER`. The design, the scoring and the five questions below were registered before the run.

## 1. Meta: the five questions asked before the run

### How much sooner does verified working software arrive?

A miss counts as 720 seconds.

| Workflow | Mean wait | By 2 min | By 5 min | By 10 min | By 12 min |
| --- | ---: | ---: | ---: | ---: | ---: |
| Current | 342.7 s | 19 | 26 | 31 | 34 |
| With the offer | 329.3 s | 19 | 27 | 32 | 33 |

The offer's sessions waited 13.4 seconds less on average, 3.9%. Each workflow was the earlier one in 18 pairs, with 12 ties. Flipping the labels within matched blocks gives a difference this large 63% of the time, so the 13 seconds are noise. There were no late passes. Half of the current workflow's assignments had delivered by 271 seconds and half of the offer's by 200 seconds; 70% was reached only by the current workflow, at 657 seconds.

Two sessions of the current workflow lost a turn each to a storage fault in the harness (below). Dropping the two affected pairs leaves 33 against 32 of 46, and mean waits of 331.5 and 314.7 seconds: the same picture.

### What can now be built that failed before?

Nothing that the offer explains. 31 pairs delivered both ways, 3 only without the offer, 2 only with it, and 12 neither way.

| Task | Current, of 8 | With the offer, of 8 | Mean wait, current | Mean wait, offer |
| --- | ---: | ---: | ---: | ---: |
| Zlib stored | 8 | 8 | 25.8 s | 27.6 s |
| Radix-64 + CRC | 8 | 8 | 42.4 s | 48.2 s |
| Zstd frame | 8 | 7 | 174.9 s | 223.4 s |
| Tar header | 6 | 7 | 492.9 s | 402.1 s |
| X25519 | 3 | 3 | 611.8 s | 554.4 s |
| Zstd Huffman | 1 | 0 | 708.6 s | 720.0 s |

The hard end is where the room is. X25519 passed in 6 of 8 Astra sessions and in none of 8 Sol sessions. Huffman passed once in 16. The tar header passed 13 times in 16 but took ten times as long as the two easy tasks, for the reason section 3 gives.

### Did the workflow improve design decisions?

It cannot be judged: `HEADER` was never used and never mentioned in a reply, in 1,834 local proof requests across the study. The sessions with the offer did behave differently. They checked their entry function before any submission 49 times against 2, made 1,171 local actions against 805, and submitted whole programs 394 times against 753. The offer's first prompt was 251 tokens longer and described the entry-first idea, so these differences may come from the text. They are observations after assignment, not an effect of a tool nobody ran.

### Progress toward Accord

None from this run. Every session was one author writing both sides of each helper contract, so nothing here shows Bob proving a caller before Alice delivers. The evidence for that remains the earlier controlled work on a Base64 decoder, where a caller's proof was frozen before the suppliers' helpers existed and then replayed against each of them.

What the run does add is a check of the finished deliveries. All 67 were audited again from their object files alone by both readers against the customer's contract, rebuilt cold to identical bytes, and refused when given the wrong contract or no proof. All 67 passed the native tests on physical x86-64 and Apple ARM64 hardware.

### Costs and tradeoffs

The run cost $167.94 and took 3,520 seconds. Per delivery on time that is $2.47 without the offer and $2.55 with it. By model, Astra delivered 37 of 48 at $2.47 a session and Sol 30 of 48 at $1.03. A session spent on average about 175 seconds waiting for the model and 165 seconds in Ode's tools.

Execution cost belongs to the designs, not to the workflow. In quiet timing of 15 matched x86-64 pairs under the bench lock, the offer's library was faster in 6, slower in 4 and level in 5. The spread inside one task is far larger than any workflow difference. One delivered X25519 runs 32 ladders and 16 inversions to do its work, 28.2 billion modeled instructions and 1.19 seconds; another runs 8 ladders and one inversion, 1.43 billion instructions and 58 milliseconds. On ARM64 the order of the two workflows was the reverse. The single Huffman delivery executes 710 million instructions to produce 15 bytes. Both verifiers accept all of these: the contract fixes the result, not the work.

### A fault in the harness

Two sessions failed to create a small file in the proof workspace. The error was "no space left on device" while 226 GiB stayed free; checked afterwards, the scratch volume had 993 of its 1,048,576 file slots left. One of them passed nine submissions later; the other did not deliver. No session was rerun. Workshop files now live on the run's own volume, a storage stop is counted as an incident and not shown to the cOder as a source error, and the postmortem lists such stops.

## 2. Ode Toolchain: what the run exposed and what was repaired

### Where the tools' time went

| Outcome of a tool run | Count | Total | Mean |
| --- | ---: | ---: | ---: |
| Proof search ended at its limit | 245 | 6,345 s | 25.9 s |
| Proof stopped with a named need | 1,925 | 7,260 s | 3.8 s |
| Proof shown | 484 | 1,695 s | 3.5 s |
| Compile or contract error | 219 | 162 s | 0.7 s |

A search that ends at its limit takes seven times as long as any other answer, up to 160 seconds, and such searches took two fifths of all tool time and a fifth of all session time. The eight slowest sessions, all Sol on X25519 or Huffman, spent most of their clock this way. No limit was changed for this run or after it. Letting the cOder choose how much work a search may do is a candidate for a later experiment.

### Repairs

| Commit | Repair | Evidence |
| --- | --- | --- |
| `c55158f` (before the run) | A result range such as `u64<1..3>` lost its lower end in translation, and both readers then accepted a function returning zero. Such a range is now refused at translation and at the receipt. | Both original objects refused under the true contract |
| `de73c1e` | Workshop files on the run volume; storage stops counted; postmortem packets cut from 186,690 to 106,539 characters with the same facts | Red to green; 472 passed |
| `02665d9` | Both verifiers kept a width bound for AND, XOR and OR only at 1, 8, 16 and 32 bits, so a 24-bit CRC step kept the bound 2^32-1. They now take the common width from the operands, with soundness proofs in Lean. | 32 errors in 36 cases before; green at 7 to 47 bits; all 67 receipts and 12 references replay to identical bytes |
| `8a08917` | Two stops about a called function's result now say where they come from | Four of six cases failed before; 474 passed |

The two fresh-context code reviews before the run cost $0.29, the four language reviews $0.53, the four postmortem reviewers $2.60 and the four proposal reviews $0.54. No disagreement between the Lean and Rust readers was recorded on any delivery.

## 3. Ode Language: one missing promise, and the boundaries met

### Half the stops came from one rule

A result type such as `u64<0..156>` promises a ceiling. It cannot promise a floor: `u64<345..501>` is refused. The tar header keeps a path prefix in bytes 345 to 499, and the customer's contract speaks of the end of that field minus 345.

- In 15 of the 16 tar sessions the cOder wrote a floor on a result and was refused, 113 times.
- All 16 then met one of two stops, 1,081 times: the caller cannot show that a returned position is at least 345, or the caller opens the definition of the field's end and asks whether byte 345 is zero.
- The task produced 1,260 of the study's 2,516 failed actions (1,415 local proof requests, 1,080 submissions and 21 malformed actions). Thirteen sessions delivered, after 2 to 109 submissions. One delivered program carries a helper that returns 0 whatever it reads, called on a branch that can never run, only to carry the bound into the caller's proof.

Five reduced spellings of the same small program reproduce each outcome on both targets: two stop as recorded, one is refused by the rule, and the two that pass are the ones that hide the customer's expression behind a name or give up the helper.

The proposal, [`paper/PROPOSALS/result-intervals.md`](../PROPOSALS/result-intervals.md), is to let the range of a scalar result start above zero. Four independent reviews all chose it over keeping the rule and over general comparisons in `ensures`, on two conditions: build it as one interval, not a second mechanism beside the ceiling; and treat the printed example as the first test, since none of them would accept from reading the code that it passes. **Nothing in the verifiers or the contract format has been changed. The decision is open.**

### Other boundaries the run met

These are recorded with their evidence and left for separate proposals:

- **Cases the proof cannot split.** The X25519 ladder needs each value of a scalar bit inside one obligation (150 stops in 18 sessions).
- **Small words in local buffers.** Frame memory is tracked in 8-byte cells, so ten 4-byte limbs in a local buffer cannot be passed to a helper (70 stops in 14 sessions).
- **Ranges of a local buffer across joins** (4 stops) and **computed arguments in an output equation** (29 stops).

The remaining 53 groups are properties of particular designs: a comparison no branch had decided, an input length not yet checked, a syntax slip that the message named.

### Decision

Keep the current workflow as the default. `HEADER` stays experimental and is not promoted: offered, it was not used. The question it was meant to answer, whether settling contracts first finds better designs sooner, needs an experiment in which the contracts are already in the workspace. That design is drafted and waits for a decision, as does the proposal above.

### Evidence and reproduction

- Registration: commit `400187e`, [`prereg-crucible32-ode2-contract-first-c653.md`](prereg-crucible32-ode2-contract-first-c653.md) and the suite file beside it.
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
| `straggler:x25519__gpt-6.2-sol__x86_64__headers_w2` | `meta_speedup` | 4 (0) | `deferred` | Tool time, not model time, filled these sessions. Across the study 245 searches ended at the limit after 26 s on average and up to 160 s, 6,345 s in all, a fifth of all session time. No budget was tuned for the run. A work budget chosen by the cOder is a candidate for a later experiment. |
| `straggler:x25519__gpt-6.2-sol__arm64__current_w2` | `meta_speedup` | 6 (0) | `deferred` | Tool time, not model time, filled these sessions. Across the study 245 searches ended at the limit after 26 s on average and up to 160 s, 6,345 s in all, a fifth of all session time. No budget was tuned for the run. A work budget chosen by the cOder is a candidate for a later experiment. |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__headers_w1` | `meta_speedup` | 2 (0) | `deferred` | Tool time, not model time, filled these sessions. Across the study 245 searches ended at the limit after 26 s on average and up to 160 s, 6,345 s in all, a fifth of all session time. No budget was tuned for the run. A work budget chosen by the cOder is a candidate for a later experiment. |
| `straggler:x25519__gpt-6.2-sol__arm64__headers_w1` | `meta_speedup` | 2 (0) | `deferred` | Tool time, not model time, filled these sessions. Across the study 245 searches ended at the limit after 26 s on average and up to 160 s, 6,345 s in all, a fifth of all session time. No budget was tuned for the run. A work budget chosen by the cOder is a candidate for a later experiment. |
| `straggler:x25519__gpt-6.2-sol__x86_64__current_w1` | `meta_speedup` | 7 (0) | `deferred` | Tool time, not model time, filled these sessions. Across the study 245 searches ended at the limit after 26 s on average and up to 160 s, 6,345 s in all, a fifth of all session time. No budget was tuned for the run. A work budget chosen by the cOder is a candidate for a later experiment. |
| `straggler:x25519__gpt-6.2-sol__x86_64__current_w2` | `meta_speedup` | 9 (0) | `deferred` | Tool time, not model time, filled these sessions. Across the study 245 searches ended at the limit after 26 s on average and up to 160 s, 6,345 s in all, a fifth of all session time. No budget was tuned for the run. A work budget chosen by the cOder is a candidate for a later experiment. |
| `straggler:x25519__gpt-6.2-sol__arm64__headers_w2` | `meta_speedup` | 3 (0) | `deferred` | Tool time, not model time, filled these sessions. Across the study 245 searches ended at the limit after 26 s on average and up to 160 s, 6,345 s in all, a fifth of all session time. No budget was tuned for the run. A work budget chosen by the cOder is a candidate for a later experiment. |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__current_w1` | `meta_speedup` | 16 (0) | `deferred` | Tool time, not model time, filled these sessions. Across the study 245 searches ended at the limit after 26 s on average and up to 160 s, 6,345 s in all, a fifth of all session time. No budget was tuned for the run. A work budget chosen by the cOder is a candidate for a later experiment. |

</details>
