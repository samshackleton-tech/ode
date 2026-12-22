# Crucible 33: do forecasts lead to faster code?

**Keep the assembly listing as the default.** Sessions with cycle estimates cost 18% more in model fees. The average wait for delivery was 17 seconds longer, counting a miss as six minutes. We did not establish a speed gain on hardware. The simulator picked the faster of two finished programs in 12 of 14 clear comparisons on AMD Zen 5. That ranking advantage did not carry over to either of the other processors.

Ode lets an author choose instructions and supply a proof that the machine code meets a contract: a precise statement of what the caller must provide and what the code must do. The customer chooses the contract in advance. We call that choice the *order*.

In this [Crucible](CRUCIBLE-LOOP.md) we asked two language models, GPT-6.2 Astra and Sol, to speed up six working programs. They delivered **87 replacements in 96 attempts**. Of those, 69 beat their starting code.

We chose work a proof verifier needs: finding line ends, reading decimal and hexadecimal numbers, recognizing contract identifiers, checking an arithmetic step and hashing bytes. The [five new reader functions](../../examples/reading/blocks.ode) reproduce ten faster programs, one per function on each of two architectures. The [six mathematical results](../../examples/reading/README.md) cover those five jobs and BLAKE3 compression.

A proof can also show which work to remove. In a separate [decimal example](#nine-tests-the-machine-can-skip) the proof ruled out nine overflow exits. Removing the tests made the machine code smaller and the proof **larger**.

[Registration](prereg-crucible33-ode2-forecast.md) · [Session results](results-crucible33-ode2-forecast.md) · [Recorded data](results-crucible33-ode2-forecast.json) · [Review decisions](review-crucible33-ode2-forecast.md)

## 1. Meta: the experiment and the three questions

Each author, or *cOder*, works in [Workshop](workshop.py). `ASM` lists the instructions and register assignments. `PROVE` gives a local preview: it checks the entry function the customer calls, or a helper it calls in turn. Only `SUBMIT` can deliver the library. The first successful submission is final.

One author in each pair also sees a **forecast**: estimated cycles for a whole call, including the helpers. Calling a helper less often might matter more than saving an instruction inside it. The forecast appears at the start and after each successful preview of the entry against the chosen contract. An identical query costs both authors the same simulation work. Neither sees hardware timings. Each author decides how to use the advice.

We paired 6 tasks × 2 models × 2 instruction sets × 2 waves. Within each of the **48 pairs** (`p00` through `p47`), the authors had the same starting source, practice cases, model, target and access to notes. They started together. A seeded draw assigned the two workflows to seats in the first wave. The second wave reversed the assignment.

Each author had 360 seconds, including model replies, tools, both audits and native tests. A miss counts as 360 seconds of waiting and leaves the starting program in service. It earns no delivery. The baseline is the matched listing session. Earlier Crucibles had different tasks and rules.

### Did the offer help on the machine?

We tested the same x86-64 programs on Zen 5 and Intel Ice Lake to see whether the result transferred. An AmpereOne virtual machine supplied a separate, exploratory comparison on Arm.

The primary test required at least 5% less time per call on Zen 5 and a two-sided randomization p-value at most 0.05. **The observed reduction was 6.26%, but the p-value was 0.434.** In 1,776 of the 4,096 ways to swap the workflow labels by task and model, the difference was at least as large in one direction or the other. This test does not distinguish the effect from zero.

Each row compares forecast with listing across all 24 assigned pairs for that architecture. Negative changes favor the forecast. The last three columns count decisions for the forecast side based on elapsed time. The rule uses a 5% practical margin and controls the false discovery rate at 5%. “Level” means neither direction met that rule. It does not establish equal speed.

| Processor and role | Time per call | Cycles | p-value | Faster | Level | Slower |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Zen 5](measurements-crucible33-ode2-forecast/zen5.json), primary | −6.26% | −6.3% | 0.434 | 7 | 7 | 10 |
| [Ice Lake](measurements-crucible33-ode2-forecast/icelake.json), transfer | +3.02% | +3.0% | 0.725 | 6 | 8 | 10 |
| [AmpereOne guest](measurements-crucible33-ode2-forecast/ampere1.json), exploratory | +9.40% | No counter | 0.061 | 5 | 9 | 10 |

**Why did the mean favor the forecast on Zen 5 despite seven wins and ten losses?** Listing missed three times on x86-64. In those pairs the forecast programs took only 49%, 37% and 58% as long as the starting code. In `p17`, for example, the spelling reader took 9.71 ns (41.87 cycles) against 26.23 ns (113.16 cycles) for the start. Forecast missed once on x86-64, on compression, where the two sides were level. On Arm there was one listing miss and four forecast misses.

In the 20 x86-64 pairs where **both** delivered, the forecast side took 3.5% more time and 3.5% more cycles on Zen 5 and 13.2% more time and 13.2% more cycles on Ice Lake. In the 19 such Arm pairs it took 8.7% more time. This subset depends on outcomes. It helps explain the result; it does not replace the assigned comparison.

<details>
<summary>Every task, model and processor, including misses</summary>

Each task row covers four pairs per processor. The two model rows each cover twelve. Both x86-64 columns give elapsed time / cycles. The guest has elapsed time only. The task times use the full-precision paired ratios in the registered results. For the additional breakdowns, we took geometric means of the saved ratios, which are rounded to parts per thousand. Identical images at the same entry offset count as exact ties.

| Group | Zen 5 | Ice Lake | AmpereOne guest |
| --- | ---: | ---: | ---: |
| Line end | +3.4% / +3.4% | +27.4% / +27.4% | −2.0% |
| Decimal | +13.7% / +13.6% | +10.3% / +10.3% | +15.5% |
| Hex | −18.5% / −18.5% | −0.7% / −0.7% | +43.8% |
| Spelling | −21.4% / −21.3% | −13.3% / −13.4% | +5.1% |
| Cancellation | −10.0% / −10.1% | −2.5% / −2.4% | +0.2% |
| Compression | +0.1% / +0.1% | +1.4% / +1.5% | −0.1% |
| GPT-6.2 Astra | +13.5% / +13.5% | +27.3% / +27.3% | +15.0% |
| GPT-6.2 Sol | −22.6% / −22.6% | −16.6% / −16.6% | +4.1% |

All seven Zen 5 wins for the forecast side were Sol pairs. Four of the nine misses were on x86-64, all in Sol sessions. The other five were on Arm. Astra delivered in every x86-64 session. These small groups cannot separate model behavior from differences in service or the programs delivered.

The [scoring procedure](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_score.py) takes the mean log ratio over placements, then over pairs, and exponentiates. Under the null of no effect, each of 12 task–model blocks can reverse both waves together. The primary fraction above enumerates all 2¹² choices. The six tasks are the problems studied; the waves are repetitions, not new problems.

</details>

### How close were the predictions?

The operating target was a median absolute error of at most 25% on **new** programs. Both x86 processors missed it. The errors point in opposite directions: the simulator predicted too many cycles for **39 of 42** images on Zen 5 and too few for **40 of 42** on Ice Lake. The authors targeting x86-64 saw only Zen 5 forecasts. The Ice Lake test used the same machine code with a different processor model and a different machine.

![Signed errors in cycles per call. Most Zen 5 estimates are high; most Ice Lake estimates are low.](error-crucible33-ode2-forecast.svg)

Each dot represents a task, the instruction bytes (the *image*) and the position where execution starts (the *entry offset*). The column `n` counts distinct programs per task. Dots stack vertically to separate close values.

The signed error in percent is `100 × (predicted / measured − 1)`. For repeated images we first averaged the measured cycles per call. The table counts absolute errors within each tolerance. The six starting images have their own rows.

| Processor | Set | Median absolute error | Within 10% | Within 25% |
| --- | --- | ---: | ---: | ---: |
| Zen 5 | Replacements | 28.08% | 1/42 | 19/42 |
| Ice Lake | Replacements | 25.98% | 12/42 | 19/42 |
| Zen 5 | Starts | 19.60% | 1/6 | 5/6 |
| Ice Lake | Starts | 31.63% | 1/6 | 2/6 |

Every evaluation case had a forecast. The Arm guest supplied no hardware cycle count for its 40 distinct replacements or six starts. We did not convert elapsed time to cycles.

### Could the simulator pick the quicker program?

On Zen 5, 20 pairs delivered two different programs. Six pairs were too close to call: the larger measured cost was at most 1.05 times the smaller. Of the other 14, the simulator ranked 12 correctly. Choosing the program that executed fewer instructions on the same eight inputs got seven right.

The fractions below count correct directions among clear comparisons. A predicted tie earns half a hit. We used cycles on x86-64 and elapsed time in the guest. When comparing two deliveries, only on Zen 5 did the forecast beat both 50% and instruction counting.

| Processor | Pairs | Too close | Forecast | Instructions | Forecast vs. start | Count vs. start |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Zen 5 | 20 | 6 | 12/14 | 7/14 | 34/36 | 33/36 |
| Ice Lake | 20 | 7 | 5.5/13 | 6/13 | 32/36 | 33/36 |
| AmpereOne guest | 17 | 6 | 5.5/11 | 6/11 | 32/35 | 32/35 |

Two Arm pairs delivered identical images. The last two columns ask the easier question: was a delivery quicker than its own start? Eight comparisons per processor were too close. Neither ranking test uses a retained start as a delivery. The 5% exclusion here is distinct from a hardware decision of “level.”

### What did a customer receive, and when?

A delivery had to meet the chosen contract on the right target with the C calling convention, pass both proof readers and pass native tests before the deadline. This table includes the cost of misses. The wait is time to delivery, capped at 360 seconds.

| Workflow | By 120 s | By 300 s | By 360 s | Mean wait | Total cost | Cost per delivery |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Listing | 0 | 11 | 44/48 | 310.48 s | $79.8470 | $1.81 |
| Forecast | 0 | 5 | 43/48 | 327.51 s | $94.4998 | $2.20 |

Both delivered in 39 pairs, listing alone in five and forecast alone in four. Every pair had at least one delivery. There were no late passes. The forecast cost 18.35% more and added 17.03 seconds of capped wait on average. The time allowance was equal; the expenditure was not. Both models had the same optional access to their own practice notes: 45 listing and 39 forecast sessions retrieved 104 files, all for the intended target.

Here each workflow had eight attempts per task. The final three columns compare the **87 deliveries** with their starting programs: 44 on x86-64 and 43 on Arm. We count each x86-64 delivery once because all 44 decisions agreed on Zen 5 and Ice Lake. Arm decisions use the guest’s elapsed time.

| Task | Listing | Forecast | Wait, listing | Wait, forecast | Faster | Level | Slower |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Line end | 7 | 7 | 290.0 s | 317.5 s | 14 | 0 | 0 |
| Decimal | 8 | 7 | 303.2 s | 331.9 s | 15 | 0 | 0 |
| Hex | 7 | 7 | 329.9 s | 339.6 s | 10 | 2 | 2 |
| Spelling | 7 | 8 | 319.9 s | 318.8 s | 15 | 0 | 0 |
| Cancellation | 7 | 8 | 313.7 s | 314.0 s | 15 | 0 | 0 |
| Compression | 8 | 6 | 306.1 s | 343.2 s | 0 | 14 | 0 |
| **Total** | **44** | **43** | **310.5 s** | **327.5 s** | **69** | **16** | **2** |

Listing produced 35 of the faster replacements and forecast 34. In the 39 pairs where both delivered, listing supplied 43,949 bytes of code and 2,760,438 bytes of proof. Forecast supplied 47,863 and 2,919,054. These are sums over deliveries, not the size of a library containing just one implementation per task.

<details>
<summary>Who saw what and where the time went</summary>

Each row below covers 24 attempts. Wait includes the deadline charge. API and tool columns are recorded subtotals per attempt. They include work that finished after the window and omit some phases such as the native tests. They do not add up to the capped wait.

| Author | Workflow | Delivered | Wait | API | Tools | Cost |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Astra | Listing | 24 | 305.32 s | 226.66 s | 77.70 s | $65.7034 |
| Astra | Forecast | 23 | 335.30 s | 226.93 s | 107.87 s | $82.2738 |
| Sol | Listing | 20 | 315.64 s | 281.83 s | 37.56 s | $14.1436 |
| Sol | Forecast | 20 | 319.71 s | 240.86 s | 47.27 s | $12.2260 |

The cost difference came from Astra. Its forecast sessions cost $16.57 more in total, while Sol’s cost $1.92 less. The two workflows had the same number of assignments for each model.

The run took 2,840.68 seconds with 12 workers and 24 tool slots. The median delay between paired starts was 2.32 ms, the largest 10.59 ms. The scheduler drained the first wave before starting the second. Shared service load and order may matter. No spending or storage stop intervened.

The ledger covers 5,500 requests to the models. The table separates local tool use from submission. An action can include several edits. The forecast counts here exclude the initial display.

| Activity | Listing | Forecast |
| --- | ---: | ---: |
| Actions including submissions | 2,527 | 2,879 |
| Edits | 2,524 | 2,450 |
| Assembly listings requested | 971 | 818 |
| Entry proofs requested | 1,381 | 1,912 |
| Helper proofs requested | 110 | 84 |
| Forecasts computed after previews | 649 | 1,085 |
| Forecasts displayed after previews | 0 | 1,085 |
| Submissions | 44 | 44 |

**A proof of which contract?** Both verifiers accepted 1,735 entry previews. Only 1,734 met the customer’s order. In `p30` both verifiers accepted one compression draft against a different contract. Workshop pointed out the difference and gave no forecast. The author later delivered a version that met the chosen contract.

Of the 47 sessions that saw a forecast after a preview, 45 made another proof or submission request before the deadline. Seeing a number is not the same as using it. Among sessions that delivered and previewed more than one distinct binary, 21 of 43 forecast authors delivered a preview with the lowest predicted cost. So did 21 of 40 listing authors who never saw those costs. These were practice predictions. They did not determine which program we measured.

</details>

<details>
<summary>Workloads, code placement and the two clocks</summary>

The [workload](forecast.py) has eight equally weighted practice calls and eight separate evaluation calls per task. The simulator follows the decoded instructions, calls and byte dependencies for one invocation with hot data and correct branch prediction. We sealed every evaluation forecast before timing on the pinned Linux runners. We did not fit any parameter to these observations.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_bench.py) placed the start and both alternatives at matched positions in eight layouts per pair. It checked the bytes in memory, including helpers, and compared results before and after timing. The [clock loop](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_clock.rs) ran 12 batches per placement, targeting 8 ms per batch. Each repetition made all eight calls. The clock includes the calling loop; no overhead was subtracted. The three processes ran in all six orders, then the original order and its reverse. All 576 placements per processor passed the quiet-load checks on the first attempt.

The `bench-hashes` clocks and comparison rule at `d4c88a44ad51f855fbdfd9569e3db0482dc14655` judged each set of 24 comparisons together. Time determines the verdict; cycles help explain it. The three processor files above give every `pNN` pair’s mean nanoseconds, cycles where available, estimates, dynamic instructions, sizes, image identities, three comparisons and retained starts. Repeated timings of identical bytes need not be numerically equal.

</details>

## 2. Ode Toolchain: what an author can use

### Nine tests the machine can skip

A proof that an error exit is impossible suggests a question for the cOder: can I delete the test? The decimal reader returns a 32-bit number or 2³² on error. The [starting loop](../../examples/reading/decimal_word.ode) checks for overflow after every digit. For a separate exercise we put those checks back into a copy of the [short path](../../examples/reading/blocks.ode), which handles up to ten digits.

```ode
unroll j in 1..10 {
    if v >= 4294967296 { return 4294967296 }  // added for the exercise
    if j == s.len { return v }
    // Validate and append the next digit.
}
if v >= 4294967296 { return 4294967296 }      // keep the tenth test
```

The block expands nine times, for `j` from 1 through 9. At the top of each copy, `v` contains the first `j` digits. Even nine nines give only 999,999,999. The proof marks each added test with a `t dead` record. It tells the verifier to check the arithmetic that rules out the overflow exit.

At the ninth test the last eight digits contribute at most 99,999,999. To reach 4,294,967,296 the first digit would have to be at least 42. Its character code would have to be at least 48 + 42 = 90. But a digit’s code is at most 57. Combining the bounds gives the final proof row, **−33 ≥ 0**, a contradiction.

We removed just the test inside the repeated block. The table compares the two builds under the same contract. Instructions count the whole function; `s` records are arithmetic steps in its proof.

| Target | Short path | Instructions | Code bytes | Proof bytes | `s` records |
| --- | --- | ---: | ---: | ---: | ---: |
| x86-64 | With nine extra tests | 288 | 1,131 | 67,532 | 769 |
| x86-64 | Final test only | 243 | 897 | 122,819 | 1,484 |
| AArch64 | With nine extra tests | 304 | 1,216 | 97,127 | 765 |
| AArch64 | Final test only | 241 | 964 | 179,742 | 1,480 |

**The smaller program used more arithmetic in its proof.** In the larger program each overflow test supplied a bound on the path that continued. Without the test, the proof derived the bound from other facts. Both verifiers accepted all four builds. Each build passed [3,228 native comparisons](tasks/decimal_word_native.c), including changes to every digit of `4294967295` and long inputs with leading zeros. These are not timings.

The tenth check matters. Remove that too and the prover reports `no proof found`. That verdict alone does not show the code is wrong. A separate execution of the decoded instructions on `4294967297` returned 4,294,967,297 on both targets instead of the error value 4,294,967,296. Testing with 4,294,967,296 itself would have missed the mistake.

Length alone cannot rule out a valid number. For instance, `00000000001` has eleven digits and still means one. The long path keeps its loop.

<details>
<summary>Inspect the ninth contradiction in the proof</summary>

Use the tools at `e6b86e26` with [both verifiers built](../../docs/QUICKSTART.md). Copy `examples/reading/blocks.ode` to `checked.ode` at the repository root. Insert only the line marked `added for the exercise`, immediately inside `unroll j in 1..10`. The [chosen contract ID](tasks/decimal_word.json) comes from the task, not the new object.

```sh
id=e77dynin5slf5gx3aiikcd263i223qij2mvpvw4xreeq4fb3fy6q
ODE_PROOF_CACHE=0 ./ode pack checked.ode --store examples/reading \
  --fn decimal_word --c-abi --verifier both --target x86_64 --out checked.o
./ode advise checked.o --expect-contract "$id" --line 2101
```

On x86-64 the group spans proof lines 2101–2121 at byte offset 890. On `arm64` use line 2089; the group ends at 2109 at offset 952. The reader checks the complete proof before explaining the selected group. We matched each group to its instruction, not just to a repeated line of source. On each target the shorter program’s proof still has ten other `t dead` records. One such record rules out one way of reaching an exit in a particular proof state. It is not a general license to delete the instruction.

For `4294967297` the interpreter followed 177 instructions with the nine extra tests and 150 without them on x86-64; on AArch64 the counts were 161 and 125. The cOder must still verify the edited bytes against the same order, check that the order states everything the customer needs and measure any claimed speedup. The study did not test whether proof feedback suggested the original optimization.

</details>

### Which programs can the reader use?

A proof reader needs to find record boundaries, parse numbers, check digest spellings, combine arithmetic rows and hash bytes. The [example](../../examples/reading/README.md) connects the chosen equations for those jobs to mathematical answers in Lean. Its cancellation test checks an eligible final addition, not the derivation of its premises. The hash entry computes all 64 bytes of a BLAKE3 compression, not the whole hash.

We inspected all 87 deliveries and combined five reader implementations in `blocks.ode`. These choices came **after** the study. We favored readable schedules, not necessarily the fastest code. Compression kept its original implementation. The tables identify the measured images reproduced by the five readers: `L` means listing and `F` forecast. Times are means per call. The ratio is the geometric mean of the paired time ratios across placements, relative to that pair’s own start.

| x86-64 | Pair | Code / proof bytes | Zen 5: ns / cycles | Ratio | Ice Lake: ns / cycles | Ratio |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Line end | p03 F | 541 / 29,848 | 15.59 / 67.25 | 0.498 | 52.62 / 104.99 | 0.665 |
| Decimal | p16 L | 897 / 122,819 | 3.87 / 16.70 | 0.587 | 13.97 / 27.87 | 0.662 |
| Hex | p19 L | 503 / 34,114 | 6.85 / 29.53 | 0.813 | 17.81 / 35.52 | 0.720 |
| Spelling | p25 F | 210 / 52,465 | 12.37 / 53.38 | 0.472 | 43.00 / 85.72 | 0.538 |
| Cancellation | p45 L | 433 / 20,330 | 8.16 / 35.19 | 0.578 | 24.16 / 48.23 | 0.555 |

Here are the corresponding Arm images. The AmpereOne guest had no cycle counter.

| AArch64 | Pair | Code / proof bytes | Guest ns | Ratio |
| --- | --- | ---: | ---: | ---: |
| Line end | p31 F | 572 / 27,226 | 35.35 | 0.505 |
| Decimal | p42 L | 964 / 179,742 | 8.79 | 0.724 |
| Hex | p22 L | 668 / 69,255 | 10.58 | 0.578 |
| Spelling | p20 F | 284 / 51,991 | 44.95 | 0.584 |
| Cancellation | p27 L | 388 / 19,948 | 17.04 | 0.535 |

We compared the ten reader builds at `7f881ddd` with the objects measured in the study. All ten matched the instruction bytes, entry offset and contract. Eight files matched in full. Two had different proofs: the Arm line scanner’s proof shrank from 46,707 bytes to 27,226, while the x86-64 cancellation proof grew from 20,301 to 20,330. The times belong to the original images.

**What is proved?** [Reading.certify](../../examples/reading/Reading.lean) and [BlockOrder.observed](../../examples/reading/BlockOrder.lean) connect the six mathematical answers to the decoded programs under the linking, loading, separation and entry assumptions. The two verifiers share the Python translation of the object and order. The Lean soundness argument covers the Lean verifier on the decoded statement, not that translation, the Rust verifier binary, the loader, the operating system or the processor.

**What ran?** The [integration driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_use.py) verified each object and compared the loaded instructions with the verified bytes. Then it used the six functions to read their own evidence. Across 18 sets of six functions, including repeated starts, it recognized 8,005 eligible final additions in 12,006 arithmetic groups. It used the general integer reader 14,007 times. Python still directs the calls and does the general arithmetic. This is a test of a composition, not a proof of the whole reader.

### Where did the estimates go wrong?

In line scan `p03`, **both authors beat the start**. On Zen 5 the time per call fell from 31.26 ns (134.91 cycles) to 12.49 ns (53.89 cycles) with listing and 15.59 ns (67.25 cycles) with forecast. The harder question was which replacement would win.

Listing checked eight bytes between loop tests. Forecast checked sixteen, then four, then one. In the traces on the eight evaluation inputs both read 580 input bytes. The forecast version executed fewer instructions, 2,651 against 2,859. Of its 639 conditional branches, 586 were taken. Only 24 of the listing version’s 676 were taken. The Zen 5 model got the direction right. The Ice Lake model reversed it.

Hex pairs `p19` and `p44` were the two clear misses on Zen 5. Each side made 39 calls to a digit helper. Listing used three selections to compute a digit; forecast used early returns. Across the eight inputs the two listings each executed 1,110 instructions and 82 conditional branches. The forecast programs executed 765 and 738 instructions but 145 and 183 conditional branches. Here is what the models and processors said, listing first. Predictions are cycles; the measurements alongside them are ns / cycles.

| Pair | CPU | Predict L | Measure L | Predict F | Measure F |
| --- | --- | ---: | ---: | ---: | ---: |
| p03 | Zen 5 | 56.125 | 12.49 / 53.89 | 86.5 | 15.59 / 67.25 |
| p03 | Ice Lake | 60.125 | 30.78 / 61.44 | 55.75 | 52.62 / 104.99 |
| p19 | Zen 5 | 38 | 6.85 / 29.53 | 27.25 | 7.41 / 31.96 |
| p19 | Ice Lake | 43.375 | 17.81 / 35.52 | 31.5 | 21.50 / 42.89 |
| p44 | Zen 5 | 36.875 | 7.12 / 30.73 | 32 | 9.15 / 39.49 |
| p44 | Ice Lake | 42.25 | 19.24 / 38.41 | 30.125 | 29.88 / 59.61 |

The Arm guest showed a similar reversal on hex pair `p22`: predicted 32.25 against 22.125 cycles, measured 10.58 against 21.22 ns. The starting code took 18.31 ns. The forecast delivery took 15.9% longer. The other regression was `p44` on x86-64. Both were Astra forecast deliveries. This is a small descriptive comparison.

The [simulator](../../advice/README.md) models neither bad branch predictions nor the overlap of calls in the timing loop. It also omits instruction-fetch alignment. The branch counts suggest tests of the model; they are **not** branch-miss measurements. The [adviser repairs](review-crucible33-ode2-forecast.md) address separate errors. We have no measurement of their effect on accuracy.

## 3. Ode Language: how authors dealt with proof limits

**All nine misses came before submission.** Four sessions ended with a provider policy response. Four replies came back too late. One local proof finished after the deadline.

Eight of the nine authors who missed had already obtained a successful preview of an entry. That is not a delivery: the author must choose the file and the full checks must finish in time.

The log calls a submission or a terminal service response a *round*. Its 92 rounds comprise 88 submissions and those four policy responses. One submission stopped in proof search. Its author repaired the program and delivered in the same window.

### One spelling, two proofs

A contract identifier has 51 lowercase base-32 characters (`a`–`z` or `2`–`7`) followed by `a` or `q`. In `p25` the forecast author expanded the first 51 positions into straight-line checks. Search stopped after 3,967 verifier queries. A displayed comparison with 97, the code for `a`, was a **sample**, not a diagnosis of a missing assumption. The author’s second submission used a loop that checked three characters per iteration. It arrived at 310.41 seconds.

The subsequent repair reused a proof pattern only after checking its premises at the next suffix. Both readers now accept the first source too. On x86-64 the flat version took 1,345 primary search requests and 343,802 proof bytes in that development check, against 334 and 52,465 for the loop. Neither the search allowance nor the recorded result changed.

### The same instructions, a different proof obligation

A digit classifier can use `select(c -% 48 < 10, 1, 0)`. Subtraction wraps, so a character below 48 fails the test. On the path where the result is zero the code could be 47 or 58, just below or just above the digit range. To compare it with a specification written as two inequalities, the proof can consider both possibilities at the return. Insert a `join` first, asking each incoming path to establish the same equality, and that return proof comes too late. On each target, adding the join changed neither the bytes nor the contract ID. The direct version was `shown`; at the join the outcome was `no proof found`.

We [kept case splits at returns](../PROPOSALS/cases-at-a-join.md). Four independent reviews rejected a new record for this one situation. One reviewer preferred a broader rule. The review explains why an earlier return could consume its evidence. Two explicit tests at the join cost eight more code bytes on each machine but reduced proof bytes from 1,214 to 368 on x86-64 and from 1,482 to 395 on Arm. A helper with its own contract is another deliberate choice. The compiler makes neither change for the author.

A separate [row decision](../PROPOSALS/row-end.md) resolved a disagreement between readers about an extra trailing zero in a coefficient list. Both require the shortest list. All 87 deliveries and 12 starts already met that rule.

### Post-Mortem Disposition Gate

**Both lists of findings closed without a pending or deferred item.** The original dossier required three decisions. A broader accounting of local work required 117, including the same three. Of these, 85 concern repairs, 24 are covered by the decision on cases, and eight are limits of an author or service. These are counts of observations, not counts of distinct changes or extra successes.

The [engineering record](review-crucible33-ode2-forecast.md) gives the nine misses, all 198 local groups, the fixes and their controls, the two design reviews and the commit IDs. It separates what the four original reviewers saw from the later inspection of all 1,911 local stops and all 87 successful programs.

**Recommendation.** Keep listings available without forecasts. If the question is how proofs can help authors remove work, a useful next comparison would give both sides identical tools and let one side see where its accepted proof ruled out a branch. Have the author decide, require a fresh audit of the edited program against the same contract, and compare execution, proof size and time to delivery. A separate comparison could test the new ability to submit a saved preview. Combining the offers would make their effects hard to distinguish.

## Evidence and reproduction

The [protocol](prereg-crucible33-ode2-forecast.md) at `8614ae29b331b887d3c31d3ac955d36d9930cba0` fixes the [suite](suites/crucible33-ode2-forecast.json), tasks, practice material, assignment and 117 digests. All twelve starts passed both audits and native tests before the run. After it, [receipt](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_receipt.py) with proof reuse disabled reproduced all 87 deliveries byte for byte. It checked the embedded `.ode.ocl` and `.ode.proof` against the recipient’s chosen order and refused a wrong ID and missing evidence. The 4,513,407 native comparisons on the deliveries were tests, not proofs.

The 96 attempts cost **$174.3468** including misses. The $400 admission guard did not fire. The [cost breakdown](review-crucible33-ode2-forecast.md#costs) separates preparation and review from the workflow comparison.

Use the [session JSON](results-crucible33-ode2-forecast.json) for the original grades and the three processor files for measurements. In a processor file, `listing-forecast` compares forecast to listing; `start-listing` and `start-forecast` compare each delivery to its start. If the value of `listing` or `forecast` matches the value of `start` in the same row, that side missed. The image identity includes the SHA-256 of the placed instructions and the entry offset. The same program can occur in several pairs. The tables below come from the stored grades, not a new evaluation.

<details>
<summary>Generate the matrices from the recorded results</summary>

Run at `e6b86e26` with the result files from this report, or at the commit that publishes it. The first command covers all Crucibles through 33 and includes the 96 individual sessions. The second isolates the latest tasks and cost per success. The third restricts the historical view to this run.

```sh
p=paper/EXPERIMENTS
id=crucible33-ode2-forecast
pypy3 -B "$p/crucible.py" summary --all-crucibles
pypy3 -B "$p/crucible.py" summary --suite "Crucible 33 by task=$p/results-$id.json"
pypy3 -B "$p/crucible.py" summary --crucible "$id=$p/results-$id.json"
```

These commands read result files only. Candidate conversations and source drafts are not part of the release. The tables let a reader inspect the measurements and comparisons; they cannot reproduce the authors or rerun the hardware sample from digests alone.

</details>

<details>
<summary>Model × task: outcomes and cost per attempt and per delivery</summary>

The total time in these tables adds the API and tool subtotals. It differs from the capped wait for delivery. Here a green mark requires both audits and native tests within 360 seconds.

## Crucible 33 by task

Each `(Task, Model)` cell gives the recorded `strict_pass` marks for `x86_64` then `arm64`. Within each target the order is `forecast_w1`, `forecast_w2`, `listing_w1`, `listing_w2`. 🟩 means yes, 🟥 no, ⬜ not run. A dash means no attempts. Dollars, API wait seconds and Ode tool seconds are means over attempts, not rounds.

| Task | `gpt-6.2-astra` | `gpt-6.2-sol` | Succeeded | $/task | API s / task | Tool s / task | Total s / task |
| --- | :---: | :---: | ---: | ---: | ---: | ---: | ---: |
| `cancel_pair` | 🟩🟩🟩🟩🟩🟩🟩🟩 ($3.533 · 235.3s api · 81.8s ode) | 🟩🟩🟥🟩🟩🟩🟩🟩 ($0.493 · 239.6s api · 29.5s ode) | 15/16 (93.8%) | $2.013 | 237.5 s | 55.6 s | **293.1 s** |
| `contract_spelling` | 🟩🟩🟩🟩🟩🟩🟩🟩 ($2.618 · 196.6s api · 128.8s ode) | 🟩🟩🟥🟩🟩🟩🟩🟩 ($0.451 · 292.6s api · 59.1s ode) | 15/16 (93.8%) | $1.534 | 244.6 s | 93.9 s | **338.5 s** |
| `decimal_word` | 🟩🟩🟩🟩🟩🟩🟩🟩 ($2.715 · 212.9s api · 109.7s ode) | 🟩🟩🟩🟩🟥🟩🟩🟩 ($0.567 · 265.8s api · 47.3s ode) | 15/16 (93.8%) | $1.641 | 239.3 s | 78.5 s | **317.8 s** |
| `blake3_block` | 🟩🟩🟩🟩🟩🟩🟩🟩 ($4.381 · 261.3s api · 68.7s ode) | 🟥🟩🟩🟩🟥🟩🟩🟩 ($0.597 · 238.9s api · 25.7s ode) | 14/16 (87.5%) | $2.489 | 250.1 s | 47.2 s | **297.3 s** |
| `hex_chunk` | 🟩🟩🟩🟩🟩🟥🟩🟩 ($2.015 · 225.7s api · 114.3s ode) | 🟩🟩🟩🟥🟩🟩🟩🟩 ($0.524 · 270.0s api · 64.5s ode) | 14/16 (87.5%) | $1.270 | 247.9 s | 89.4 s | **337.3 s** |
| `line_end` | 🟩🟩🟩🟩🟩🟩🟩🟩 ($3.236 · 228.9s api · 53.4s ode) | 🟩🟩🟩🟩🟩🟥🟥🟩 ($0.664 · 261.1s api · 28.4s ode) | 14/16 (87.5%) | $1.950 | 245.0 s | 40.9 s | **285.9 s** |

### Crucible 33 by task — Per-Model Totals (per task attempt)

Each row totals one model across all task attempts in this suite.

| Model | Succeeded | Total $ | $/task | $/pass | API s / task | Tool s / task | Total s / task |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `openai/gpt-6.2-astra` | **47/48 (97.9%)** | $147.98 | $3.083 | $3.15 | 226.8 s | 92.8 s | **319.6 s** |
| `openai/gpt-6.2-sol` | **40/48 (83.3%)** | $26.37 | $0.549 | $0.66 | 261.3 s | 42.4 s | **303.8 s** |
| **All 2 models** | **87/96 (90.6%)** | **$174.35** | **$1.816** | **$2.00** | **244.1 s** | **67.6 s** | **311.7 s** |

</details>

<details>
<summary>Model × task across 33 Crucibles, and the 96 individual sessions in this one</summary>

These are the recorded grades for 1,328 attempts. The tasks and grading rules vary across studies. This view sorts the targets by name, Arm first. The task view above puts x86-64 first. In the individual results, “Arm” names the workflow and wave; “Target” names the instruction set.

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell gives the recorded `strict_pass` marks (🟩 yes, 🟥 no) in alphabetical order by target and arm, then mean dollars, API wait seconds and Ode tool seconds per attempt. A dash means no attempts. Each study keeps its own grading rule.

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | `qwen4-max` | All models |
| --- | --- | :---: | :---: | :---: | :---: | ---: |
| Crucible 1 (c166) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.388 · 169.5s api · 26.5s ode) | 🟥🟥🟥🟥 ($0.327 · 625.4s api · 0.0s ode) | **0/8** ($0.357 · 397.5s api · 13.2s ode) |
| Crucible 2 (c170) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.502 · 229.6s api · 91.5s ode) | 🟥🟥🟥🟥 ($0.383 · 779.4s api · 4.4s ode) | **0/8** ($0.442 · 504.5s api · 48.0s ode) |
| Crucible 3 (c175) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.566 · 260.9s api · 119.2s ode) | 🟥🟥🟥🟥 ($0.302 · 654.7s api · 0.0s ode) | **0/8** ($0.434 · 457.8s api · 59.6s ode) |
| Crucible 4 (c178) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.396 · 188.5s api · 41.0s ode) | 🟥🟥🟥🟥 ($0.146 · 125.4s api · 19.7s ode) | **0/8** ($0.271 · 157.0s api · 30.3s ode) |
| Crucible 5 (c183) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($1.318 · 204.7s api · 171.4s ode) | 🟥🟥🟥🟥 ($0.468 · 275.6s api · 66.2s ode) | 🟥🟥🟥🟥 ($0.157 · 147.7s api · 43.8s ode) | **0/12** ($0.647 · 209.3s api · 93.8s ode) |
| Crucible 6 (c196) | `chacha20_poly1305` | — | 🟩🟥🟩🟩 ($1.217 · 168.6s api · 105.6s ode) | 🟥🟥🟥🟥 ($0.364 · 185.4s api · 62.1s ode) | 🟥🟥🟥🟥 ($0.135 · 93.2s api · 33.2s ode) | **3/12** ($0.572 · 149.1s api · 67.0s ode) |
| Crucible 7 (c203) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($1.497 · 169.3s api · 75.2s ode) | 🟥🟥🟥🟥 ($0.393 · 211.9s api · 59.2s ode) | 🟥🟥🟥🟥 ($0.133 · 113.2s api · 52.1s ode) | **0/12** ($0.674 · 164.8s api · 62.1s ode) |
| Crucible 7 (c203) | `zstd_frame_decode` | — | 🟥🟥🟥🟥 ($1.325 · 151.0s api · 28.3s ode) | 🟥🟥🟥🟥 ($0.433 · 216.6s api · 25.1s ode) | 🟥🟥🟥🟥 ($0.103 · 83.9s api · 2.5s ode) | **0/12** ($0.620 · 150.5s api · 18.6s ode) |
| Crucible 8 (c209) | `chacha20_poly1305` | — | 🟩🟩🟩🟥 ($1.061 · 173.2s api · 96.2s ode) | 🟥🟥🟥🟥 ($0.523 · 338.5s api · 39.4s ode) | 🟥🟥🟥🟥 ($0.116 · 102.9s api · 10.4s ode) | **3/12** ($0.567 · 204.9s api · 48.7s ode) |
| Crucible 8 (c209) | `zstd_compressed_block` | — | 🟩🟩🟩🟥 ($1.601 · 289.5s api · 41.4s ode) | 🟩🟩🟩🟥 ($0.546 · 272.9s api · 49.0s ode) | 🟥🟥🟥🟥 ($0.236 · 253.3s api · 9.4s ode) | **6/12** ($0.795 · 271.9s api · 33.3s ode) |
| Crucible 8 (c209) | `zstd_frame_decode` | — | 🟥🟥🟥🟩 ($1.241 · 222.0s api · 16.3s ode) | 🟥🟩🟥🟥 ($0.426 · 226.8s api · 22.1s ode) | 🟥🟥🟥🟥 ($0.110 · 103.3s api · 12.1s ode) | **2/12** ($0.593 · 184.0s api · 16.8s ode) |
| Crucible 9 (c214) | `x25519` | — | 🟥🟥🟥🟥 ($1.746 · 330.6s api · 63.4s ode) | 🟥🟥🟥🟥 ($0.545 · 402.9s api · 73.3s ode) | 🟥🟥🟥🟥 ($0.230 · 231.9s api · 4.6s ode) | **0/12** ($0.840 · 321.8s api · 47.1s ode) |
| Crucible 9 (c214) | `zstd_compressed_block` | — | 🟩🟩🟩🟩 ($1.282 · 221.5s api · 43.5s ode) | 🟩🟥🟥🟥 ($0.628 · 289.6s api · 49.3s ode) | 🟥🟥🟥🟥 ($0.208 · 195.9s api · 6.9s ode) | **5/12** ($0.706 · 235.7s api · 33.2s ode) |
| Crucible 9 (c214) | `zstd_frame_decode` | — | 🟥🟥🟥🟥 ($1.239 · 165.5s api · 21.3s ode) | 🟥🟩🟥🟥 ($0.390 · 243.5s api · 34.6s ode) | 🟥🟥🟥🟥 ($0.122 · 104.8s api · 8.0s ode) | **1/12** ($0.584 · 171.3s api · 21.3s ode) |
| Crucible 10 (c221) | `x25519` | 🟥🟥🟥🟥 ($0.018 · 75.0s api · 74.2s ode) | 🟩🟩🟩🟥 ($1.887 · 361.0s api · 95.3s ode) | 🟥🟥🟥🟥 ($0.562 · 387.6s api · 46.5s ode) | — | **3/12** ($0.822 · 274.5s api · 72.0s ode) |
| Crucible 10 (c221) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.047 · 286.0s api · 9.5s ode) | 🟥🟥🟩🟥 ($1.387 · 308.3s api · 20.6s ode) | 🟥🟥🟥🟩 ($0.415 · 223.6s api · 23.6s ode) | — | **2/12** ($0.616 · 272.6s api · 17.9s ode) |
| Crucible 10 (c221) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.048 · 292.9s api · 13.1s ode) | 🟥🟥🟥🟥 ($1.822 · 303.9s api · 64.2s ode) | 🟥🟥🟥🟥 ($0.617 · 498.6s api · 34.5s ode) | — | **0/12** ($0.829 · 365.1s api · 37.3s ode) |
| Crucible 11 (c239) | `x25519` | 🟥🟥🟥🟥 ($0.034 · 195.8s api · 23.7s ode) | 🟩🟥🟥🟥 ($1.839 · 205.8s api · 166.0s ode) | 🟥🟥🟥🟥 ($0.610 · 489.4s api · 65.3s ode) | — | **1/12** ($0.828 · 297.0s api · 85.0s ode) |
| Crucible 11 (c239) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.045 · 265.3s api · 7.4s ode) | 🟥🟥🟩🟥 ($1.349 · 166.7s api · 31.2s ode) | 🟥🟥🟥🟥 ($0.453 · 249.2s api · 25.7s ode) | — | **1/12** ($0.616 · 227.1s api · 21.4s ode) |
| Crucible 11 (c239) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.045 · 268.2s api · 11.7s ode) | 🟥🟥🟥🟥 ($1.792 · 205.6s api · 54.4s ode) | 🟥🟥🟥🟥 ($0.582 · 469.7s api · 41.3s ode) | — | **0/12** ($0.807 · 314.5s api · 35.8s ode) |
| Crucible 12 (c247) | `x25519` | 🟥🟥🟥🟥 ($0.033 · 177.4s api · 54.2s ode) | 🟥🟩🟥🟩 ($1.939 · 258.3s api · 112.2s ode) | 🟥🟥🟥🟥 ($0.575 · 267.5s api · 159.0s ode) | — | **2/12** ($0.849 · 234.4s api · 108.5s ode) |
| Crucible 12 (c247) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.051 · 322.9s api · 5.5s ode) | 🟥🟥🟩🟥 ($1.339 · 209.4s api · 28.9s ode) | 🟥🟩🟥🟩 ($0.391 · 191.6s api · 27.0s ode) | — | **3/12** ($0.594 · 241.3s api · 20.5s ode) |
| Crucible 12 (c247) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.056 · 366.8s api · 12.4s ode) | 🟥🟥🟥🟥 ($1.794 · 284.4s api · 46.8s ode) | 🟥🟥🟥🟥 ($0.555 · 274.4s api · 49.3s ode) | — | **0/12** ($0.802 · 308.6s api · 36.1s ode) |
| Crucible 13 (c256) | `x25519` | 🟥🟥🟥🟥 ($0.034 · 204.4s api · 47.4s ode) | 🟥🟥🟥🟥 ($1.838 · 346.6s api · 203.8s ode) | 🟥🟥🟥🟥 ($0.588 · 475.6s api · 95.3s ode) | — | **0/12** ($0.820 · 342.2s api · 115.5s ode) |
| Crucible 13 (c256) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.054 · 348.3s api · 11.1s ode) | 🟥🟥🟥🟩 ($1.321 · 246.5s api · 28.8s ode) | 🟥🟥🟥🟥 ($0.487 · 403.3s api · 27.8s ode) | — | **1/12** ($0.621 · 332.7s api · 22.6s ode) |
| Crucible 13 (c256) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.038 · 250.7s api · 8.2s ode) | 🟥🟥🟥🟥 ($1.884 · 366.4s api · 47.1s ode) | 🟥🟥🟥🟥 ($0.573 · 479.6s api · 45.7s ode) | — | **0/12** ($0.832 · 365.6s api · 33.7s ode) |
| Crucible 14 (c264) | `x25519` | 🟥🟥🟥🟥 ($0.029 · 158.1s api · 80.2s ode) | 🟩🟥🟩🟥 ($1.819 · 343.2s api · 255.6s ode) | 🟥🟥🟥🟥 ($0.565 · 459.5s api · 94.5s ode) | — | **2/12** ($0.804 · 320.3s api · 143.4s ode) |
| Crucible 14 (c264) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.052 · 337.0s api · 7.5s ode) | 🟥🟥🟥🟥 ($1.334 · 252.1s api · 32.9s ode) | 🟥🟥🟥🟥 ($0.406 · 322.3s api · 26.6s ode) | — | **0/12** ($0.597 · 303.8s api · 22.3s ode) |
| Crucible 14 (c264) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.052 · 326.7s api · 15.4s ode) | 🟥🟥🟥🟥 ($1.717 · 323.2s api · 53.3s ode) | 🟥🟥🟥🟥 ($0.506 · 410.5s api · 44.2s ode) | — | **0/12** ($0.758 · 353.5s api · 37.7s ode) |
| Crucible 15 (c268) | `x25519` | 🟥🟥🟥🟥 ($0.033 · 198.5s api · 35.4s ode) | 🟥🟩🟩🟩 ($1.670 · 168.2s api · 191.7s ode) | 🟥🟥🟥🟥 ($0.566 · 460.2s api · 154.7s ode) | — | **3/12** ($0.756 · 275.6s api · 127.3s ode) |
| Crucible 15 (c268) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.044 · 267.4s api · 9.3s ode) | 🟥🟩🟥🟩 ($1.240 · 143.1s api · 26.6s ode) | 🟥🟥🟥🟥 ($0.453 · 368.9s api · 28.2s ode) | — | **2/12** ($0.579 · 259.8s api · 21.4s ode) |
| Crucible 15 (c268) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.045 · 270.7s api · 15.4s ode) | 🟥🟥🟥🟥 ($1.806 · 215.6s api · 56.6s ode) | 🟥🟥🟥🟥 ($0.559 · 454.1s api · 49.9s ode) | — | **0/12** ($0.803 · 313.5s api · 40.6s ode) |
| Crucible 16 (c273) | `x25519` | 🟥🟥🟥🟥 ($0.022 · 94.0s api · 50.0s ode) | 🟩🟩🟩🟩 ($1.296 · 115.9s api · 178.4s ode) | 🟥🟥🟥🟥 ($0.579 · 335.0s api · 139.3s ode) | — | **4/12** ($0.632 · 181.6s api · 122.6s ode) |
| Crucible 16 (c273) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.043 · 257.6s api · 11.4s ode) | 🟥🟩🟩🟩 ($1.245 · 142.3s api · 28.1s ode) | 🟥🟥🟥🟥 ($0.442 · 257.7s api · 30.8s ode) | — | **3/12** ($0.577 · 219.2s api · 23.4s ode) |
| Crucible 16 (c273) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.043 · 247.5s api · 20.5s ode) | 🟥🟥🟥🟥 ($1.689 · 187.5s api · 57.5s ode) | 🟥🟥🟥🟥 ($0.524 · 303.2s api · 51.6s ode) | — | **0/12** ($0.752 · 246.1s api · 43.2s ode) |
| Crucible 17 (c278) | `x25519` | 🟥🟥🟥🟥 ($0.038 · 204.2s api · 61.4s ode) | 🟩🟩🟩🟩 ($1.488 · 270.2s api · 160.1s ode) | 🟥🟥🟥🟥 ($0.585 · 486.0s api · 114.0s ode) | — | **4/12** ($0.704 · 320.1s api · 111.8s ode) |
| Crucible 17 (c278) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.039 · 231.0s api · 8.4s ode) | 🟩🟥🟥🟩 ($1.226 · 274.0s api · 35.2s ode) | 🟥🟩🟥🟥 ($0.371 · 223.3s api · 30.8s ode) | — | **3/12** ($0.546 · 242.8s api · 24.8s ode) |
| Crucible 17 (c278) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.039 · 228.8s api · 20.4s ode) | 🟥🟥🟥🟥 ($1.800 · 344.2s api · 51.5s ode) | 🟥🟥🟥🟥 ($0.565 · 463.6s api · 53.0s ode) | — | **0/12** ($0.801 · 345.5s api · 41.7s ode) |
| Crucible 18 (c286) | `x25519` | 🟥🟥🟥🟥 ($0.022 · 104.2s api · 61.4s ode) | 🟩🟩🟩🟩 ($1.625 · 216.0s api · 227.0s ode) | 🟥🟥🟥🟥 ($0.669 · 601.5s api · 186.2s ode) | — | **4/12** ($0.772 · 307.2s api · 158.2s ode) |
| Crucible 18 (c286) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.039 · 235.8s api · 5.2s ode) | 🟩🟩🟩🟩 ($1.200 · 217.1s api · 49.1s ode) | 🟥🟥🟥🟥 ($0.412 · 239.9s api · 33.9s ode) | — | **4/12** ($0.550 · 230.9s api · 29.4s ode) |
| Crucible 18 (c286) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.041 · 246.9s api · 18.1s ode) | 🟥🟥🟥🟥 ($1.873 · 363.3s api · 55.5s ode) | 🟥🟥🟥🟥 ($0.566 · 462.6s api · 47.4s ode) | — | **0/12** ($0.826 · 357.6s api · 40.3s ode) |
| Crucible 19 (c299) | `x25519` | 🟥🟥🟥🟥 ($0.049 · 300.1s api · 1.9s ode) | 🟥🟥🟥🟥 ($1.577 · 293.6s api · 5.9s ode) | 🟥🟥🟥🟥 ($0.596 · 487.9s api · 10.7s ode) | — | **0/12** ($0.740 · 360.5s api · 6.2s ode) |
| Crucible 19 (c299) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.039 · 223.0s api · 1.8s ode) | 🟥🟥🟥🟥 ($1.233 · 226.8s api · 10.3s ode) | 🟥🟥🟥🟥 ($0.420 · 339.4s api · 3.4s ode) | — | **0/12** ($0.564 · 263.1s api · 5.2s ode) |
| Crucible 19 (c299) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.030 · 182.1s api · 6.9s ode) | 🟥🟥🟥🟥 ($1.776 · 345.7s api · 4.8s ode) | 🟥🟥🟥🟥 ($0.601 · 493.3s api · 4.1s ode) | — | **0/12** ($0.802 · 340.4s api · 5.3s ode) |
| Crucible 20 (c302) | `x25519` | 🟥🟥🟥🟥 ($0.018 · 68.3s api · 103.1s ode) | 🟥🟥🟥🟥 ($1.666 · 315.8s api · 85.3s ode) | 🟥🟥🟥🟥 ($0.663 · 549.7s api · 224.2s ode) | — | **0/12** ($0.782 · 311.3s api · 137.5s ode) |
| Crucible 20 (c302) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.029 · 146.4s api · 3.8s ode) | 🟥🟥🟥🟥 ($1.411 · 318.2s api · 31.6s ode) | 🟥🟥🟥🟥 ($0.445 · 364.8s api · 19.3s ode) | — | **0/12** ($0.628 · 276.5s api · 18.2s ode) |
| Crucible 20 (c302) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.018 · 73.2s api · 11.5s ode) | 🟥🟥🟥🟥 ($1.578 · 337.6s api · 30.5s ode) | 🟥🟥🟥🟥 ($0.568 · 465.9s api · 20.4s ode) | — | **0/12** ($0.722 · 292.2s api · 20.8s ode) |
| Crucible 21 (c304) | `x25519` | 🟥🟥🟥🟥 ($0.019 · 69.6s api · 76.8s ode) | 🟥🟥🟥🟥 ($1.907 · 302.5s api · 78.9s ode) | 🟥🟥🟥🟥 ($0.678 · 491.2s api · 337.2s ode) | — | **0/12** ($0.868 · 287.8s api · 164.3s ode) |
| Crucible 21 (c304) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.027 · 126.5s api · 7.3s ode) | 🟥🟥🟥🟥 ($1.325 · 276.8s api · 93.1s ode) | 🟥🟥🟥🟥 ($0.444 · 366.8s api · 43.4s ode) | — | **0/12** ($0.599 · 256.7s api · 47.9s ode) |
| Crucible 21 (c304) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.022 · 92.5s api · 11.1s ode) | 🟥🟥🟥🟥 ($2.080 · 330.6s api · 63.2s ode) | 🟥🟥🟥🟥 ($0.526 · 285.2s api · 18.7s ode) | — | **0/12** ($0.876 · 236.1s api · 31.0s ode) |
| Crucible 22 (c306) | `x25519` | 🟥🟥🟥🟥 ($0.022 · 79.3s api · 169.5s ode) | 🟥🟥🟥🟥 ($1.737 · 323.5s api · 148.0s ode) | 🟥🟥🟥🟥 ($0.694 · 465.6s api · 182.7s ode) | — | **0/12** ($0.818 · 289.5s api · 166.8s ode) |
| Crucible 22 (c306) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.023 · 96.2s api · 4.1s ode) | 🟥🟩🟥🟥 ($1.481 · 269.2s api · 32.1s ode) | 🟥🟥🟥🟥 ($0.457 · 375.9s api · 21.4s ode) | — | **1/12** ($0.654 · 247.1s api · 19.2s ode) |
| Crucible 22 (c306) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.021 · 84.8s api · 15.0s ode) | 🟥🟥🟥🟥 ($2.112 · 336.4s api · 32.5s ode) | 🟥🟥🟥🟥 ($0.544 · 312.7s api · 39.0s ode) | — | **0/12** ($0.892 · 244.6s api · 28.8s ode) |
| Crucible 23 (c642) | `x25519` | 🟥🟥🟥🟥 ($0.021 · 62.7s api · 143.1s ode) | 🟩🟥🟥🟥 ($1.826 · 238.2s api · 192.4s ode) | 🟥🟥🟥🟥 ($0.819 · 454.1s api · 111.5s ode) | — | **1/12** ($0.889 · 251.7s api · 149.0s ode) |
| Crucible 23 (c642) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.029 · 131.2s api · 4.9s ode) | 🟩🟩🟩🟩 ($1.116 · 152.4s api · 20.9s ode) | 🟥🟥🟥🟥 ($0.396 · 309.4s api · 31.8s ode) | — | **4/12** ($0.514 · 197.6s api · 19.2s ode) |
| Crucible 23 (c642) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.021 · 91.9s api · 9.3s ode) | 🟥🟥🟥🟥 ($1.695 · 243.5s api · 30.7s ode) | 🟥🟥🟥🟥 ($0.563 · 454.5s api · 11.6s ode) | — | **0/12** ($0.760 · 263.3s api · 17.2s ode) |
| Crucible 24 (c645) | `x25519` | 🟥🟥🟥🟥 ($0.025 · 106.5s api · 116.3s ode) | 🟥🟥🟥🟥 ($1.905 · 199.1s api · 119.0s ode) | 🟥🟥🟥🟥 ($0.717 · 591.9s api · 196.0s ode) | — | **0/12** ($0.882 · 299.2s api · 143.7s ode) |
| Crucible 24 (c645) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.025 · 113.5s api · 3.9s ode) | 🟩🟩🟩🟩 ($0.937 · 94.8s api · 32.3s ode) | 🟩🟥🟥🟥 ($0.429 · 338.9s api · 53.2s ode) | — | **5/12** ($0.464 · 182.4s api · 29.8s ode) |
| Crucible 24 (c645) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.027 · 129.8s api · 17.6s ode) | 🟥🟥🟥🟥 ($1.781 · 211.3s api · 33.3s ode) | 🟥🟥🟥🟥 ($0.593 · 482.4s api · 19.8s ode) | — | **0/12** ($0.801 · 274.5s api · 23.6s ode) |
| Crucible 25 (c646) | `x25519` | 🟥🟥🟥🟥 ($0.020 · 81.2s api · 81.6s ode) | 🟩🟥🟩🟥 ($2.072 · 213.2s api · 325.0s ode) | 🟥🟥🟥🟥 ($0.736 · 612.2s api · 218.3s ode) | — | **2/12** ($0.943 · 302.2s api · 208.3s ode) |
| Crucible 25 (c646) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.029 · 139.4s api · 4.4s ode) | 🟥🟩🟩🟩 ($1.205 · 135.4s api · 25.0s ode) | 🟩🟩🟥🟩 ($0.344 · 260.5s api · 35.0s ode) | — | **6/12** ($0.526 · 178.4s api · 21.5s ode) |
| Crucible 25 (c646) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.026 · 117.1s api · 8.9s ode) | 🟥🟥🟥🟥 ($1.746 · 198.9s api · 35.3s ode) | 🟥🟥🟥🟥 ($0.575 · 464.6s api · 36.2s ode) | — | **0/12** ($0.782 · 260.2s api · 26.8s ode) |
| Crucible 26 (c647) | `x25519` | 🟥🟥🟥🟥 ($0.029 · 132.6s api · 74.5s ode) | 🟥🟥🟥🟩 ($1.962 · 222.0s api · 262.5s ode) | 🟥🟥🟥🟥 ($0.699 · 582.6s api · 359.7s ode) | — | **1/12** ($0.897 · 312.4s api · 232.2s ode) |
| Crucible 26 (c647) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.032 · 161.1s api · 7.2s ode) | 🟩🟥🟩🟩 ($1.073 · 128.8s api · 43.8s ode) | 🟩🟥🟩🟩 ($0.360 · 278.0s api · 25.9s ode) | — | **6/12** ($0.488 · 189.3s api · 25.6s ode) |
| Crucible 26 (c647) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.018 · 70.0s api · 12.5s ode) | 🟥🟥🟥🟥 ($1.715 · 207.8s api · 36.5s ode) | 🟥🟥🟥🟥 ($0.596 · 484.3s api · 12.8s ode) | — | **0/12** ($0.776 · 254.0s api · 20.6s ode) |
| Crucible 27 (c648) | `x25519` | 🟥🟥🟥🟥 ($0.020 · 87.7s api · 43.1s ode) | 🟩🟩🟥🟥 ($1.765 · 329.9s api · 207.3s ode) | 🟥🟥🟥🟥 ($0.700 · 577.4s api · 241.9s ode) | — | **2/12** ($0.828 · 331.6s api · 164.1s ode) |
| Crucible 27 (c648) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.027 · 121.8s api · 8.5s ode) | 🟩🟩🟩🟩 ($1.028 · 132.9s api · 31.6s ode) | 🟥🟩🟥🟥 ($0.385 · 299.9s api · 54.5s ode) | — | **5/12** ($0.480 · 184.8s api · 31.5s ode) |
| Crucible 27 (c648) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.023 · 98.2s api · 15.3s ode) | 🟥🟥🟥🟥 ($1.609 · 298.0s api · 29.6s ode) | 🟥🟥🟥🟥 ($0.565 · 456.3s api · 27.7s ode) | — | **0/12** ($0.732 · 284.2s api · 24.2s ode) |
| Crucible 28 (c649) | `copy` | 🟥🟥 ($0.009 · 21.0s api · 10.6s ode) | 🟥🟥 ($0.487 · 44.3s api · 11.3s ode) | 🟥🟥 ($0.113 · 47.2s api · 10.2s ode) | — | **0/6** ($0.203 · 37.5s api · 10.7s ode) |
| Crucible 28 (c649) | `decode` | 🟥🟥 ($0.010 · 29.5s api · 37.7s ode) | 🟥🟥 ($0.554 · 65.7s api · 37.3s ode) | 🟥🟥 ($0.151 · 74.9s api · 23.3s ode) | — | **0/6** ($0.238 · 56.7s api · 32.8s ode) |
| Crucible 28 (c649) | `payload` | 🟥🟥 ($0.008 · 23.8s api · 6.8s ode) | 🟩🟥 ($0.543 · 74.7s api · 5.8s ode) | 🟩🟩 ($0.119 · 57.9s api · 10.5s ode) | — | **3/6** ($0.223 · 52.1s api · 7.7s ode) |
| Crucible 28 (c649) | `plus` | 🟩🟩 ($0.013 · 33.9s api · 252.9s ode) | 🟩🟩 ($0.726 · 83.5s api · 253.7s ode) | 🟩🟩 ($0.172 · 87.5s api · 253.1s ode) | — | **6/6** ($0.304 · 68.3s api · 253.2s ode) |
| Crucible 28 (c649) | `scan` | 🟥🟥 ($0.011 · 33.1s api · 16.8s ode) | 🟥🟥 ($0.584 · 72.2s api · 32.4s ode) | 🟥🟥 ($0.147 · 77.4s api · 35.0s ode) | — | **0/6** ($0.247 · 60.9s api · 28.1s ode) |
| Crucible 28 (c649) | `table` | 🟥🟥 ($0.010 · 31.2s api · 30.0s ode) | 🟥🟥 ($0.514 · 60.5s api · 25.3s ode) | 🟥🟥 ($0.143 · 69.5s api · 24.7s ode) | — | **0/6** ($0.222 · 53.7s api · 26.7s ode) |
| Crucible 28 (c649) | `weights` | 🟥🟥 ($0.012 · 40.2s api · 21.6s ode) | 🟥🟥 ($0.591 · 68.1s api · 23.6s ode) | 🟥🟥 ($0.166 · 74.6s api · 27.8s ode) | — | **0/6** ($0.256 · 61.0s api · 24.3s ode) |
| Crucible 28 (c649) | `words` | 🟥🟥 ($0.015 · 50.4s api · 163.0s ode) | 🟥🟥 ($0.757 · 104.7s api · 275.3s ode) | 🟥🟥 ($0.198 · 116.1s api · 274.6s ode) | — | **0/6** ($0.323 · 90.4s api · 237.6s ode) |
| Crucible 29 (c650) | `copy` | 🟥🟥 ($0.009 · 25.0s api · 4.6s ode) | 🟥🟥 ($0.486 · 43.7s api · 8.7s ode) | 🟥🟥 ($0.114 · 47.8s api · 8.6s ode) | — | **0/6** ($0.203 · 38.8s api · 7.3s ode) |
| Crucible 29 (c650) | `decode` | 🟥🟥 ($0.010 · 30.9s api · 40.7s ode) | 🟥🟥 ($0.693 · 94.9s api · 20.8s ode) | 🟥🟥 ($0.152 · 77.6s api · 40.0s ode) | — | **0/6** ($0.285 · 67.8s api · 33.8s ode) |
| Crucible 29 (c650) | `mul` | 🟥🟥 ($0.017 · 49.6s api · 19.3s ode) | 🟥🟥 ($0.907 · 123.6s api · 19.2s ode) | 🟥🟥 ($0.217 · 130.9s api · 19.8s ode) | — | **0/6** ($0.380 · 101.4s api · 19.4s ode) |
| Crucible 29 (c650) | `packed` | 🟥🟥 ($0.014 · 49.6s api · 19.3s ode) | 🟥🟥 ($0.639 · 68.4s api · 19.3s ode) | 🟥🟥 ($0.162 · 82.4s api · 24.9s ode) | — | **0/6** ($0.272 · 66.8s api · 21.2s ode) |
| Crucible 29 (c650) | `payload` | 🟥🟥 ($0.008 · 26.0s api · 5.6s ode) | 🟥🟩 ($0.423 · 49.2s api · 4.9s ode) | 🟥🟩 ($0.117 · 55.0s api · 9.2s ode) | — | **2/6** ($0.183 · 43.4s api · 6.5s ode) |
| Crucible 29 (c650) | `plus` | 🟩🟩 ($0.013 · 32.9s api · 243.3s ode) | 🟩🟩 ($0.729 · 82.7s api · 242.3s ode) | 🟥🟩 ($0.172 · 85.8s api · 120.3s ode) | — | **5/6** ($0.305 · 67.1s api · 202.0s ode) |
| Crucible 29 (c650) | `rank` | 🟥🟥 ($0.010 · 28.7s api · 10.7s ode) | 🟥🟥 ($0.495 · 55.6s api · 22.3s ode) | 🟥🟥 ($0.132 · 60.0s api · 20.9s ode) | — | **0/6** ($0.212 · 48.1s api · 18.0s ode) |
| Crucible 29 (c650) | `raw` | 🟥🟥 ($0.009 · 23.1s api · 4.1s ode) | 🟥🟥 ($0.478 · 51.5s api · 7.6s ode) | 🟥🟥 ($0.135 · 57.0s api · 6.8s ode) | — | **0/6** ($0.207 · 43.9s api · 6.2s ode) |
| Crucible 29 (c650) | `scan` | 🟥🟥 ($0.011 · 31.4s api · 29.0s ode) | 🟥🟥 ($0.569 · 67.5s api · 26.9s ode) | 🟥🟥 ($0.151 · 81.2s api · 26.6s ode) | — | **0/6** ($0.244 · 60.1s api · 27.5s ode) |
| Crucible 29 (c650) | `table` | 🟥🟥 ($0.010 · 32.3s api · 1.2s ode) | 🟥🟥 ($0.514 · 60.2s api · 22.3s ode) | 🟥🟥 ($0.138 · 64.8s api · 21.4s ode) | — | **0/6** ($0.221 · 52.4s api · 15.0s ode) |
| Crucible 29 (c650) | `weights` | 🟥🟥 ($0.013 · 42.6s api · 24.0s ode) | 🟥🟥 ($0.590 · 67.3s api · 22.5s ode) | 🟥🟥 ($0.165 · 74.1s api · 23.2s ode) | — | **0/6** ($0.256 · 61.3s api · 23.2s ode) |
| Crucible 29 (c650) | `words` | 🟥🟥 ($0.015 · 53.3s api · 149.7s ode) | 🟥🟥 ($0.763 · 105.9s api · 287.6s ode) | 🟥🟥 ($0.192 · 114.3s api · 344.7s ode) | — | **0/6** ($0.323 · 91.2s api · 260.7s ode) |
| Crucible 30 (c651) | `x25519` | 🟥🟥🟥🟥🟥🟥🟥🟥 ($0.095 · 362.8s api · 360.8s ode) | 🟥🟥🟩🟩🟩🟩🟩🟩 ($1.743 · 254.7s api · 210.6s ode) | 🟥🟥🟥🟥🟥🟥🟥🟥 ($1.171 · 445.9s api · 303.5s ode) | — | **6/24** ($1.003 · 354.5s api · 291.6s ode) |
| Crucible 30 (c651) | `zstd_frame_decode` | 🟥🟥🟥🟥🟥🟥🟥🟥 ($0.141 · 578.8s api · 148.8s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩 ($1.086 · 158.6s api · 39.1s ode) | 🟩🟩🟩🟥🟩🟩🟩🟩 ($0.781 · 257.8s api · 65.0s ode) | — | **15/24** ($0.670 · 331.7s api · 84.3s ode) |
| Crucible 30 (c651) | `zstd_huffman_literals` | 🟥🟥🟥🟥🟥🟥🟥🟥 ($0.152 · 584.5s api · 136.8s ode) | 🟥🟥🟥🟥🟥🟥🟥🟩 ($5.437 · 480.5s api · 264.6s ode) | 🟥🟥🟥🟥🟥🟥🟥🟥 ($1.323 · 496.8s api · 157.0s ode) | — | **1/24** ($2.304 · 520.6s api · 186.1s ode) |
| Crucible 31 (c652) | `base64_decode` | — | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.185 · 11.8s api · 2.5s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.078 · 28.6s api · 2.6s ode) | — | **24/24** ($0.131 · 20.2s api · 2.6s ode) |
| Crucible 31 (c652) | `png_chunk` | — | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.185 · 14.7s api · 2.1s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.051 · 19.0s api · 2.4s ode) | — | **24/24** ($0.118 · 16.8s api · 2.2s ode) |
| Crucible 31 (c652) | `utf8_to_utf16` | — | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.220 · 18.8s api · 5.8s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.095 · 38.7s api · 5.6s ode) | — | **24/24** ($0.157 · 28.7s api · 5.7s ode) |
| Crucible 31 (c652) | `x25519` | — | 🟩🟩🟥🟩🟩🟥🟩🟩🟩🟥🟩🟩 ($2.133 · 120.2s api · 292.0s ode) | 🟥🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 ($0.937 · 234.6s api · 561.1s ode) | — | **10/24** ($1.535 · 177.4s api · 426.6s ode) |
| Crucible 31 (c652) | `zstd_frame_decode` | — | 🟩🟩🟩🟥🟩🟩🟩🟥🟩🟩🟩🟩 ($2.375 · 120.8s api · 134.6s ode) | 🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩 ($0.433 · 136.2s api · 56.6s ode) | — | **21/24** ($1.404 · 128.5s api · 95.6s ode) |
| Crucible 31 (c652) | `zstd_huffman_literals` | — | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 ($4.366 · 275.7s api · 455.9s ode) | 🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 ($1.285 · 340.8s api · 310.3s ode) | — | **1/24** ($2.826 · 308.3s api · 383.1s ode) |
| Crucible 32 (c653) | `radix64_crc` | — | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.227 · 22.8s api · 3.9s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.187 · 46.1s api · 16.7s ode) | — | **16/16** ($0.207 · 34.5s api · 10.3s ode) |
| Crucible 32 (c653) | `ustar_file` | — | 🟩🟩🟩🟩🟥🟩🟩🟩 ($4.901 · 340.0s api · 158.4s ode) | 🟥🟩🟩🟩🟩🟩🟩🟥 ($1.100 · 302.9s api · 92.1s ode) | — | **13/16** ($3.001 · 321.5s api · 125.3s ode) |
| Crucible 32 (c653) | `x25519` | — | 🟩🟩🟩🟩🟩🟥🟩🟥 ($3.288 · 180.1s api · 257.4s ode) | 🟥🟥🟥🟥🟥🟥🟥🟥 ($1.368 · 234.5s api · 517.7s ode) | — | **6/16** ($2.328 · 207.3s api · 387.6s ode) |
| Crucible 32 (c653) | `zlib_stored` | — | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.182 · 17.9s api · 3.4s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.079 · 23.4s api · 7.9s ode) | — | **16/16** ($0.130 · 20.6s api · 5.7s ode) |
| Crucible 32 (c653) | `zstd_frame_decode` | — | 🟩🟩🟩🟥🟩🟩🟩🟩 ($1.794 · 98.9s api · 87.7s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩 ($0.466 · 140.5s api · 69.8s ode) | — | **15/16** ($1.130 · 119.7s api · 78.8s ode) |
| Crucible 32 (c653) | `zstd_huffman_literals` | — | 🟥🟥🟥🟥🟥🟩🟥🟥 ($4.445 · 343.7s api · 366.1s ode) | 🟥🟥🟥🟥🟥🟥🟥🟥 ($2.956 · 341.8s api · 389.7s ode) | — | **1/16** ($3.700 · 342.8s api · 377.9s ode) |
| Crucible 33 | `blake3_block` | — | 🟩🟩🟩🟩🟩🟩🟩🟩 ($4.381 · 261.3s api · 68.7s ode) | 🟥🟩🟩🟩🟥🟩🟩🟩 ($0.597 · 238.9s api · 25.7s ode) | — | **14/16** ($2.489 · 250.1s api · 47.2s ode) |
| Crucible 33 | `cancel_pair` | — | 🟩🟩🟩🟩🟩🟩🟩🟩 ($3.533 · 235.3s api · 81.8s ode) | 🟩🟩🟩🟩🟩🟩🟥🟩 ($0.493 · 239.6s api · 29.5s ode) | — | **15/16** ($2.013 · 237.5s api · 55.6s ode) |
| Crucible 33 | `contract_spelling` | — | 🟩🟩🟩🟩🟩🟩🟩🟩 ($2.618 · 196.6s api · 128.8s ode) | 🟩🟩🟩🟩🟩🟩🟥🟩 ($0.451 · 292.6s api · 59.1s ode) | — | **15/16** ($1.534 · 244.6s api · 93.9s ode) |
| Crucible 33 | `decimal_word` | — | 🟩🟩🟩🟩🟩🟩🟩🟩 ($2.715 · 212.9s api · 109.7s ode) | 🟥🟩🟩🟩🟩🟩🟩🟩 ($0.567 · 265.8s api · 47.3s ode) | — | **15/16** ($1.641 · 239.3s api · 78.5s ode) |
| Crucible 33 | `hex_chunk` | — | 🟩🟥🟩🟩🟩🟩🟩🟩 ($2.015 · 225.7s api · 114.3s ode) | 🟩🟩🟩🟩🟩🟩🟩🟥 ($0.524 · 270.0s api · 64.5s ode) | — | **14/16** ($1.270 · 247.9s api · 89.4s ode) |
| Crucible 33 | `line_end` | — | 🟩🟩🟩🟩🟩🟩🟩🟩 ($3.236 · 228.9s api · 53.4s ode) | 🟩🟥🟥🟩🟩🟩🟩🟩 ($0.664 · 261.1s api · 28.4s ode) | — | **14/16** ($1.950 · 245.0s api · 40.9s ode) |
| **All Crucibles** | **All tasks** | **4/280** ($0.038 · 186.4s api · 50.0s ode; tot $10.64) | **237/488** ($1.784 · 201.2s api · 101.0s ode; tot $870.73) | **150/504** ($0.567 · 288.0s api · 95.8s ode; tot $285.89) | **0/56** ($0.194 · 258.2s api · 14.8s ode; tot $10.84) | **391/1328** ($0.887; tot $1178.09) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Crucible 1 (c166) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.388 | 169.5 s | 26.5 s | **196.0 s** | $1.55 |
| Crucible 1 (c166) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.327 | 625.4 s | 0.0 s | **625.4 s** | $1.31 |
| **Crucible 1 (c166)** | **All models** | — | **0/8 (0.0%)** | **$0.357** | **397.5 s** | **13.2 s** | **410.7 s** | **$2.86** |
| Crucible 2 (c170) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.502 | 229.6 s | 91.5 s | **321.1 s** | $2.01 |
| Crucible 2 (c170) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.383 | 779.4 s | 4.4 s | **783.8 s** | $1.53 |
| **Crucible 2 (c170)** | **All models** | — | **0/8 (0.0%)** | **$0.442** | **504.5 s** | **48.0 s** | **552.5 s** | **$3.54** |
| Crucible 3 (c175) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.566 | 260.9 s | 119.2 s | **380.1 s** | $2.26 |
| Crucible 3 (c175) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.302 | 654.7 s | 0.0 s | **654.7 s** | $1.21 |
| **Crucible 3 (c175)** | **All models** | — | **0/8 (0.0%)** | **$0.434** | **457.8 s** | **59.6 s** | **517.4 s** | **$3.47** |
| Crucible 4 (c178) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.396 | 188.5 s | 41.0 s | **229.5 s** | $1.59 |
| Crucible 4 (c178) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.146 | 125.4 s | 19.7 s | **145.1 s** | $0.59 |
| **Crucible 4 (c178)** | **All models** | — | **0/8 (0.0%)** | **$0.271** | **157.0 s** | **30.3 s** | **187.3 s** | **$2.17** |
| Crucible 5 (c183) | `gpt-6.2-astra` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $1.318 | 204.7 s | 171.4 s | **376.1 s** | $5.27 |
| Crucible 5 (c183) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.468 | 275.6 s | 66.2 s | **341.8 s** | $1.87 |
| Crucible 5 (c183) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.157 | 147.7 s | 43.8 s | **191.6 s** | $0.63 |
| **Crucible 5 (c183)** | **All models** | — | **0/12 (0.0%)** | **$0.647** | **209.3 s** | **93.8 s** | **303.1 s** | **$7.77** |
| Crucible 6 (c196) | `gpt-6.2-astra` | 🟩🟥🟩🟩 | 3/4 (75.0%) | $1.217 | 168.6 s | 105.6 s | **274.2 s** | $4.87 |
| Crucible 6 (c196) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.364 | 185.4 s | 62.1 s | **247.4 s** | $1.46 |
| Crucible 6 (c196) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.135 | 93.2 s | 33.2 s | **126.4 s** | $0.54 |
| **Crucible 6 (c196)** | **All models** | — | **3/12 (25.0%)** | **$0.572** | **149.1 s** | **67.0 s** | **216.0 s** | **$6.87** |
| Crucible 7 (c203) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $1.411 | 160.1 s | 51.7 s | **211.8 s** | $11.29 |
| Crucible 7 (c203) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $0.413 | 214.3 s | 42.2 s | **256.4 s** | $3.30 |
| Crucible 7 (c203) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $0.118 | 98.6 s | 27.3 s | **125.9 s** | $0.94 |
| **Crucible 7 (c203)** | **All models** | — | **0/24 (0.0%)** | **$0.647** | **157.7 s** | **40.4 s** | **198.1 s** | **$15.53** |
| Crucible 8 (c209) | `gpt-6.2-astra` | 🟩🟩🟥🟩🟩🟥🟩🟩🟥🟥🟥🟩 | 7/12 (58.3%) | $1.301 | 228.2 s | 51.3 s | **279.6 s** | $15.61 |
| Crucible 8 (c209) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟩🟩🟥🟩🟥🟥🟥🟥 | 4/12 (33.3%) | $0.498 | 279.4 s | 36.8 s | **316.2 s** | $5.98 |
| Crucible 8 (c209) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.154 | 153.2 s | 10.6 s | **163.8 s** | $1.85 |
| **Crucible 8 (c209)** | **All models** | — | **11/36 (30.6%)** | **$0.651** | **220.3 s** | **32.9 s** | **253.2 s** | **$23.45** |
| Crucible 9 (c214) | `gpt-6.2-astra` | 🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 4/12 (33.3%) | $1.422 | 239.2 s | 42.7 s | **281.9 s** | $17.07 |
| Crucible 9 (c214) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥 | 2/12 (16.7%) | $0.521 | 312.0 s | 52.4 s | **364.4 s** | $6.25 |
| Crucible 9 (c214) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.187 | 177.5 s | 6.5 s | **184.0 s** | $2.24 |
| **Crucible 9 (c214)** | **All models** | — | **6/36 (16.7%)** | **$0.710** | **242.9 s** | **33.9 s** | **276.8 s** | **$25.56** |
| Crucible 10 (c221) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.037 | 218.0 s | 32.3 s | **250.3 s** | $0.45 |
| Crucible 10 (c221) | `gpt-6.2-astra` | 🟩🟥🟥🟩🟥🟥🟩🟩🟥🟥🟥🟥 | 4/12 (33.3%) | $1.699 | 324.4 s | 60.0 s | **384.4 s** | $20.39 |
| Crucible 10 (c221) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥 | 1/12 (8.3%) | $0.531 | 369.9 s | 34.9 s | **404.8 s** | $6.38 |
| **Crucible 10 (c221)** | **All models** | — | **5/36 (13.9%)** | **$0.756** | **304.1 s** | **42.4 s** | **346.5 s** | **$27.21** |
| Crucible 11 (c239) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.041 | 243.1 s | 14.3 s | **257.4 s** | $0.50 |
| Crucible 11 (c239) | `gpt-6.2-astra` | 🟩🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥 | 2/12 (16.7%) | $1.660 | 192.7 s | 83.9 s | **276.5 s** | $19.92 |
| Crucible 11 (c239) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.548 | 402.8 s | 44.1 s | **446.9 s** | $6.58 |
| **Crucible 11 (c239)** | **All models** | — | **2/36 (5.6%)** | **$0.750** | **279.5 s** | **47.4 s** | **326.9 s** | **$27.00** |
| Crucible 12 (c247) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.046 | 289.0 s | 24.1 s | **313.1 s** | $0.56 |
| Crucible 12 (c247) | `gpt-6.2-astra` | 🟥🟥🟥🟩🟥🟥🟥🟩🟥🟩🟥🟥 | 3/12 (25.0%) | $1.691 | 250.7 s | 62.6 s | **313.3 s** | $20.29 |
| Crucible 12 (c247) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥 | 2/12 (16.7%) | $0.507 | 244.5 s | 78.5 s | **323.0 s** | $6.08 |
| **Crucible 12 (c247)** | **All models** | — | **5/36 (13.9%)** | **$0.748** | **261.4 s** | **55.0 s** | **316.5 s** | **$26.93** |
| Crucible 13 (c256) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.042 | 267.8 s | 22.2 s | **290.0 s** | $0.51 |
| Crucible 13 (c256) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥 | 1/12 (8.3%) | $1.681 | 319.9 s | 93.3 s | **413.1 s** | $20.17 |
| Crucible 13 (c256) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.549 | 452.8 s | 56.3 s | **509.1 s** | $6.59 |
| **Crucible 13 (c256)** | **All models** | — | **1/36 (2.8%)** | **$0.758** | **346.8 s** | **57.3 s** | **404.1 s** | **$27.27** |
| Crucible 14 (c264) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.044 | 273.9 s | 34.4 s | **308.3 s** | $0.53 |
| Crucible 14 (c264) | `gpt-6.2-astra` | 🟩🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥 | 2/12 (16.7%) | $1.624 | 306.2 s | 114.0 s | **420.1 s** | $19.48 |
| Crucible 14 (c264) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.492 | 397.4 s | 55.1 s | **452.5 s** | $5.91 |
| **Crucible 14 (c264)** | **All models** | — | **2/36 (5.6%)** | **$0.720** | **325.8 s** | **67.8 s** | **393.7 s** | **$25.92** |
| Crucible 15 (c268) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.040 | 245.5 s | 20.0 s | **265.5 s** | $0.49 |
| Crucible 15 (c268) | `gpt-6.2-astra` | 🟥🟥🟥🟩🟩🟥🟩🟥🟥🟩🟩🟥 | 5/12 (41.7%) | $1.572 | 175.6 s | 91.6 s | **267.2 s** | $18.86 |
| Crucible 15 (c268) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.526 | 427.7 s | 77.6 s | **505.3 s** | $6.31 |
| **Crucible 15 (c268)** | **All models** | — | **5/36 (13.9%)** | **$0.713** | **283.0 s** | **63.1 s** | **346.0 s** | **$25.66** |
| Crucible 16 (c273) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.036 | 199.7 s | 27.3 s | **227.0 s** | $0.43 |
| Crucible 16 (c273) | `gpt-6.2-astra` | 🟩🟥🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥 | 7/12 (58.3%) | $1.410 | 148.5 s | 88.0 s | **236.5 s** | $16.92 |
| Crucible 16 (c273) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.515 | 298.6 s | 73.9 s | **372.5 s** | $6.18 |
| **Crucible 16 (c273)** | **All models** | — | **7/36 (19.4%)** | **$0.654** | **215.6 s** | **63.1 s** | **278.7 s** | **$23.53** |
| Crucible 17 (c278) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.039 | 221.3 s | 30.1 s | **251.4 s** | $0.46 |
| Crucible 17 (c278) | `gpt-6.2-astra` | 🟩🟩🟥🟩🟥🟥🟩🟥🟥🟩🟩🟥 | 6/12 (50.0%) | $1.505 | 296.1 s | 82.3 s | **378.4 s** | $18.06 |
| Crucible 17 (c278) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥 | 1/12 (8.3%) | $0.507 | 391.0 s | 65.9 s | **456.9 s** | $6.08 |
| **Crucible 17 (c278)** | **All models** | — | **7/36 (19.4%)** | **$0.683** | **302.8 s** | **59.4 s** | **362.2 s** | **$24.61** |
| Crucible 18 (c286) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.034 | 195.6 s | 28.2 s | **223.8 s** | $0.41 |
| Crucible 18 (c286) | `gpt-6.2-astra` | 🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥 | 8/12 (66.7%) | $1.566 | 265.5 s | 110.5 s | **376.0 s** | $18.79 |
| Crucible 18 (c286) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.549 | 434.7 s | 89.2 s | **523.8 s** | $6.59 |
| **Crucible 18 (c286)** | **All models** | — | **8/36 (22.2%)** | **$0.716** | **298.6 s** | **76.0 s** | **374.5 s** | **$25.78** |
| Crucible 19 (c299) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.039 | 235.1 s | 3.5 s | **238.6 s** | $0.47 |
| Crucible 19 (c299) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $1.529 | 288.7 s | 7.0 s | **295.7 s** | $18.34 |
| Crucible 19 (c299) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.539 | 440.2 s | 6.1 s | **446.3 s** | $6.47 |
| **Crucible 19 (c299)** | **All models** | — | **0/36 (0.0%)** | **$0.702** | **321.3 s** | **5.5 s** | **326.9 s** | **$25.28** |
| Crucible 20 (c302) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.022 | 96.0 s | 39.5 s | **135.4 s** | $0.26 |
| Crucible 20 (c302) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $1.552 | 323.9 s | 49.1 s | **373.0 s** | $18.62 |
| Crucible 20 (c302) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.559 | 460.2 s | 88.0 s | **548.1 s** | $6.71 |
| **Crucible 20 (c302)** | **All models** | — | **0/36 (0.0%)** | **$0.711** | **293.3 s** | **58.9 s** | **352.2 s** | **$25.59** |
| Crucible 21 (c304) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.023 | 96.2 s | 31.7 s | **127.9 s** | $0.27 |
| Crucible 21 (c304) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $1.770 | 303.3 s | 78.4 s | **381.7 s** | $21.24 |
| Crucible 21 (c304) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.549 | 381.1 s | 133.1 s | **514.2 s** | $6.59 |
| **Crucible 21 (c304)** | **All models** | — | **0/36 (0.0%)** | **$0.781** | **260.2 s** | **81.1 s** | **341.2 s** | **$28.11** |
| Crucible 22 (c306) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.022 | 86.8 s | 62.9 s | **149.7 s** | $0.26 |
| Crucible 22 (c306) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥 | 1/12 (8.3%) | $1.777 | 309.7 s | 70.9 s | **380.6 s** | $21.32 |
| Crucible 22 (c306) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.565 | 384.8 s | 81.0 s | **465.8 s** | $6.78 |
| **Crucible 22 (c306)** | **All models** | — | **1/36 (2.8%)** | **$0.788** | **260.4 s** | **71.6 s** | **332.0 s** | **$28.36** |
| Crucible 23 (c642) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.024 | 95.3 s | 52.4 s | **147.7 s** | $0.29 |
| Crucible 23 (c642) | `gpt-6.2-astra` | 🟩🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 5/12 (41.7%) | $1.546 | 211.4 s | 81.3 s | **292.7 s** | $18.55 |
| Crucible 23 (c642) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.593 | 406.0 s | 51.6 s | **457.6 s** | $7.11 |
| **Crucible 23 (c642)** | **All models** | — | **5/36 (13.9%)** | **$0.721** | **237.5 s** | **61.8 s** | **299.3 s** | **$25.95** |
| Crucible 24 (c645) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.026 | 116.6 s | 45.9 s | **162.5 s** | $0.31 |
| Crucible 24 (c645) | `gpt-6.2-astra` | 🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 4/12 (33.3%) | $1.541 | 168.4 s | 61.5 s | **229.9 s** | $18.49 |
| Crucible 24 (c645) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 1/12 (8.3%) | $0.580 | 471.1 s | 89.7 s | **560.7 s** | $6.96 |
| **Crucible 24 (c645)** | **All models** | — | **5/36 (13.9%)** | **$0.716** | **252.0 s** | **65.7 s** | **317.7 s** | **$25.76** |
| Crucible 25 (c646) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.025 | 112.6 s | 31.6 s | **144.2 s** | $0.30 |
| Crucible 25 (c646) | `gpt-6.2-astra` | 🟩🟥🟥🟥🟩🟥🟩🟩🟥🟥🟩🟥 | 5/12 (41.7%) | $1.674 | 182.5 s | 128.4 s | **310.9 s** | $20.09 |
| Crucible 25 (c646) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥 | 3/12 (25.0%) | $0.552 | 445.8 s | 96.5 s | **542.3 s** | $6.62 |
| **Crucible 25 (c646)** | **All models** | — | **8/36 (22.2%)** | **$0.750** | **247.0 s** | **85.5 s** | **332.5 s** | **$27.01** |
| Crucible 26 (c647) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.026 | 121.2 s | 31.4 s | **152.6 s** | $0.31 |
| Crucible 26 (c647) | `gpt-6.2-astra` | 🟥🟩🟥🟥🟥🟥🟥🟩🟥🟩🟩🟥 | 4/12 (33.3%) | $1.583 | 186.2 s | 114.3 s | **300.5 s** | $19.00 |
| Crucible 26 (c647) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟥🟥🟩🟥🟥🟩🟥 | 3/12 (25.0%) | $0.552 | 448.3 s | 132.8 s | **581.1 s** | $6.62 |
| **Crucible 26 (c647)** | **All models** | — | **7/36 (19.4%)** | **$0.720** | **251.9 s** | **92.8 s** | **344.7 s** | **$25.93** |
| Crucible 27 (c648) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.023 | 102.6 s | 22.3 s | **124.9 s** | $0.28 |
| Crucible 27 (c648) | `gpt-6.2-astra` | 🟩🟩🟥🟩🟩🟥🟥🟩🟥🟥🟩🟥 | 6/12 (50.0%) | $1.467 | 253.6 s | 89.5 s | **343.1 s** | $17.61 |
| Crucible 27 (c648) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥 | 1/12 (8.3%) | $0.550 | 444.5 s | 108.0 s | **552.5 s** | $6.60 |
| **Crucible 27 (c648)** | **All models** | — | **7/36 (19.4%)** | **$0.680** | **266.9 s** | **73.3 s** | **340.1 s** | **$24.49** |
| Crucible 28 (c649) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟩🟥 | 2/16 (12.5%) | $0.011 | 32.9 s | 67.4 s | **100.3 s** | $0.18 |
| Crucible 28 (c649) | `gpt-6.2-astra` | 🟥🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟩🟥 | 3/16 (18.8%) | $0.594 | 71.7 s | 83.1 s | **154.8 s** | $9.51 |
| Crucible 28 (c649) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟥🟩🟥🟥🟥🟥🟩🟥🟥🟩🟥 | 4/16 (25.0%) | $0.151 | 75.6 s | 82.4 s | **158.0 s** | $2.42 |
| **Crucible 28 (c649)** | **All models** | — | **9/48 (18.8%)** | **$0.252** | **60.1 s** | **77.6 s** | **137.7 s** | **$12.10** |
| Crucible 29 (c650) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥🟥 | 2/24 (8.3%) | $0.011 | 35.5 s | 46.0 s | **81.4 s** | $0.28 |
| Crucible 29 (c650) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥🟥 | 3/24 (12.5%) | $0.607 | 72.5 s | 58.7 s | **131.2 s** | $14.57 |
| Crucible 29 (c650) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥🟥 | 2/24 (8.3%) | $0.154 | 77.6 s | 55.5 s | **133.1 s** | $3.69 |
| **Crucible 29 (c650)** | **All models** | — | **7/72 (9.7%)** | **$0.257** | **61.9 s** | **53.4 s** | **115.2 s** | **$18.54** |
| Crucible 30 (c651) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/24 (0.0%) | $0.129 | 508.7 s | 215.5 s | **724.2 s** | $3.11 |
| Crucible 30 (c651) | `gpt-6.2-astra` | 🟥🟩🟥🟥🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟩 | 15/24 (62.5%) | $2.756 | 297.9 s | 171.4 s | **469.4 s** | $66.13 |
| Crucible 30 (c651) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟥🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 7/24 (29.2%) | $1.092 | 400.2 s | 175.2 s | **575.3 s** | $26.20 |
| **Crucible 30 (c651)** | **All models** | — | **22/72 (30.6%)** | **$1.326** | **402.3 s** | **187.3 s** | **589.6 s** | **$95.44** |
| Crucible 31 (c652) | `gpt-6.2-astra` | 🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟩🟥🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟥🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥 | 55/72 (76.4%) | $1.577 | 93.7 s | 148.8 s | **242.5 s** | $113.57 |
| Crucible 31 (c652) | `gpt-6.2-sol` | 🟩🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟥🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥 | 49/72 (68.1%) | $0.480 | 133.0 s | 156.4 s | **289.4 s** | $34.55 |
| **Crucible 31 (c652)** | **All models** | — | **104/144 (72.2%)** | **$1.029** | **113.3 s** | **152.6 s** | **265.9 s** | **$148.12** |
| Crucible 32 (c653) | `gpt-6.2-astra` | 🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟥🟥🟩🟥🟩🟩🟩🟥🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩🟩🟥🟩🟩🟥🟩🟩🟥 | 37/48 (77.1%) | $2.473 | 167.2 s | 146.2 s | **313.4 s** | $118.70 |
| Crucible 32 (c653) | `gpt-6.2-sol` | 🟩🟥🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥🟩🟥🟥🟩🟩🟥 | 30/48 (62.5%) | $1.026 | 181.5 s | 182.3 s | **363.9 s** | $49.24 |
| **Crucible 32 (c653)** | **All models** | — | **67/96 (69.8%)** | **$1.749** | **174.4 s** | **164.2 s** | **338.6 s** | **$167.94** |
| Crucible 33 | `gpt-6.2-astra` | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 47/48 (97.9%) | $3.083 | 226.8 s | 92.8 s | **319.6 s** | $147.98 |
| Crucible 33 | `gpt-6.2-sol` | 🟥🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟥🟥🟩🟩🟩🟩🟩🟩🟩🟥🟩 | 40/48 (83.3%) | $0.549 | 261.3 s | 42.4 s | **303.8 s** | $26.37 |
| **Crucible 33** | **All models** | — | **87/96 (90.6%)** | **$1.816** | **244.1 s** | **67.6 s** | **311.7 s** | **$174.35** |

### Crucible 33 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `blake3_block` | `gpt-6.2-astra` | `arm64` | `forecast_w1` | 🟩 PASS | $5.712 | 227.2 s | 110.5 s | **337.8 s** |
| `blake3_block` | `gpt-6.2-astra` | `arm64` | `forecast_w2` | 🟩 PASS | $5.897 | 236.0 s | 107.5 s | **343.4 s** |
| `blake3_block` | `gpt-6.2-astra` | `arm64` | `listing_w1` | 🟩 PASS | $2.097 | 273.4 s | 23.3 s | **296.7 s** |
| `blake3_block` | `gpt-6.2-astra` | `arm64` | `listing_w2` | 🟩 PASS | $1.887 | 263.8 s | 22.5 s | **286.3 s** |
| `blake3_block` | `gpt-6.2-astra` | `x86_64` | `forecast_w1` | 🟩 PASS | $5.127 | 269.0 s | 82.8 s | **351.8 s** |
| `blake3_block` | `gpt-6.2-astra` | `x86_64` | `forecast_w2` | 🟩 PASS | $5.034 | 259.0 s | 88.4 s | **347.3 s** |
| `blake3_block` | `gpt-6.2-astra` | `x86_64` | `listing_w1` | 🟩 PASS | $4.999 | 281.4 s | 60.3 s | **341.7 s** |
| `blake3_block` | `gpt-6.2-astra` | `x86_64` | `listing_w2` | 🟩 PASS | $4.292 | 280.4 s | 54.3 s | **334.7 s** |
| `blake3_block` | `gpt-6.2-sol` | `arm64` | `forecast_w1` | 🟥 FAIL | $0.072 | 24.8 s | 2.1 s | **26.9 s** |
| `blake3_block` | `gpt-6.2-sol` | `arm64` | `forecast_w2` | 🟩 PASS | $0.566 | 296.0 s | 20.0 s | **316.0 s** |
| `blake3_block` | `gpt-6.2-sol` | `arm64` | `listing_w1` | 🟩 PASS | $0.432 | 217.9 s | 15.2 s | **233.0 s** |
| `blake3_block` | `gpt-6.2-sol` | `arm64` | `listing_w2` | 🟩 PASS | $0.389 | 298.3 s | 11.2 s | **309.6 s** |
| `blake3_block` | `gpt-6.2-sol` | `x86_64` | `forecast_w1` | 🟥 FAIL | $0.951 | 228.4 s | 42.8 s | **271.2 s** |
| `blake3_block` | `gpt-6.2-sol` | `x86_64` | `forecast_w2` | 🟩 PASS | $0.717 | 281.5 s | 40.5 s | **321.9 s** |
| `blake3_block` | `gpt-6.2-sol` | `x86_64` | `listing_w1` | 🟩 PASS | $0.942 | 272.7 s | 44.7 s | **317.4 s** |
| `blake3_block` | `gpt-6.2-sol` | `x86_64` | `listing_w2` | 🟩 PASS | $0.708 | 291.9 s | 29.4 s | **321.2 s** |
| `cancel_pair` | `gpt-6.2-astra` | `arm64` | `forecast_w1` | 🟩 PASS | $3.353 | 218.0 s | 112.7 s | **330.6 s** |
| `cancel_pair` | `gpt-6.2-astra` | `arm64` | `forecast_w2` | 🟩 PASS | $3.504 | 247.5 s | 94.3 s | **341.7 s** |
| `cancel_pair` | `gpt-6.2-astra` | `arm64` | `listing_w1` | 🟩 PASS | $3.360 | 244.8 s | 65.0 s | **309.9 s** |
| `cancel_pair` | `gpt-6.2-astra` | `arm64` | `listing_w2` | 🟩 PASS | $3.552 | 243.5 s | 61.7 s | **305.2 s** |
| `cancel_pair` | `gpt-6.2-astra` | `x86_64` | `forecast_w1` | 🟩 PASS | $3.839 | 219.0 s | 100.5 s | **319.5 s** |
| `cancel_pair` | `gpt-6.2-astra` | `x86_64` | `forecast_w2` | 🟩 PASS | $3.781 | 246.7 s | 72.3 s | **318.9 s** |
| `cancel_pair` | `gpt-6.2-astra` | `x86_64` | `listing_w1` | 🟩 PASS | $3.687 | 238.5 s | 67.1 s | **305.6 s** |
| `cancel_pair` | `gpt-6.2-astra` | `x86_64` | `listing_w2` | 🟩 PASS | $3.185 | 224.8 s | 80.6 s | **305.4 s** |
| `cancel_pair` | `gpt-6.2-sol` | `arm64` | `forecast_w1` | 🟩 PASS | $0.511 | 255.5 s | 37.3 s | **292.8 s** |
| `cancel_pair` | `gpt-6.2-sol` | `arm64` | `forecast_w2` | 🟩 PASS | $0.534 | 291.1 s | 24.4 s | **315.5 s** |
| `cancel_pair` | `gpt-6.2-sol` | `arm64` | `listing_w1` | 🟩 PASS | $0.540 | 268.7 s | 40.0 s | **308.7 s** |
| `cancel_pair` | `gpt-6.2-sol` | `arm64` | `listing_w2` | 🟩 PASS | $0.429 | 276.5 s | 34.1 s | **310.6 s** |
| `cancel_pair` | `gpt-6.2-sol` | `x86_64` | `forecast_w1` | 🟩 PASS | $0.595 | 263.1 s | 40.5 s | **303.6 s** |
| `cancel_pair` | `gpt-6.2-sol` | `x86_64` | `forecast_w2` | 🟩 PASS | $0.461 | 253.7 s | 29.0 s | **282.7 s** |
| `cancel_pair` | `gpt-6.2-sol` | `x86_64` | `listing_w1` | 🟥 FAIL | $0.133 | 37.2 s | 3.8 s | **41.0 s** |
| `cancel_pair` | `gpt-6.2-sol` | `x86_64` | `listing_w2` | 🟩 PASS | $0.738 | 271.0 s | 27.2 s | **298.2 s** |
| `contract_spelling` | `gpt-6.2-astra` | `arm64` | `forecast_w1` | 🟩 PASS | $2.110 | 179.3 s | 160.8 s | **340.1 s** |
| `contract_spelling` | `gpt-6.2-astra` | `arm64` | `forecast_w2` | 🟩 PASS | $2.010 | 187.5 s | 141.6 s | **329.1 s** |
| `contract_spelling` | `gpt-6.2-astra` | `arm64` | `listing_w1` | 🟩 PASS | $2.900 | 179.3 s | 146.9 s | **326.2 s** |
| `contract_spelling` | `gpt-6.2-astra` | `arm64` | `listing_w2` | 🟩 PASS | $2.167 | 180.3 s | 142.3 s | **322.6 s** |
| `contract_spelling` | `gpt-6.2-astra` | `x86_64` | `forecast_w1` | 🟩 PASS | $6.766 | 183.9 s | 143.7 s | **327.6 s** |
| `contract_spelling` | `gpt-6.2-astra` | `x86_64` | `forecast_w2` | 🟩 PASS | $1.476 | 218.7 s | 115.1 s | **333.8 s** |
| `contract_spelling` | `gpt-6.2-astra` | `x86_64` | `listing_w1` | 🟩 PASS | $1.767 | 220.5 s | 99.7 s | **320.1 s** |
| `contract_spelling` | `gpt-6.2-astra` | `x86_64` | `listing_w2` | 🟩 PASS | $1.744 | 223.4 s | 80.6 s | **304.0 s** |
| `contract_spelling` | `gpt-6.2-sol` | `arm64` | `forecast_w1` | 🟩 PASS | $0.411 | 239.5 s | 81.7 s | **321.2 s** |
| `contract_spelling` | `gpt-6.2-sol` | `arm64` | `forecast_w2` | 🟩 PASS | $0.305 | 238.9 s | 73.6 s | **312.5 s** |
| `contract_spelling` | `gpt-6.2-sol` | `arm64` | `listing_w1` | 🟩 PASS | $0.565 | 249.3 s | 44.3 s | **293.6 s** |
| `contract_spelling` | `gpt-6.2-sol` | `arm64` | `listing_w2` | 🟩 PASS | $0.423 | 232.3 s | 77.6 s | **309.9 s** |
| `contract_spelling` | `gpt-6.2-sol` | `x86_64` | `forecast_w1` | 🟩 PASS | $0.341 | 184.2 s | 86.1 s | **270.3 s** |
| `contract_spelling` | `gpt-6.2-sol` | `x86_64` | `forecast_w2` | 🟩 PASS | $0.311 | 238.4 s | 71.8 s | **310.1 s** |
| `contract_spelling` | `gpt-6.2-sol` | `x86_64` | `listing_w1` | 🟥 FAIL | $0.834 | 646.1 s | 31.9 s | **678.1 s** |
| `contract_spelling` | `gpt-6.2-sol` | `x86_64` | `listing_w2` | 🟩 PASS | $0.422 | 311.9 s | 5.5 s | **317.4 s** |
| `decimal_word` | `gpt-6.2-astra` | `arm64` | `forecast_w1` | 🟩 PASS | $2.647 | 188.2 s | 129.2 s | **317.4 s** |
| `decimal_word` | `gpt-6.2-astra` | `arm64` | `forecast_w2` | 🟩 PASS | $2.402 | 244.1 s | 90.6 s | **334.8 s** |
| `decimal_word` | `gpt-6.2-astra` | `arm64` | `listing_w1` | 🟩 PASS | $2.463 | 224.9 s | 97.4 s | **322.3 s** |
| `decimal_word` | `gpt-6.2-astra` | `arm64` | `listing_w2` | 🟩 PASS | $2.255 | 196.8 s | 104.4 s | **301.2 s** |
| `decimal_word` | `gpt-6.2-astra` | `x86_64` | `forecast_w1` | 🟩 PASS | $2.887 | 210.5 s | 128.0 s | **338.5 s** |
| `decimal_word` | `gpt-6.2-astra` | `x86_64` | `forecast_w2` | 🟩 PASS | $2.711 | 223.1 s | 126.8 s | **349.9 s** |
| `decimal_word` | `gpt-6.2-astra` | `x86_64` | `listing_w1` | 🟩 PASS | $3.303 | 194.3 s | 116.8 s | **311.1 s** |
| `decimal_word` | `gpt-6.2-astra` | `x86_64` | `listing_w2` | 🟩 PASS | $3.054 | 221.5 s | 84.4 s | **305.9 s** |
| `decimal_word` | `gpt-6.2-sol` | `arm64` | `forecast_w1` | 🟥 FAIL | $0.220 | 378.4 s | 1.3 s | **379.8 s** |
| `decimal_word` | `gpt-6.2-sol` | `arm64` | `forecast_w2` | 🟩 PASS | $0.720 | 228.0 s | 83.2 s | **311.2 s** |
| `decimal_word` | `gpt-6.2-sol` | `arm64` | `listing_w1` | 🟩 PASS | $0.714 | 235.1 s | 65.3 s | **300.4 s** |
| `decimal_word` | `gpt-6.2-sol` | `arm64` | `listing_w2` | 🟩 PASS | $0.886 | 231.8 s | 56.3 s | **288.2 s** |
| `decimal_word` | `gpt-6.2-sol` | `x86_64` | `forecast_w1` | 🟩 PASS | $0.609 | 257.0 s | 55.5 s | **312.4 s** |
| `decimal_word` | `gpt-6.2-sol` | `x86_64` | `forecast_w2` | 🟩 PASS | $0.353 | 286.0 s | 37.7 s | **323.7 s** |
| `decimal_word` | `gpt-6.2-sol` | `x86_64` | `listing_w1` | 🟩 PASS | $0.584 | 232.8 s | 46.1 s | **278.9 s** |
| `decimal_word` | `gpt-6.2-sol` | `x86_64` | `listing_w2` | 🟩 PASS | $0.446 | 276.9 s | 32.7 s | **309.6 s** |
| `hex_chunk` | `gpt-6.2-astra` | `arm64` | `forecast_w1` | 🟩 PASS | $2.582 | 196.9 s | 160.3 s | **357.1 s** |
| `hex_chunk` | `gpt-6.2-astra` | `arm64` | `forecast_w2` | 🟥 FAIL | $2.072 | 172.9 s | 199.0 s | **371.9 s** |
| `hex_chunk` | `gpt-6.2-astra` | `arm64` | `listing_w1` | 🟩 PASS | $2.370 | 174.9 s | 141.3 s | **316.3 s** |
| `hex_chunk` | `gpt-6.2-astra` | `arm64` | `listing_w2` | 🟩 PASS | $2.146 | 178.4 s | 146.5 s | **324.9 s** |
| `hex_chunk` | `gpt-6.2-astra` | `x86_64` | `forecast_w1` | 🟩 PASS | $1.972 | 259.9 s | 79.9 s | **339.8 s** |
| `hex_chunk` | `gpt-6.2-astra` | `x86_64` | `forecast_w2` | 🟩 PASS | $1.433 | 255.2 s | 89.6 s | **344.8 s** |
| `hex_chunk` | `gpt-6.2-astra` | `x86_64` | `listing_w1` | 🟩 PASS | $1.963 | 278.4 s | 55.1 s | **333.4 s** |
| `hex_chunk` | `gpt-6.2-astra` | `x86_64` | `listing_w2` | 🟩 PASS | $1.583 | 289.3 s | 42.6 s | **331.9 s** |
| `hex_chunk` | `gpt-6.2-sol` | `arm64` | `forecast_w1` | 🟩 PASS | $0.608 | 226.1 s | 99.5 s | **325.6 s** |
| `hex_chunk` | `gpt-6.2-sol` | `arm64` | `forecast_w2` | 🟩 PASS | $0.503 | 260.1 s | 70.6 s | **330.7 s** |
| `hex_chunk` | `gpt-6.2-sol` | `arm64` | `listing_w1` | 🟩 PASS | $0.483 | 238.2 s | 76.3 s | **314.5 s** |
| `hex_chunk` | `gpt-6.2-sol` | `arm64` | `listing_w2` | 🟩 PASS | $0.537 | 238.8 s | 86.6 s | **325.5 s** |
| `hex_chunk` | `gpt-6.2-sol` | `x86_64` | `forecast_w1` | 🟩 PASS | $0.609 | 260.8 s | 65.2 s | **325.9 s** |
| `hex_chunk` | `gpt-6.2-sol` | `x86_64` | `forecast_w2` | 🟩 PASS | $0.421 | 272.6 s | 55.3 s | **327.9 s** |
| `hex_chunk` | `gpt-6.2-sol` | `x86_64` | `listing_w1` | 🟩 PASS | $0.611 | 275.6 s | 51.1 s | **326.7 s** |
| `hex_chunk` | `gpt-6.2-sol` | `x86_64` | `listing_w2` | 🟥 FAIL | $0.421 | 388.2 s | 11.3 s | **399.4 s** |
| `line_end` | `gpt-6.2-astra` | `arm64` | `forecast_w1` | 🟩 PASS | $3.985 | 257.6 s | 82.9 s | **340.5 s** |
| `line_end` | `gpt-6.2-astra` | `arm64` | `forecast_w2` | 🟩 PASS | $4.903 | 247.3 s | 60.5 s | **307.8 s** |
| `line_end` | `gpt-6.2-astra` | `arm64` | `listing_w1` | 🟩 PASS | $3.693 | 244.8 s | 52.7 s | **297.5 s** |
| `line_end` | `gpt-6.2-astra` | `arm64` | `listing_w2` | 🟩 PASS | $3.262 | 235.2 s | 58.9 s | **294.1 s** |
| `line_end` | `gpt-6.2-astra` | `x86_64` | `forecast_w1` | 🟩 PASS | $2.974 | 236.8 s | 53.8 s | **290.5 s** |
| `line_end` | `gpt-6.2-astra` | `x86_64` | `forecast_w2` | 🟩 PASS | $3.097 | 262.3 s | 58.3 s | **320.5 s** |
| `line_end` | `gpt-6.2-astra` | `x86_64` | `listing_w1` | 🟩 PASS | $2.174 | 181.7 s | 28.4 s | **210.1 s** |
| `line_end` | `gpt-6.2-astra` | `x86_64` | `listing_w2` | 🟩 PASS | $1.800 | 165.5 s | 32.0 s | **197.5 s** |
| `line_end` | `gpt-6.2-sol` | `arm64` | `forecast_w1` | 🟩 PASS | $0.792 | 270.6 s | 42.1 s | **312.7 s** |
| `line_end` | `gpt-6.2-sol` | `arm64` | `forecast_w2` | 🟥 FAIL | $0.046 | 17.2 s | 0.7 s | **17.8 s** |
| `line_end` | `gpt-6.2-sol` | `arm64` | `listing_w1` | 🟥 FAIL | $0.891 | 407.0 s | 21.1 s | **428.2 s** |
| `line_end` | `gpt-6.2-sol` | `arm64` | `listing_w2` | 🟩 PASS | $0.707 | 300.3 s | 29.6 s | **329.8 s** |
| `line_end` | `gpt-6.2-sol` | `x86_64` | `forecast_w1` | 🟩 PASS | $0.873 | 267.6 s | 39.2 s | **306.8 s** |
| `line_end` | `gpt-6.2-sol` | `x86_64` | `forecast_w2` | 🟩 PASS | $0.697 | 261.2 s | 34.6 s | **295.8 s** |
| `line_end` | `gpt-6.2-sol` | `x86_64` | `listing_w1` | 🟩 PASS | $0.867 | 287.6 s | 31.2 s | **318.7 s** |
| `line_end` | `gpt-6.2-sol` | `x86_64` | `listing_w2` | 🟩 PASS | $0.441 | 277.7 s | 28.9 s | **306.6 s** |

</details>
