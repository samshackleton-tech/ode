# Crucible 31: What does an early proof buy?

**The editor without a separate helper-proof command delivered 37 of 48 libraries within twelve minutes.** Adding helper proofs with separate caches delivered 34. Letting those proofs carry over to the final build delivered 33. The editor also had the shortest average wait, 251 seconds. This answers the question about the workflows we gave the cOders, not whether to abandon helper proofs.

**The most important result came from replaying the work.** A naming defect often made the producer solve the same problem twice. In the 56 histories that actually used both kinds of proof operation, sharing saved just 683 primary queries with the original code. After we repaired how the producer recognizes the same work, sharing saved **253,961 queries**. It reduced work in every one of those 56 histories. The proof verdicts and delivered bytes stayed the same. No cOder saw the repair during the study.

**A different problem emerged in the finished libraries.** Every attempt at the three new tasks delivered. Yet on 64 ASCII bytes, all 24 UTF-8 converters read 4,224 input bytes, counting repeated reads. On X25519 we saw both a single pass through the main calculation and 32 passes for the same contract. Time to write a library and the work it does for its user deserve separate measurements.

[Registered design](prereg-crucible31-ode2-incremental-c652.md) · [Recorded results](results-crucible31-ode2-incremental-c652.md) · [Session data](results-crucible31-ode2-incremental-c652.json) · [Offline replay data](replay-crucible31-ode2-incremental-c652.json)

## 1. Meta: time, completion and the available tools

Can a programmer discover and fix a mistake in one function before writing the rest of the program? If so, can the tool reuse that work? We let two models, Astra and Sol, act as programmers, or *cOders*. They chose how to divide the problem, when to ask for evidence, and when to submit.

Everyone had a persistent file with line numbers. A cOder could edit, inspect assembly, try examples, read optional notes, submit the library, or stop. Every workflow kept proof work across whole submissions. The difference was access to an earlier check and whether its computational work crossed the boundary to a submission.

- **A · Editor.** Only a whole submission could start proof discovery.
- **B · Separate.** `PROVE name` checked a private helper and its callees with both verifiers. Later helper checks could reuse that work. Whole submissions kept their own, separate cache.
- **C · Shared.** The same commands and instructions as B. The two operations used one cache, in either direction.

Each session started with empty caches. No session could draw on another's proofs. A cache stores producer work, not an audit verdict. A local proof did not establish the caller or earn delivery credit.

### What counted

The three new tasks were strict Base64 decoding, reading a PNG chunk and checking its CRC, and translating UTF-8 into UTF-16LE. The other three were X25519 and two bounded parts of Zstandard decoding: Raw/RLE frames and Huffman literals. Every task supplied a contract chosen independently of the candidate program.

Six tasks, two models, two instruction sets and two fresh attempts (waves) made 48 matched groups of three sessions, 144 sessions in all. Each assignment had the same 720-second window, with no limit on edits or submissions.

A delivery required the requested architecture and C calling convention, the exact contract ID, coverage of all code, the embedded proof accepted by **both** Lean and Rust, and a passing native test on the target hardware. Waiting for seats was outside the session clock. Prompt preparation, model calls, editing, proof discovery, queues after admission, verification and native execution were inside it. We let admitted tools finish. A miss costs 720 seconds, even after an early stop. Otherwise a fast failure could beat a working library.

The top graph shows all deliveries as they arrived. The lower panels compare average wait including misses, with different scales for short and long tasks.

![Cumulative deliveries and mean waits for the six tasks](delivery-crucible31-ode2-incremental-c652.svg)

The counts below are cumulative, out of 48 assignments per workflow. Cost per delivery includes the cost of misses.

| Workflow | Mean wait | 2 min | 5 min | 10 min | 12 min | Late | Total cost | Cost per delivery |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A · Editor | 251.00 s | 26 | 34 | 35 | 37 | 0 | $45.92 | $1.24 |
| B · Separate | 271.63 s | 28 | 32 | 33 | 34 | 0 | $52.82 | $1.55 |
| C · Shared | 278.77 s | 26 | 31 | 33 | 33 | 1 | $49.37 | $1.50 |

At two minutes B led. From five minutes on A led at every registered checkpoint. All three delivered in 30 groups; none delivered in ten. Two groups had only A, three A and B, two A and C, and one B and C. There was no case where B or C alone delivered.

The clock recorded 104 timely deliveries, one late pass, 32 other windows closing, four voluntary stops and three provider refusals. Six model replies arrived late. The entire run took 4,164.27 seconds and recorded $148.1184 in API costs. The aggregate spending guard did not intervene. We did not rerun failures for credit.

### How much evidence is there for the lead?

The primary comparison is C against A. For each row below, subtract the first workflow's wait from the second's. Positive seconds favor the first. A pair of misses is a tie. The other comparisons are exploratory.

| Comparison | Mean saving | Median saving | First earlier | Second earlier | Tie | Two-sided fraction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| C vs A | -27.76 | 0.00 | 16 | 22 | 10 | 0.2984 |
| B vs A | -20.63 | 0.00 | 17 | 21 | 10 | 0.0884 |
| C vs B | -7.13 | 0.00 | 15 | 21 | 12 | 0.8026 |

The 48 rows repeat six tasks, not 48 independent programming problems. The assignment balanced the order of the three workflows. For the primary comparison, hold B's place fixed. In each model, target, wave and B position, two tasks have opposite A/C orders. Swap A with C in both of those tasks together, or in neither. Of the 16,777,216 balanced ways to do this, 5,006,278 give an absolute difference at least as large as the observed one under the hypothesis of no effect at any position. That is **29.84%**. This calculation assumes the seeded ordering acts like a random assignment and that one session does not change another's outcome. The sessions share services. The result does not establish that helper checks generally hurt.

Here each cell gives the number of pairs and, in parentheses, the **sum** of seconds saved by the first workflow. A negative sum means the second saved time.

| Comparison | Both | First only | Second only | Neither |
| --- | ---: | ---: | ---: | ---: |
| C vs A | 32 (-168.44 s) | 1 (+625.67 s) | 5 (-1789.93 s) | 10 (0.00 s) |
| B vs A | 33 (-78.53 s) | 1 (+20.25 s) | 4 (-932.04 s) | 10 (0.00 s) |
| C vs B | 31 (+107.28 s) | 2 (+1039.51 s) | 3 (-1489.18 s) | 12 (0.00 s) |

Of the 1,332.70 seconds favoring A over C, only 168.44 came from the 32 pairs where both delivered. Most of the difference came from which sessions completed. Among B and C's 31 common successes C led by 107.28 seconds in total, yet C had fewer deliveries. Selecting only successes would reverse that comparison.

The next table partitions the same groups several ways. Waits and differences are seconds per assignment. The clean comparison omits three complete triplets, not individual misses.

| Group | Triplets | A delivered | B delivered | C delivered | A wait | B wait | C wait | C vs A | B vs A | C vs B |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| All | 48 | 37 | 34 | 33 | 251.00 | 271.63 | 278.77 | -27.76 | -20.63 | -7.13 |
| Clean | 45 | 36 | 34 | 32 | 231.35 | 241.74 | 261.54 | -30.19 | -10.39 | -19.80 |
| Astra | 24 | 19 | 19 | 17 | 216.02 | 236.30 | 266.05 | -50.03 | -20.28 | -29.75 |
| Sol | 24 | 18 | 15 | 16 | 285.99 | 306.97 | 291.49 | -5.50 | -20.98 | +15.48 |
| ARM64 | 24 | 20 | 16 | 16 | 243.68 | 283.36 | 280.35 | -36.67 | -39.69 | +3.02 |
| x86-64 | 24 | 17 | 18 | 17 | 258.33 | 259.91 | 277.19 | -18.86 | -1.58 | -17.28 |
| Wave 1 | 24 | 19 | 17 | 17 | 234.55 | 263.82 | 272.52 | -37.97 | -29.28 | -8.69 |
| Wave 2 | 24 | 18 | 17 | 16 | 267.46 | 279.44 | 285.02 | -17.56 | -11.98 | -5.57 |
| New | 24 | 24 | 24 | 24 | 27.60 | 24.64 | 25.11 | +2.48 | +2.96 | -0.47 |
| Returning | 24 | 13 | 10 | 9 | 474.41 | 518.63 | 532.42 | -58.01 | -44.22 | -13.79 |
| Base64 | 8 | 8 | 8 | 8 | 28.71 | 20.47 | 20.28 | +8.43 | +8.24 | +0.19 |
| Frame | 8 | 7 | 7 | 7 | 223.73 | 279.70 | 242.16 | -18.43 | -55.97 | +37.53 |
| Huffman | 8 | 1 | 0 | 0 | 706.53 | 720.00 | 720.00 | -13.47 | -13.47 | 0.00 |
| PNG | 8 | 8 | 8 | 8 | 23.83 | 14.52 | 19.84 | +3.99 | +9.30 | -5.31 |
| UTF | 8 | 8 | 8 | 8 | 30.25 | 38.93 | 35.22 | -4.97 | -8.68 | +3.70 |
| X25519 | 8 | 5 | 3 | 2 | 492.96 | 556.18 | 635.10 | -142.14 | -63.22 | -78.92 |

A led C in both waves and on both targets. X25519 contributed 85% of the net difference. To see the dependence on the task basket, the following rows each remove one task and all eight of its triplets.

| Task left out | C vs A | B vs A | C vs B |
| --- | ---: | ---: | ---: |
| Huffman | -30.62 | -22.06 | -8.56 |
| X25519 | -4.89 | -12.11 | +7.22 |
| Frame | -29.63 | -13.56 | -16.07 |
| Base64 | -35.00 | -26.41 | -8.60 |
| PNG | -34.12 | -26.62 | -7.50 |
| UTF | -32.32 | -23.02 | -9.30 |

**Service interruptions.** Three Sol sessions ended with a provider policy refusal: ARM64 frame decode in B in the first wave and x86-64 Huffman in C in both waves. Two had made no whole submission. There were no native transport failures. All three remain in the primary score. In the 45 complete groups free of these events, A still led C by 30.19 seconds per assignment.

**Controls.** The two models each used both targets at the registered effort. All six permutations of the three seats occurred once within each model, target and wave. The largest spread between starting times in a triplet was 8.34 ms or less. Twelve seats served four triplets at a time. The suite drained the first wave before the second. No pack or local tool reported a queue delay at the recorded precision. The initial messages, task files, target and available notes matched the registration. All six tasks excluded the prior UTF-8 example from the available files.

### What the cOders did

A helper request was an option, not a quota. On the returning tasks, **all 48** B and C sessions used it, making 971 requests. On the new tasks, only **11 of 48** did so, making 24 requests. All 72 new-task sessions delivered. They tell us a great deal about feasibility and little about helper-heavy development.

The following counts include the original feedback, even where the tools gave a poor answer. An entry first appears when the cOder saves a draft containing its function declaration. It need not compile. Names are counted within a session. A name can acquire a different contract or implementation.

| Quantity | A · Editor | B · Separate | C · Shared |
| --- | ---: | ---: | ---: |
| Sessions using local proofs | 0 | 30 | 29 |
| Local proof requests | 0 | 498 | 497 |
| Local checks shown | 0 | 150 | 149 |
| Local proof requests before first entry | 0 | 410 | 381 |
| Local stops before first entry | 0 | 261 | 254 |
| Local checks shown before first entry | 0 | 135 | 121 |
| Sessions checking helpers before the entry | 0 | 27 | 26 |
| Distinct helper names with a local stop | 0 | 107 | 105 |
| Those names shown later on a direct request | 0 | 62 | 69 |
| Line edits | 1,005 | 785 | 809 |
| Rejected actions | 78 | 89 | 93 |
| Assembly views | 122 | 54 | 32 |
| Concrete probes | 1 | 0 | 0 |
| Repeats recalling a diagnostic | 13 | 17 | 7 |
| Whole submissions | 418 | 199 | 181 |
| Whole pack invocations | 405 | 197 | 181 |
| Sessions without a submission | 0 | 1 | 2 |
| On-time deliveries on submission one | 19 | 26 | 21 |
| Sessions getting past a previous whole-program stop | 27 | 15 | 21 |
| Sessions later stopped on a previously completed name | 5 | 1 | 0 |

Of 995 helper requests, 299 received `shown`, 674 stopped, and 22 recalled a previous report without starting a new check. The last group is separate from both successes and stops. In 53 sessions the cOder tried a helper before even declaring the entry. The 791 requests in this phase included 256 local successes and 515 new stops. A later direct check succeeded for 131 of the 212 session-local names that had a stop at any point. These were real repairs or revisions, not 131 complete deliveries.

The numbers below are median elapsed seconds, with the number of sessions that reached each event. The last row includes only timely deliveries. Because the contributing sessions differ across rows, the medians do not add up to an average wait.

| Observed event or interval | A median | B median | C median |
| --- | ---: | ---: | ---: |
| First local proof shown | — | 26.39 s (29) | 35.00 s (29) |
| First draft with an entry | 40.16 s (48) | 39.07 s (47) | 44.31 s (46) |
| First submission | 42.75 s (48) | 69.65 s (47) | 44.32 s (46) |
| From first submission to delivery | 4.20 s (37) | 3.56 s (34) | 3.67 s (33) |

There were 798 whole submissions and 702 distinct submitted sources. Fifteen submissions recalled a definite stop. Some other repeats still needed a new invocation, including attempts after a search limit. The producer recorded primary work on functions in dependency order. A previously completed name later became a stop in five A sessions, one B and no C sessions. A probe of a later function after an earlier failure does not count as its completion.

### Where the time went

These are sums across sessions, not elapsed time for the parallel suite. API time includes service and transport, not just deliberation. Local tools include helper proofs and inspections. The audit column counts the overlapping verification phase once. Native time includes setup and any relay. The live tool subtotal in the original results used the first audit duration instead of the whole phase. This did **not** define delivery time: the monotonic clock included the full phase.

| Quantity | A · Editor | B · Separate | C · Shared |
| --- | ---: | ---: | ---: |
| Model API seconds | 5,553.77 | 5,308.65 | 5,456.13 |
| Local tool seconds | 124.25 | 4,438.24 | 4,026.02 |
| Whole pack seconds | 6,446.34 | 3,384.09 | 3,481.21 |
| Parallel audit phase, seconds | 32.52 | 19.26 | 25.30 |
| Native harness seconds | 58.93 | 64.22 | 27.12 |
| Tool queue seconds before pack or local action | 0.00 | 0.00 | 0.00 |
| Seconds beyond the window | 182.29 | 748.85 | 497.27 |
| Model turns including note requests | 671 | 884 | 853 |
| Input tokens recorded | 22,152,840 | 29,225,768 | 27,222,029 |
| Cached input tokens recorded | 16,604,869 | 22,734,373 | 21,516,575 |
| Completion tokens recorded | 442,844 | 399,679 | 407,027 |
| Note requests | 46 | 38 | 41 |
| Sessions reading notes | 45 | 37 | 41 |

Compared with A, B and C each spent less time on complete builds but more on local tools than they saved on those builds. C also sent more context and fewer completion tokens than A. Token counts alone would miss the time spent waiting for the tools. Model time was not isolated from provider latency. The results tables preserve reported usage; the provider errors lack complete cost and timing data.

**Optional notes.** The same index policy applied to all workflows. All 72 sessions on returning tasks read notes. No one received another session's program, a reference implementation or a native oracle. Reading a note was a choice after assignment, not a balancing variable. We did not adjust the scores for it.

**The final minute.** The following table intersects recorded activity intervals with seconds 660 through 720, stopping at completion. It counts only observed work, not the time penalty for an early miss. Local work includes processing edits. Durations beyond 720 seconds do not appear here.

| Quantity | A · Editor | B · Separate | C · Shared |
| --- | ---: | ---: | ---: |
| Sessions still active at 660 seconds | 12 | 14 | 12 |
| Model calls | 153.24 | 144.23 | 130.11 |
| Local work | 1.57 | 71.46 | 26.41 |
| Pack | 533.92 | 603.03 | 544.57 |
| Successful audits and native tests | 7.95 | 0.85 | 0.00 |
| Other | 0.20 | 0.18 | 0.18 |
| Total observed seconds in final minute | 696.88 | 819.75 | 701.28 |

In these 38 sessions, whole builds occupied 1,681.51 of 2,217.90 observed seconds, about 76%. Two programs arrived in that last minute. A faster negative answer is useful only when it leaves time for a better decision and says what the tool actually established.

### All 48 matched groups

The lines span the timely deliveries in each row. The last column puts misses outside the time axis. The ring is the late pass. Frame means the bounded Zstandard Raw/RLE frame task. Huffman means the compressed-literals task, not a full Zstandard decoder.

![Every group, with separate columns for time and misses](triplets-crucible31-ode2-incremental-c652.svg)

<details>
<summary>Exact group outcomes, rounded to hundredths of a second</summary>

The last column is the capped difference, positive for C. A dash means the window closed without a delivery. API denotes a provider refusal and Stop a voluntary stop.

| Task | Model | Target | Wave | A | B | C | C vs A |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Huffman | Astra | ARM64 | 1 | — | — | — | 0.00 |
| Huffman | Astra | ARM64 | 2 | — | — | — | 0.00 |
| Huffman | Astra | x86-64 | 1 | — | — | — | 0.00 |
| Huffman | Astra | x86-64 | 2 | — | — | — | 0.00 |
| Huffman | Sol | ARM64 | 1 | 612.27 | — | — | -107.73 |
| Huffman | Sol | ARM64 | 2 | — | — | — | 0.00 |
| Huffman | Sol | x86-64 | 1 | — | — | API | 0.00 |
| Huffman | Sol | x86-64 | 2 | — | — | API | 0.00 |
| X25519 | Astra | ARM64 | 1 | 224.40 | 313.77 | Late 947.18 | -495.60 |
| X25519 | Astra | ARM64 | 2 | 430.16 | — | 228.91 | +201.26 |
| X25519 | Astra | x86-64 | 1 | 245.42 | 278.08 | 531.89 | -286.47 |
| X25519 | Astra | x86-64 | 2 | 175.60 | 257.62 | Stop | -544.40 |
| X25519 | Sol | ARM64 | 1 | — | — | — | 0.00 |
| X25519 | Sol | ARM64 | 2 | 708.12 | — | — | -11.88 |
| X25519 | Sol | x86-64 | 1 | Stop | — | — | 0.00 |
| X25519 | Sol | x86-64 | 2 | — | — | Stop | 0.00 |
| Frame | Astra | ARM64 | 1 | 80.12 | 93.46 | 148.23 | -68.11 |
| Frame | Astra | ARM64 | 2 | 89.68 | 99.43 | Stop | -630.32 |
| Frame | Astra | x86-64 | 1 | 122.35 | 93.81 | 113.63 | +8.72 |
| Frame | Astra | x86-64 | 2 | — | 699.75 | 94.33 | +625.67 |
| Frame | Sol | ARM64 | 1 | 197.40 | API | 171.58 | +25.82 |
| Frame | Sol | ARM64 | 2 | 257.36 | 182.52 | 139.47 | +117.88 |
| Frame | Sol | x86-64 | 1 | 173.31 | 228.96 | 241.85 | -68.54 |
| Frame | Sol | x86-64 | 2 | 149.62 | 119.65 | 308.21 | -158.59 |
| Base64 | Astra | ARM64 | 1 | 14.50 | 11.68 | 13.28 | +1.23 |
| Base64 | Astra | ARM64 | 2 | 10.25 | 11.44 | 11.45 | -1.20 |
| Base64 | Astra | x86-64 | 1 | 15.82 | 15.63 | 21.41 | -5.60 |
| Base64 | Astra | x86-64 | 2 | 17.60 | 16.26 | 16.43 | +1.17 |
| Base64 | Sol | ARM64 | 1 | 58.11 | 18.05 | 26.32 | +31.79 |
| Base64 | Sol | ARM64 | 2 | 42.93 | 36.24 | 19.43 | +23.50 |
| Base64 | Sol | x86-64 | 1 | 35.72 | 31.14 | 36.36 | -0.64 |
| Base64 | Sol | x86-64 | 2 | 34.78 | 23.36 | 17.57 | +17.21 |
| PNG | Astra | ARM64 | 1 | 27.28 | 15.13 | 12.75 | +14.53 |
| PNG | Astra | ARM64 | 2 | 15.00 | 15.17 | 15.17 | -0.16 |
| PNG | Astra | x86-64 | 1 | 11.32 | 14.17 | 13.31 | -1.99 |
| PNG | Astra | x86-64 | 2 | 20.75 | 12.28 | 32.72 | -11.97 |
| PNG | Sol | ARM64 | 1 | 37.38 | 16.86 | 18.74 | +18.64 |
| PNG | Sol | ARM64 | 2 | 27.47 | 14.61 | 16.38 | +11.08 |
| PNG | Sol | x86-64 | 1 | 37.72 | 12.76 | 13.11 | +24.62 |
| PNG | Sol | x86-64 | 2 | 13.69 | 15.21 | 36.50 | -22.81 |
| UTF | Astra | ARM64 | 1 | 18.64 | 22.96 | 19.03 | -0.40 |
| UTF | Astra | ARM64 | 2 | 17.12 | 43.03 | 18.04 | -0.92 |
| UTF | Astra | x86-64 | 1 | 24.74 | 27.36 | 24.45 | +0.29 |
| UTF | Astra | x86-64 | 2 | 23.65 | 30.18 | 30.07 | -6.42 |
| UTF | Sol | ARM64 | 1 | 74.61 | 78.78 | 60.46 | +14.15 |
| UTF | Sol | ARM64 | 2 | 25.46 | 67.59 | 49.10 | -23.64 |
| UTF | Sol | x86-64 | 1 | 18.01 | 19.19 | 34.04 | -16.03 |
| UTF | Sol | x86-64 | 2 | 39.77 | 22.33 | 46.60 | -6.83 |

</details>

## 2. Ode Toolchain: separate the machine's work from the cOder’s choices

### A lost proof on the longest successful build

In the first ARM64 wave, Astra used C to build X25519. The cOder first proved a scalar projection of the ladder, the repeated calculation at the heart of X25519. Then the cOder chose to compute all eight words in one traversal. The private check for that version spent 411.27 seconds in the tool and finished at 507.71 seconds. The first whole submission had a call in a store expression. The next whole source preserved every byte of the 494-line draft from the private check. It reached the builder at 516.00 seconds.

The builder then spent **421.11 seconds** in pack. The same ladder required **9,808 producer queries twice**. The complete library arrived at 947.18 seconds, after the deadline. Both verifiers accepted it and it passed all 26 native cases. The late pass remains a miss.

Why solve it twice? A private proof uses local names. The packer numbers the formal parameters of the definitions it needs. In this instance, names such as `u` and `a0` occupied exactly the same binding position. We compared the key inputs and found that difference even when the instructions and terms matched. The key included the spelling. The producer now compares local binding positions, distinguishes them from calls and fields, and indexes the statement once. A hit still requires matching annotations and replay. The final object still needs its own complete verification.

The live data below count primary function records, not whole objects. We attributed a hit to the most recent recorded successful write of that key, in that session and cache, in producer order. Every hit had such a writer. Secondary diagnostic probes are counted separately. Final packs include the late pass.

| Quantity | A · Editor | B · Separate | C · Shared |
| --- | ---: | ---: | ---: |
| Earlier submission → submission | 9,994 | 4,156 | 4,380 |
| Helper → helper | 0 | 9,380 | 7,891 |
| Helper → submission | 0 | 0 | 35 |
| Submission → helper | 0 | 0 | 0 |
| Sessions reusing across operations | 0 | 0 | 10 |
| Technical deliveries with helper → final pack hits | 0 | 0 | 4 |
| Helper → final pack hits | 0 | 0 | 6 |
| All final pack hits | 243 | 150 | 142 |
| All primary records in final packs | 552 | 480 | 465 |
| Helper queries | 0 | 757,128 | 667,008 |
| Submission queries | 857,476 | 478,931 | 398,595 |
| Secondary diagnostic queries | 110,593 | 63,534 | 33,882 |

In the live C workflow only **six** helper records carried over into four final deliveries. Reuse within the same operation was common. A fresh check could also cost time without ever leading to a complete submission.

### The same 1,965 operations, with and without transfer

After scoring, we replayed all 144 saved histories under both policies. Every invocation used the actual saved source at that step. Each pair started with empty, isolated caches. We preserved the order of operations and alternated which policy went first, starting from a bit derived from the session ID. The tools ran the 973 helper checks, 783 packs, 208 assembly inspections and one explicit probe. Display, rejected input and recalled reports did not start tools. No new model replies or native tests were part of this comparison.

We did this twice. **As run** uses the registered revision and binaries. **Repaired** is an additional diagnostic comparison after we found the key defect. Only the producer key and statement indexing changed. Both use the same registered verifiers, including the Rust issue below. We verified the saved input digest, binary digests, result file, operation order, source digests, return codes, stop causes, primary record counts, selected submission sites and successful objects. In each of the four replays **all 105 complete objects matched their original bytes**, including the embedded proofs.

The two rows for each group hold the histories fixed. “Fewer” means separate minus shared primary queries; extra hits are net differences. Times sum observed operation durations in seconds across concurrent sessions, not end-to-end delivery times. The 56 histories with both operations are a subset of the 144. A, B and C identify where the histories came from, not their replay policy.

| Original histories | Key | Separate queries | Shared queries | Fewer | Net extra hits | Histories with fewer queries | Separate seconds | Shared seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| all | as run | 3,159,353 | 3,158,670 | 683 | +31 | 20/144 | 24,777.8 | 24,752.6 |
| all | repaired | 3,154,902 | 2,900,941 | 253,961 | +1,428 | 56/144 | 27,026.8 | 25,709.3 |
| both operations | as run | 2,168,214 | 2,167,531 | 683 | +31 | 20/56 | 16,431.4 | 16,449.6 |
| both operations | repaired | 2,163,802 | 1,909,841 | 253,961 | +1,428 | 56/56 | 17,933.8 | 16,634.8 |
| A | as run | 857,476 | 857,476 | 0 | +0 | 0/48 | 7,438.1 | 7,395.6 |
| A | repaired | 857,437 | 857,437 | 0 | +0 | 0/48 | 8,102.1 | 8,081.2 |
| B | as run | 1,236,059 | 1,235,591 | 468 | +18 | 10/48 | 8,817.4 | 8,827.0 |
| B | repaired | 1,231,746 | 1,099,529 | 132,217 | +750 | 29/48 | 9,641.3 | 9,120.1 |
| C | as run | 1,065,818 | 1,065,603 | 215 | +13 | 10/48 | 8,522.2 | 8,530.0 |
| C | repaired | 1,065,719 | 943,975 | 121,744 | +678 | 27/48 | 9,283.4 | 8,508.1 |

**What changed with the repair?** Sharing now reduced primary queries by 11.74% in the 56 histories with both operations. All 56 used fewer queries and spent less summed time in the tools with sharing. The median difference was **1,977 queries and 8.12 seconds**. Without the late X25519 history it was 1,971 queries and 6.56 seconds across 55 histories. The effect did not require that single large example. Of the 253,961 queries saved, 236,714 came from whole submissions and 17,247 from local checks. The other 88 histories had no opportunity to reuse across operations. Their primary query counts tied between policies.

**Why not compare elapsed time down a column?** The two jobs ran at different speeds. Even the 208 assembly inspections, which do not use a proof cache, took about 5.5% longer in the second job under the separate policy. The editor histories, which cannot transfer, also took longer. We compare the two policies **within** a job. The counts measure work deterministically. The times are observations of the tool service, not a controlled speed verdict about the two revisions. A faster tool can change which action the cOder takes next. We cannot turn the difference into extra deliveries.

For the late library, separate versus shared in the repaired replay gave **14,416 versus 755** primary queries for the last pack, with 0 versus 28 hits in 30 records. A second, narrower reproduction started cold with only the last helper check and final submission. It recovered 26 records and needed 1,130 queries. The full history also supplied the earlier inversion work. Both tests avoided searching the ladder a second time.

One editor record merited a separate check. Two functions, `choose_fe` in an earlier submission and `mux` in a later one, became byte-for-byte identical source after renaming the function and one formal. The repair saved 39 queries under **both** policies, within submissions. This is not transfer from a helper. The only other alerts in the key-only replay were the two reproductions of the same private verifier disagreement below.

### A contract error before either verifier ran

While reducing a nested specification binding, we found a more serious compiler bug. Consider this definition:

```ode
spec fn get(x: nat) -> nat {
    let t = x + 1
    if x == 0 { let x = 8
        t + x } else { t }
}
```

At zero, `t` is one. The branch adds eight, giving **9**. The previous translation substituted the outer expression inside the branch and let the new `x` capture it. The contract that reached the verifiers said **17**. On both architectures, code returning 17 for zero was `shown` against that translation. A related example let a comprehension index capture a parameter.

This is a fault in the path from source to formal contract. Agreement between two verifiers on the same statement cannot detect it. **The customer's independent choice of contract matters.** The compiler now interprets a binding in the scope where it is defined. On each target the corrected contract matches an independently written `.ocl`, the implementation returning 9 passes both readers, and returning 17 gives a counterexample. The tests also cover a binding entirely within a branch, a shadowing index and the order of two exports. Adding a second export had been able to change the first export's contract ID.

We compared the 105 complete programs, including their imports. Among 2,572 specification function instances there were no `let` bindings. All entry IDs, full specification declarations and complete function contracts matched before and after these repairs. This limits the impact on **this study**, not on other source programs. A user of an earlier translation involving shadowing should compare the formal text with the intended definition, not just repeat the audit on the same object.

### One real verifier disagreement

A private Huffman check on ARM64, Astra, wave two, C, action seven reached `tree`. Lean accepted and Rust stopped. No delivery used this as evidence. We reproduced the disagreement on both targets and reduced it to a two-byte list. The right element calls a definition whose proof can also supply a fact for the left element.

Lean evaluates the expressions from left to right, then resolves the pending calls on the way back, right to left. Rust resolved list elements immediately. It expected a comparison record where the proof offered another definition opening. The Rust reader now shares one argument evaluator across four paths, preserving byte order. The same two original 38-function proofs passed both readers after the repair, one per target. In the small controls both readers rejected an altered proof, and a wrong output gave a counterexample. The Lean acceptance rules did not change.

### When the feedback described the wrong failure

- **Wrong function.** In 80 local reports across 26 sessions, a later caller had no proof section yet. The tool reported that absence instead of the actual earlier stop. One report was a recall. We replayed all 61 distinct session, helper and source combinations. Each now reports the earlier obligation. None thereby became a success.
- **Wrong file.** A concrete counterexample in `join4` showed a read at line 52, but displayed a closing brace from the importing file. The address really was outside the input. The corrected report names `zstd_huff_lib.ode`, line 52, `let last: u64 = src[end - 1]`. The compiler now records one location map using the source it parsed. An imported inline template points to its call site. A later edit on disk cannot change the reported line.
- **Wrong clause.** When a join and loop shared an instruction, the main report correctly named a failed inequality, but a second lookup blamed an equality from the loop. We removed that lookup and several guesses based on nearby loops and joins. The tool marks an approximate location as such.
- **Wrong kind of bound.** A return in `fold` was described as a scalar-result problem. Replay showed the requested eight-byte field at offset 40 must be below two. The output range from `carry` recorded only a bound of five. The distinction is now visible.

### A cost in the editing protocol

The original interface rejected 260 of the 2,270 actions, including 251 from Sol. The associated replies took 3,055.77 recorded API seconds across sessions. That is **not** an estimate of time saved by a different parser. In 190 cases a valid operation was followed by a note rather than another command. Another 41 attempted line edits followed by an append.

The revised interface accepts a trailing note, one final append after edits and an insertion before a line. A conflicting command, a second source block after the operation, or overlapping edits still invalidates the transaction. We tested each reply against its actual preceding snapshot. All **2,010** previously accepted operations produced exactly the same source, command, target and edit counts. Of the 260 rejections, 243 now parse. None of these new interpretations changed a recorded session.

The harness also separates provider refusals from proof stops, records request time without inventing token use, counts the whole audit phase, leaves absent timings out of percentiles, and avoids keeping duplicate note text. The postmortem now calls out disagreements on private proofs. These are changes for future measurements.

## 3. Ode Language: what the successful programs and remaining stops teach us

### Two changes that made a proof tractable

**Huffman.** Sol delivered the only Huffman success in this study, on ARM64 with A in wave one. Its nineteenth submission arrived at the builder at 580.04 seconds. The library passed at 612.27 seconds: 60 functions, 4,163 instructions, 17,052 code bytes, 1,415,577 proof bytes, and 56 native cases. The final pack reused 59 primary function records from previous whole submissions. A has no separate helper-proof command, but it does keep work.

The previous version copied all 512 bytes from a decoded buffer. The cOder instead copied the `r` actual bytes, then wrote the zero padding in a second loop. The following sketch omits invariant clauses. The cOder made the change in **both** the single-stream and four-stream paths.

```diff
- for i in 0..512 { out[i] := data[i] }
+ for i in 0..r   { out[i] := data[i] }
+ for i in r..512 { out[i] := 0 }
```

We split the two source files at the boundary between these paths and tried all four combinations with the repaired tools, the cache off, the same contract and both verifiers. The counts include all primary queries in each fresh build. The three samples at the limit are not counterexamples.

| Single-stream path | Four-stream path | Primary queries | Result |
| --- | --- | ---: | --- |
| Earlier | Earlier | 15,589 | `no proof found`, limit at first output loop |
| Earlier | Split copy and padding | 15,589 | `no proof found`, same site |
| Split copy and padding | Earlier | 17,424 | `no proof found`, limit at second path |
| Split copy and padding | Split copy and padding | 12,714 | `shown` |

This isolates a useful choice by the cOder. It does not establish that every copy should be split. The original task still calls for the entire result, including zero padding.

**X25519.** Sol's ARM64 editor session in wave two also supplies a revealing contrast. Submission eight already computed the ladder and inverse once each. Its pack took 312.38 seconds and stopped on the first output byte. Submission nine gave a separate helper responsibility for the four mathematical words. The caller only had to connect them to the output bytes. Here is the new boundary:

```ode
fn compute(out: &out Fe, scalar: &[u8; 32], u_in: &[u8; 32])
    ensures out.w0 == spec.x25519_word(scalar,u_in,0),
            out.w1 == spec.x25519_word(scalar,u_in,1),
            out.w2 == spec.x25519_word(scalar,u_in,2),
            out.w3 == spec.x25519_word(scalar,u_in,3)
```

Twenty-four of the 26 final records came from the submission cache. The ninth pack took 26.31 seconds. Delivery, including all 26 native cases, took 708.12 seconds from the start. With the cache off, the earlier draft still stopped at byte zero and the final one passed both verifiers. The live time difference includes both reuse and a change of program. These are not isolated timings for a new proof rule.

### What the libraries actually compute

We followed the source calls to the loops for the ladder and inversion, counting constant replication at the call sites. The reference is separate from the 11 complete X25519 candidates. The last column counts complete candidate implementations, not attempts.

| Ladder traversals per result | Inversion traversals per result | Implementations |
| ---: | ---: | ---: |
| 1 | 1 | 1 |
| 1 | 4 | 1, the late pass |
| 8 | 4 | 8 |
| 32 | 16 | 1 |

The reference uses eight ladder traversals and one inversion. In the 32-traversal library each of four output words triggers eight ladder calls and four inversions. In the single-traversal library, the ladder returns all the coordinates together. Both meet the customer's contract. The second design is possible in Ode today. A scalar projection may be an attractive proof boundary and an expensive unit of execution.

For the three new tasks we also ran the instruction-table interpreter on the actual delivered code, following callees, with two valid inputs per object. We compared the return, the entire output and the input bytes read. We counted a repeated read every time and counted a wide access by its width. The table gives **input bytes read**, not the number of load instructions. Each row covers 24 candidate programs. All six reference objects were separate controls.

| Task and input | 16 input bytes | 64 input bytes |
| --- | ---: | ---: |
| Base64, repeated `YWJj` | 40 in two programs, 64 in 22 | 160 in two, 256 in 22 |
| PNG, one valid IDAT chunk | 28 in eight programs, 29 in 16 | 124 in eight, 125 in 16 |
| UTF-8 to UTF-16LE, ASCII `A` | 288 in all 24 | 4,224 in all 24 |

For these ASCII probes the counts match one validation pass plus a fresh prefix scan for each of the two output bytes per character. The references have the same counts. The indexed definition makes it easy to prove one output position by starting at the beginning. It does not require that implementation. A forward loop with a proof relating its cursor to the output prefix would address a different engineering problem from getting the first correct program. Two input sizes do not prove a complexity bound. Neither these counts nor native harness times are throughput benchmarks.

### What still prevented delivery

We kept all 801 recorded rounds. Three are provider errors. Of 798 whole submissions, 105 passed technically, 15 recalled a prior report, 110 stopped at pack without a recorded proof cause, 384 had an ordinary proof stop, 180 reached a search limit and four were `refused with a proof`. The four concrete cases were a checksum, an address outside the input, an output byte in a header and a rank result. The [recorded categories](results-crucible31-ode2-incremental-c652.md) describe the original observations. We did not overwrite them with new labels.

Three arithmetic labels account for 443 rounds. Of these, 169 were samples at a limit. Reading all 443 as missing arithmetic rules would give a very different and poorly supported diagnosis. The most frequent limit signature, 38 rounds in frame decoding, sampled whether the input had eight bytes. It identifies a recurring cost around a checksum lane. It does not establish a wrong read or a missing precondition. A separate ladder maintenance attempt ran for 511.30 seconds and still stopped. A return case split is not evidence for an invariant at a loop back edge. We did not raise the global work limits, cut off local proofs, infer extra trace permissions, or insert spills.

**Frame reads.** A helper can establish a range of values indexed by position in a local array. The verifier tracks a range only if it can identify its elements, their arguments and their extent. A later merge of control paths can retain that description only within the shared scope. An error about a missing value does not mean the cOder omitted a write.

We inspected 35 distinct saved cases mentioning the two frame-read messages, including local checks. One mention was secondary to an earlier field obligation. Of the 34 primary examples, the new front end got past the original read in **14** by giving calculated private byte elements a direct definition the existing rule can use. None of those replays was a new delivery. The other 20 divide as follows:

- Ten calls wrote cells but their list definitions were not direct comprehensions. Four more had a list whose element was not a definition call.
- Four joins lost the range because an argument referred to a value outside the shared scope. A reduced pair on both architectures shows that an early return and a branch containing a join can have different proof scopes. Sibling paths do not inherit each other's stores.
- Two called for a byte of an eight-byte element. Identical total capacity does not make those two access widths interchangeable.

Replay now identifies the source operand, stack slot, access width and the observed change to the range. In two four-stream drafts the writes were real: the joins at lines 353 and 477 dropped all four indexed ranges. Elsewhere, one corrected computation reached a comparison involving `(r + 3) / 4` at the output step. A second draft with `let` inside a conditional definition reached a later search limit instead of stopping at the binding. We kept the existing memory rules. In particular, accepting a 52-byte local call output that ends halfway through a frame cell would require a proof about the neighboring bytes.

**Arithmetic on a held value.** A separate small test found another boundary. The caller reads a whole eight-byte element and masks the low byte. Its postcondition is `result == x % 256`. Ode can hold the element as a call value without having its defining equation among the arithmetic facts. The same instructions pass with the calculation named in a specification function, but that form has a different ID. It is not a substitute for the customer's order. The tool now displays the held arguments, definition and available bounds. The direct example remains `no proof found`.

All four reviewers of the [return evidence proposal](../PROPOSALS/return-call-evidence.md) opposed a new positional opening record as drafted. A path can return without consuming a record, so the next record might be intended for a different return. We adopted the diagnostic, not a new rule. A future design must demonstrate record ownership and a sound proof for the original ID.

### Engineering record

Before registration, two fresh bug reviews and four simplicity reviews led to preflight repairs in `7e3e83f0be6bcaa1ee263e9e32cc537caedbd9bc`. These corrected lexical initializer scope, aligned helper selection for proof, assembly and examples, kept the original module intact when choosing a target, and separated diagnostic probes from primary work. All twelve reference builds passed both readers and native tests: 3,523 examples per architecture. The three new references also matched 27,000 additional comparisons against independent standard libraries on x86-64.

The post-study repairs in `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` include the front end, Rust list rule alignment, cache keys, feedback, harness and documentation above. Trimming now avoids asking the same question when deleting any of several adjacent identical steps gives exactly the same rejected proof. In fresh builds of the 105 deliveries and 12 references, the producer made 250,694 primary queries before the repairs and 249,319 after. Fifty-four needed fewer queries; 63 tied. These are counts across the complete repairs, not a speed measurement.

All 105 original objects were audited against the task ID, architecture, ABI and full coverage on each revision. With proof caching off, each revision rebuilt every one byte for byte. The twelve reference outputs matched across revisions. The original native cases were not counted again. The full suite passed 439 tests with three skips. Separate runs covered 41 Rust tests and the release build, six two-target matrix checks, three soundness tests, 102 experiment tests and 15 paper tests. These counts overlap with the full suite. The eleven protected theorem statements and their axiom checks stand. The measured front end went from 12,863 to 12,545 lines, the Rust reader from 19,058 to 19,049 and `Core.lean` stayed at 8,191. [The language report](../ODE.pdf) and [Quickstart](../quickstart.pdf) remain 16 and five pages.

### Decision

Keep persistent editing as the common starting point. Offer early proof checks without requiring the cOder to use them. Keep the repaired sharing mechanism: the replay shows that it really does avoid work. Do not claim that the repaired workflow wins a fresh race. The earlier [batch versus Workshop comparison](comparison-crucible30-ode2-workshop-c651.md) varied more than one feature, and this study had no batch arm. Neither study isolates the effect of editing alone.

The strongest candidates chose their own mathematical boundaries. One moved the distinction between data and padding into two loops. Another made four words, rather than repeated scalar projections, the result of one helper. The next design question is whether a cOder can check a caller **before** a helper exists, see exactly which promises remain to be met, and keep useful earlier work when revising those promises. A conditional caller proof must never count as a delivery. Only the actual composition can meet the final audit.

### Evidence and reproduction

The registration is commit `b9daf091551340a5d7f37e89f2d246159466a3c6`. The recorded data let a reader recompute the contrasts. The replay file contains per-history counts and operation times for both cache policies, with the digest of each of the three producer inputs used in the additional run. The launch messages and stored replies are not needed to recompute the scores. Re-executing the histories requires the archived source snapshots; a new model generation is a different experiment.

Run these commands from the repository root to reproduce the comparisons and the historical scoreboards:

```sh
p=paper/EXPERIMENTS
python3 -B "$p/incremental.py" "$p/results-crucible31-ode2-incremental-c652.json"
python3 -B "$p/crucible.py" summary --all-crucibles
```

## Appendix: recorded sessions and review decisions

<details>
<summary>Model by task, costs, recorded time subtotals and all 144 sessions</summary>

The following tables are the automatic extraction for this study. The API and tool sum is the historical accounting subtotal; it does not include native execution and is not the capped wait used to score deliveries. Red marks include provider losses and the late pass.

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | ---: |
| crucible31-ode2-incremental-c652 | `base64_decode` | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.185 · 11.8s api · 2.5s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.078 · 28.6s api · 2.6s ode) | **24/24** ($0.131 · 20.2s api · 2.6s ode) |
| crucible31-ode2-incremental-c652 | `png_chunk` | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.185 · 14.7s api · 2.1s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.051 · 19.0s api · 2.4s ode) | **24/24** ($0.118 · 16.8s api · 2.2s ode) |
| crucible31-ode2-incremental-c652 | `utf8_to_utf16` | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.220 · 18.8s api · 5.8s ode) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 ($0.095 · 38.7s api · 5.6s ode) | **24/24** ($0.157 · 28.7s api · 5.7s ode) |
| crucible31-ode2-incremental-c652 | `x25519` | 🟩🟩🟥🟩🟩🟥🟩🟩🟩🟥🟩🟩 ($2.133 · 120.2s api · 292.0s ode) | 🟥🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 ($0.937 · 234.6s api · 561.1s ode) | **10/24** ($1.535 · 177.4s api · 426.6s ode) |
| crucible31-ode2-incremental-c652 | `zstd_frame_decode` | 🟩🟩🟩🟥🟩🟩🟩🟥🟩🟩🟩🟩 ($2.375 · 120.8s api · 134.6s ode) | 🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩 ($0.433 · 136.2s api · 56.6s ode) | **21/24** ($1.404 · 128.5s api · 95.6s ode) |
| crucible31-ode2-incremental-c652 | `zstd_huffman_literals` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 ($4.366 · 275.7s api · 455.9s ode) | 🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 ($1.285 · 340.8s api · 310.3s ode) | **1/24** ($2.826 · 308.3s api · 383.1s ode) |
| **All Crucibles** | **All tasks** | **55/72** ($1.577 · 93.7s api · 148.8s ode; tot $113.57) | **49/72** ($0.480 · 133.0s api · 156.4s ode; tot $34.55) | **104/144** ($1.029; tot $148.12) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible31-ode2-incremental-c652 | `gpt-6.2-astra` | 🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟩🟥🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟥🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟩🟩🟥🟩🟩🟩🟩🟩🟥 | 55/72 (76.4%) | $1.577 | 93.7 s | 148.8 s | **242.5 s** | $113.57 |
| crucible31-ode2-incremental-c652 | `gpt-6.2-sol` | 🟩🟩🟩🟥🟩🟩🟩🟩🟩🟩🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟥🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥🟩🟩🟩🟥🟩🟥 | 49/72 (68.1%) | $0.480 | 133.0 s | 156.4 s | **289.4 s** | $34.55 |
| **crucible31-ode2-incremental-c652** | **All models** | — | **104/144 (72.2%)** | **$1.029** | **113.3 s** | **152.6 s** | **265.9 s** | **$148.12** |

### crucible31-ode2-incremental-c652 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `base64_decode` | `gpt-6.2-astra` | `arm64` | `editor_w1` | 🟩 PASS | $0.226 | 11.4 s | 2.5 s | **13.9 s** |
| `base64_decode` | `gpt-6.2-astra` | `arm64` | `editor_w2` | 🟩 PASS | $0.200 | 7.3 s | 2.4 s | **9.7 s** |
| `base64_decode` | `gpt-6.2-astra` | `arm64` | `shared_w1` | 🟩 PASS | $0.049 | 10.5 s | 2.2 s | **12.7 s** |
| `base64_decode` | `gpt-6.2-astra` | `arm64` | `shared_w2` | 🟩 PASS | $0.202 | 8.4 s | 2.5 s | **10.9 s** |
| `base64_decode` | `gpt-6.2-astra` | `arm64` | `split_w1` | 🟩 PASS | $0.202 | 9.2 s | 1.9 s | **11.1 s** |
| `base64_decode` | `gpt-6.2-astra` | `arm64` | `split_w2` | 🟩 PASS | $0.201 | 8.4 s | 2.4 s | **10.8 s** |
| `base64_decode` | `gpt-6.2-astra` | `x86_64` | `editor_w1` | 🟩 PASS | $0.244 | 13.4 s | 2.3 s | **15.7 s** |
| `base64_decode` | `gpt-6.2-astra` | `x86_64` | `editor_w2` | 🟩 PASS | $0.267 | 14.7 s | 2.7 s | **17.5 s** |
| `base64_decode` | `gpt-6.2-astra` | `x86_64` | `shared_w1` | 🟩 PASS | $0.111 | 17.8 s | 3.5 s | **21.3 s** |
| `base64_decode` | `gpt-6.2-astra` | `x86_64` | `shared_w2` | 🟩 PASS | $0.236 | 13.6 s | 2.7 s | **16.3 s** |
| `base64_decode` | `gpt-6.2-astra` | `x86_64` | `split_w1` | 🟩 PASS | $0.234 | 13.1 s | 2.4 s | **15.5 s** |
| `base64_decode` | `gpt-6.2-astra` | `x86_64` | `split_w2` | 🟩 PASS | $0.053 | 13.5 s | 2.7 s | **16.1 s** |
| `base64_decode` | `gpt-6.2-sol` | `arm64` | `editor_w1` | 🟩 PASS | $0.153 | 55.1 s | 2.4 s | **57.5 s** |
| `base64_decode` | `gpt-6.2-sol` | `arm64` | `editor_w2` | 🟩 PASS | $0.070 | 38.6 s | 3.7 s | **42.3 s** |
| `base64_decode` | `gpt-6.2-sol` | `arm64` | `shared_w1` | 🟩 PASS | $0.076 | 23.2 s | 2.5 s | **25.7 s** |
| `base64_decode` | `gpt-6.2-sol` | `arm64` | `shared_w2` | 🟩 PASS | $0.028 | 14.9 s | 3.8 s | **18.8 s** |
| `base64_decode` | `gpt-6.2-sol` | `arm64` | `split_w1` | 🟩 PASS | $0.054 | 15.2 s | 2.2 s | **17.5 s** |
| `base64_decode` | `gpt-6.2-sol` | `arm64` | `split_w2` | 🟩 PASS | $0.048 | 33.4 s | 2.2 s | **35.5 s** |
| `base64_decode` | `gpt-6.2-sol` | `x86_64` | `editor_w1` | 🟩 PASS | $0.100 | 33.1 s | 2.5 s | **35.6 s** |
| `base64_decode` | `gpt-6.2-sol` | `x86_64` | `editor_w2` | 🟩 PASS | $0.124 | 32.1 s | 2.6 s | **34.6 s** |
| `base64_decode` | `gpt-6.2-sol` | `x86_64` | `shared_w1` | 🟩 PASS | $0.124 | 33.8 s | 2.5 s | **36.2 s** |
| `base64_decode` | `gpt-6.2-sol` | `x86_64` | `shared_w2` | 🟩 PASS | $0.021 | 14.9 s | 2.6 s | **17.4 s** |
| `base64_decode` | `gpt-6.2-sol` | `x86_64` | `split_w1` | 🟩 PASS | $0.093 | 28.6 s | 2.4 s | **31.0 s** |
| `base64_decode` | `gpt-6.2-sol` | `x86_64` | `split_w2` | 🟩 PASS | $0.042 | 20.8 s | 2.4 s | **23.2 s** |
| `png_chunk` | `gpt-6.2-astra` | `arm64` | `editor_w1` | 🟩 PASS | $0.363 | 24.8 s | 1.8 s | **26.6 s** |
| `png_chunk` | `gpt-6.2-astra` | `arm64` | `editor_w2` | 🟩 PASS | $0.213 | 12.6 s | 1.8 s | **14.4 s** |
| `png_chunk` | `gpt-6.2-astra` | `arm64` | `shared_w1` | 🟩 PASS | $0.212 | 10.3 s | 1.8 s | **12.2 s** |
| `png_chunk` | `gpt-6.2-astra` | `arm64` | `shared_w2` | 🟩 PASS | $0.203 | 12.6 s | 1.9 s | **14.5 s** |
| `png_chunk` | `gpt-6.2-astra` | `arm64` | `split_w1` | 🟩 PASS | $0.213 | 12.7 s | 1.8 s | **14.6 s** |
| `png_chunk` | `gpt-6.2-astra` | `arm64` | `split_w2` | 🟩 PASS | $0.062 | 12.7 s | 1.9 s | **14.6 s** |
| `png_chunk` | `gpt-6.2-astra` | `x86_64` | `editor_w1` | 🟩 PASS | $0.257 | 9.0 s | 2.2 s | **11.2 s** |
| `png_chunk` | `gpt-6.2-astra` | `x86_64` | `editor_w2` | 🟩 PASS | $0.052 | 18.6 s | 2.1 s | **20.6 s** |
| `png_chunk` | `gpt-6.2-astra` | `x86_64` | `shared_w1` | 🟩 PASS | $0.260 | 10.9 s | 2.3 s | **13.2 s** |
| `png_chunk` | `gpt-6.2-astra` | `x86_64` | `shared_w2` | 🟩 PASS | $0.090 | 30.2 s | 2.3 s | **32.6 s** |
| `png_chunk` | `gpt-6.2-astra` | `x86_64` | `split_w1` | 🟩 PASS | $0.248 | 11.6 s | 2.4 s | **14.0 s** |
| `png_chunk` | `gpt-6.2-astra` | `x86_64` | `split_w2` | 🟩 PASS | $0.047 | 9.9 s | 2.2 s | **12.1 s** |
| `png_chunk` | `gpt-6.2-sol` | `arm64` | `editor_w1` | 🟩 PASS | $0.082 | 34.7 s | 2.0 s | **36.8 s** |
| `png_chunk` | `gpt-6.2-sol` | `arm64` | `editor_w2` | 🟩 PASS | $0.031 | 25.0 s | 1.9 s | **26.9 s** |
| `png_chunk` | `gpt-6.2-sol` | `arm64` | `shared_w1` | 🟩 PASS | $0.053 | 14.6 s | 3.5 s | **18.1 s** |
| `png_chunk` | `gpt-6.2-sol` | `arm64` | `shared_w2` | 🟩 PASS | $0.017 | 12.7 s | 3.3 s | **15.9 s** |
| `png_chunk` | `gpt-6.2-sol` | `arm64` | `split_w1` | 🟩 PASS | $0.017 | 14.1 s | 2.2 s | **16.3 s** |
| `png_chunk` | `gpt-6.2-sol` | `arm64` | `split_w2` | 🟩 PASS | $0.012 | 11.8 s | 2.1 s | **13.9 s** |
| `png_chunk` | `gpt-6.2-sol` | `x86_64` | `editor_w1` | 🟩 PASS | $0.093 | 35.4 s | 2.2 s | **37.6 s** |
| `png_chunk` | `gpt-6.2-sol` | `x86_64` | `editor_w2` | 🟩 PASS | $0.059 | 11.2 s | 2.4 s | **13.6 s** |
| `png_chunk` | `gpt-6.2-sol` | `x86_64` | `shared_w1` | 🟩 PASS | $0.059 | 10.9 s | 2.1 s | **13.0 s** |
| `png_chunk` | `gpt-6.2-sol` | `x86_64` | `shared_w2` | 🟩 PASS | $0.072 | 34.0 s | 2.3 s | **36.4 s** |
| `png_chunk` | `gpt-6.2-sol` | `x86_64` | `split_w1` | 🟩 PASS | $0.059 | 10.7 s | 1.9 s | **12.7 s** |
| `png_chunk` | `gpt-6.2-sol` | `x86_64` | `split_w2` | 🟩 PASS | $0.058 | 12.5 s | 2.6 s | **15.1 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `arm64` | `editor_w1` | 🟩 PASS | $0.243 | 14.7 s | 3.1 s | **17.8 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `arm64` | `editor_w2` | 🟩 PASS | $0.080 | 12.9 s | 3.4 s | **16.3 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `arm64` | `shared_w1` | 🟩 PASS | $0.247 | 15.3 s | 3.2 s | **18.6 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `arm64` | `shared_w2` | 🟩 PASS | $0.079 | 13.5 s | 4.0 s | **17.5 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `arm64` | `split_w1` | 🟩 PASS | $0.259 | 16.8 s | 5.3 s | **22.1 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `arm64` | `split_w2` | 🟩 PASS | $0.175 | 18.9 s | 23.3 s | **42.2 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `x86_64` | `editor_w1` | 🟩 PASS | $0.314 | 21.1 s | 3.5 s | **24.6 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `x86_64` | `editor_w2` | 🟩 PASS | $0.313 | 20.1 s | 3.5 s | **23.5 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `x86_64` | `shared_w1` | 🟩 PASS | $0.096 | 20.9 s | 3.5 s | **24.3 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `x86_64` | `shared_w2` | 🟩 PASS | $0.167 | 24.2 s | 5.8 s | **29.9 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `x86_64` | `split_w1` | 🟩 PASS | $0.318 | 22.4 s | 4.8 s | **27.2 s** |
| `utf8_to_utf16` | `gpt-6.2-astra` | `x86_64` | `split_w2` | 🟩 PASS | $0.353 | 24.2 s | 5.8 s | **30.0 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `arm64` | `editor_w1` | 🟩 PASS | $0.119 | 64.1 s | 9.7 s | **73.8 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `arm64` | `editor_w2` | 🟩 PASS | $0.062 | 21.8 s | 2.9 s | **24.7 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `arm64` | `shared_w1` | 🟩 PASS | $0.147 | 50.7 s | 9.0 s | **59.6 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `arm64` | `shared_w2` | 🟩 PASS | $0.097 | 43.4 s | 4.9 s | **48.3 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `arm64` | `split_w1` | 🟩 PASS | $0.152 | 70.8 s | 7.5 s | **78.3 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `arm64` | `split_w2` | 🟩 PASS | $0.122 | 61.5 s | 5.5 s | **67.0 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `x86_64` | `editor_w1` | 🟩 PASS | $0.094 | 13.9 s | 4.0 s | **17.9 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `x86_64` | `editor_w2` | 🟩 PASS | $0.071 | 34.3 s | 5.3 s | **39.6 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `x86_64` | `shared_w1` | 🟩 PASS | $0.062 | 28.3 s | 5.6 s | **33.9 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `x86_64` | `shared_w2` | 🟩 PASS | $0.101 | 41.3 s | 5.2 s | **46.5 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `x86_64` | `split_w1` | 🟩 PASS | $0.083 | 15.7 s | 3.3 s | **19.1 s** |
| `utf8_to_utf16` | `gpt-6.2-sol` | `x86_64` | `split_w2` | 🟩 PASS | $0.024 | 18.3 s | 3.9 s | **22.2 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `editor_w1` | 🟩 PASS | $1.605 | 102.5 s | 98.3 s | **200.8 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `editor_w2` | 🟩 PASS | $1.676 | 134.2 s | 290.1 s | **424.3 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `shared_w1` | 🟥 FAIL | $1.257 | 72.6 s | 872.0 s | **944.5 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `shared_w2` | 🟩 PASS | $1.021 | 99.2 s | 124.2 s | **223.4 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `split_w1` | 🟩 PASS | $1.669 | 90.8 s | 216.9 s | **307.8 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `split_w2` | 🟥 FAIL | $1.868 | 151.0 s | 611.9 s | **762.9 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `editor_w1` | 🟩 PASS | $1.532 | 89.4 s | 154.0 s | **243.4 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `editor_w2` | 🟩 PASS | $1.447 | 83.4 s | 85.6 s | **169.0 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `shared_w1` | 🟩 PASS | $2.726 | 142.4 s | 382.8 s | **525.2 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `shared_w2` | 🟥 FAIL | $6.108 | 244.9 s | 410.0 s | **655.0 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `split_w1` | 🟩 PASS | $1.777 | 101.4 s | 165.0 s | **266.4 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `split_w2` | 🟩 PASS | $2.913 | 130.5 s | 93.1 s | **223.6 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `editor_w1` | 🟥 FAIL | $0.715 | 226.6 s | 559.0 s | **785.5 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `editor_w2` | 🟩 PASS | $0.654 | 136.2 s | 570.2 s | **706.4 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `shared_w1` | 🟥 FAIL | $0.696 | 191.4 s | 684.9 s | **876.2 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `shared_w2` | 🟥 FAIL | $0.752 | 168.3 s | 555.6 s | **723.9 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `split_w1` | 🟥 FAIL | $0.728 | 172.3 s | 634.8 s | **807.2 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `split_w2` | 🟥 FAIL | $0.650 | 124.6 s | 656.0 s | **780.6 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `editor_w1` | 🟥 FAIL | $1.041 | 587.9 s | 120.7 s | **708.6 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `editor_w2` | 🟥 FAIL | $1.021 | 168.7 s | 604.5 s | **773.2 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `shared_w1` | 🟥 FAIL | $0.748 | 155.0 s | 581.6 s | **736.6 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `shared_w2` | 🟥 FAIL | $1.598 | 312.3 s | 391.8 s | **704.1 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `split_w1` | 🟥 FAIL | $1.112 | 256.2 s | 949.3 s | **1205.5 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `split_w2` | 🟥 FAIL | $1.533 | 315.6 s | 425.1 s | **740.7 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `editor_w1` | 🟩 PASS | $0.606 | 53.4 s | 25.6 s | **79.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `editor_w2` | 🟩 PASS | $0.679 | 59.6 s | 28.8 s | **88.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `shared_w1` | 🟩 PASS | $0.815 | 87.0 s | 60.0 s | **147.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `shared_w2` | 🟥 FAIL | $6.236 | 279.0 s | 437.6 s | **716.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `split_w1` | 🟩 PASS | $0.664 | 67.3 s | 25.0 s | **92.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `split_w2` | 🟩 PASS | $0.752 | 64.7 s | 33.6 s | **98.3 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `editor_w1` | 🟩 PASS | $1.042 | 69.0 s | 53.2 s | **122.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `editor_w2` | 🟥 FAIL | $6.570 | 224.2 s | 496.7 s | **720.9 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `shared_w1` | 🟩 PASS | $0.962 | 76.4 s | 37.0 s | **113.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `shared_w2` | 🟩 PASS | $0.966 | 68.3 s | 25.8 s | **94.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `split_w1` | 🟩 PASS | $0.869 | 65.8 s | 27.8 s | **93.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `split_w2` | 🟩 PASS | $8.335 | 335.2 s | 363.9 s | **699.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `editor_w1` | 🟩 PASS | $0.341 | 166.1 s | 30.2 s | **196.3 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `editor_w2` | 🟩 PASS | $0.434 | 146.0 s | 110.0 s | **256.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `shared_w1` | 🟩 PASS | $0.322 | 114.9 s | 55.6 s | **170.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `shared_w2` | 🟩 PASS | $0.234 | 100.2 s | 38.0 s | **138.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `split_w1` | 🟥 FAIL | $0.110 | 46.1 s | 105.3 s | **151.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `split_w2` | 🟩 PASS | $0.266 | 107.4 s | 74.0 s | **181.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `editor_w1` | 🟩 PASS | $0.465 | 104.9 s | 68.2 s | **173.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `editor_w2` | 🟩 PASS | $0.348 | 128.2 s | 21.2 s | **149.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `shared_w1` | 🟩 PASS | $0.902 | 167.3 s | 74.2 s | **241.6 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `shared_w2` | 🟩 PASS | $0.751 | 268.1 s | 39.9 s | **308.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `split_w1` | 🟩 PASS | $0.643 | 193.4 s | 35.3 s | **228.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `split_w2` | 🟩 PASS | $0.381 | 91.7 s | 27.7 s | **119.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `editor_w1` | 🟥 FAIL | $5.192 | 293.3 s | 426.8 s | **720.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `editor_w2` | 🟥 FAIL | $2.829 | 199.3 s | 542.3 s | **741.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `shared_w1` | 🟥 FAIL | $4.468 | 259.6 s | 471.8 s | **731.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `shared_w2` | 🟥 FAIL | $3.282 | 241.2 s | 529.0 s | **770.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `split_w1` | 🟥 FAIL | $5.683 | 253.0 s | 476.7 s | **729.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `split_w2` | 🟥 FAIL | $2.311 | 181.4 s | 543.6 s | **725.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `editor_w1` | 🟥 FAIL | $4.378 | 249.1 s | 487.0 s | **736.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `editor_w2` | 🟥 FAIL | $4.293 | 353.4 s | 367.8 s | **721.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `shared_w1` | 🟥 FAIL | $4.186 | 258.6 s | 464.9 s | **723.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `shared_w2` | 🟥 FAIL | $4.539 | 409.7 s | 315.4 s | **725.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `split_w1` | 🟥 FAIL | $5.622 | 261.6 s | 467.4 s | **728.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `split_w2` | 🟥 FAIL | $5.607 | 348.7 s | 377.9 s | **726.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `editor_w1` | 🟩 PASS | $0.824 | 284.8 s | 322.4 s | **607.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `editor_w2` | 🟥 FAIL | $1.100 | 335.3 s | 399.9 s | **735.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `shared_w1` | 🟥 FAIL | $1.337 | 420.4 s | 321.2 s | **741.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `shared_w2` | 🟥 FAIL | $1.589 | 424.8 s | 294.9 s | **719.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `split_w1` | 🟥 FAIL | $1.809 | 379.7 s | 342.0 s | **721.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `split_w2` | 🟥 FAIL | $1.206 | 339.6 s | 390.6 s | **730.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `editor_w1` | 🟥 FAIL | $1.862 | 377.6 s | 343.1 s | **720.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `editor_w2` | 🟥 FAIL | $1.441 | 400.6 s | 324.8 s | **725.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `shared_w1` | 🟥 FAIL | $0.538 | 202.2 s | 180.1 s | **382.3 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `shared_w2` | 🟥 FAIL | $0.528 | 181.4 s | 101.3 s | **282.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `split_w1` | 🟥 FAIL | $1.791 | 417.5 s | 303.7 s | **721.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `split_w2` | 🟥 FAIL | $1.397 | 326.0 s | 399.7 s | **725.8 s** |

</details>

<details>
<summary>All 115 required decisions and the additional private verifier finding</summary>

The original dossier grouped all 696 rounds without a technical pass into 346 signatures. Its 107 required groups cover 457 rounds, including all 38 final failures with a recorded failed round. The other two misses ended in a late success and a voluntary stop without a submission. The remaining 239 signatures occurred once, earlier in a session. The ledger also required eight unusually long sessions.

Of its 115 items, 22 identify a landed change, 85 describe limits of particular attempts and eight give reasons for retaining existing limits or rules. A fixed diagnostic is not a solved task. `model_limit` means the available program and evidence did not finish, not a judgment about what a model could ever do. In the straggler rows the count is the session's number of rounds. The corrected extractor requires a 116th item for the private `tree` disagreement and gives the provider group a meaningful diagnostic instead of an empty one. Both ledgers pass with zero pending items. The Rust repair above closes the additional item.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:api_error_1110d0fb` | `api_error` | 3 (3) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Three provider refusals, not Ode stops. Preserve the assigned losses. Record the provider category and elapsed request time even when usage is absent. No retry for credit. |
| `cluster:place_error_7dabea84` | `place_error` | 10 (2) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Report the operand, width and fate of the local range. In the two four-stream examples the join lost the ranges because their arguments exceeded its scope. Other calls established cells but no index. |
| `cluster:arith_need_entail_f5ab2946` | `arith_need_entail` | 9 (2) | `deferred` | All nine subtractions stopped at the search limit. A limb from a call is not its defining equation in arithmetic. Neither the sampled same-use comparison nor the limit proves that an extra subtraction rule would help. |
| `cluster:arith_need_below_c2c487ba` | `arith_need_below` | 7 (2) | `deferred` | Seven limits in product helpers sampled a bit test during an output proof. The bit range permits both cases. Covering both within this obligation needs explicit evidence, not a larger default budget. |
| `cluster:arith_need_below_00c1e520` | `arith_need_below` | 3 (2) | `deferred` | The ladder invariant still needs one step for each possible bit. A proof split at return cannot split an invariant. Moving that operation across a loop boundary requires a scope and soundness design. |
| `cluster:place_error_55be0590` | `place_error` | 22 (1) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Separate an absent value from a lost index, an indirect list definition and an element-width mismatch. Factoring computed private elements gets past the 512-offset read in the first example. |
| `cluster:arith_need_below_f836c874` | `arith_need_below` | 17 (1) | `model_limit` | The weight format depends on the high bit. A byte bound allows both encodings. A return on the length alone need not settle that choice. |
| `cluster:arith_need_compare_f35dcd35` | `arith_need_compare` | 16 (1) | `model_limit` | This signature groups distinct comparisons with zero. For example, a bit offset modulo eight can be zero or positive. The table builders need their own case evidence. |
| `cluster:arith_need_below_2be754ab` | `arith_need_below` | 12 (1) | `model_limit` | A weight-format comparison occurred during bounded search on several paths. It is not evidence of a missing high-bit test on every one of them. |
| `cluster:arith_need_below_ea8a3179` | `arith_need_below` | 9 (1) | `model_limit` | A product loop must relate the selected addend and the next scalar bit to its recurrence. The bit bound alone cannot establish the update. |
| `cluster:arith_need_compare_f2472e76` | `arith_need_compare` | 7 (1) | `model_limit` | The sampled little-endian two-byte value can be zero. These are search limits on rejection paths, not seven concrete bad headers. |
| `cluster:arith_need_below_be9ecbfd` | `arith_need_below` | 5 (1) | `model_limit` | The stripe call samples a length boundary while opening a lane calculation. A bound on the payload length is not automatically a bound on its input slice. |
| `cluster:arith_need_compare_5fc6c587` | `arith_need_compare` | 5 (1) | `model_limit` | Search reached a selector comparison inside the ladder recurrence. The loop must maintain all projections together; a proof of one projection does not settle the rest. |
| `cluster:arith_need_below_1c9e2d5b` | `arith_need_below` | 4 (1) | `model_limit` | The byte-prefix proof sampled the boundary between two weight formats. It did not finish the output step. No conclusion about validity follows from this limit. |
| `cluster:call_contract_args_6970dbe8` | `call_contract_args` | 4 (1) | `model_limit` | The read-only call path could not associate a whole buffer with its input. A local buffer of equal size does not establish the required argument identity. |
| `cluster:arith_need_below_0ea746cc` | `arith_need_below` | 3 (1) | `model_limit` | These step calls need a proof for the short-slice case or evidence excluding it. Reusing a prior lane value does not by itself settle the comparison. |
| `cluster:arith_need_entail_e0c0c3ff` | `arith_need_entail` | 3 (1) | `model_limit` | Four-stream calls sampled the lower bound of six. The caller needs that precondition on the path making the call. Search exhaustion alone is not evidence of a bad argument. |
| `cluster:arith_need_below_dd481f93` | `arith_need_below` | 2 (1) | `model_limit` | The prefix proof sampled whether a decoded size fits 512 bytes. A limit on the encoded input is distinct from a limit on the result. |
| `cluster:arith_need_compare_5123b5c3` | `arith_need_compare` | 2 (1) | `model_limit` | At the stream status write, the model still distinguishes the cases below, at and above four. No case follows from a nonnegative length alone. |
| `cluster:arith_need_compare_ac93a8df` | `arith_need_compare` | 2 (1) | `model_limit` | Two X25519 output checks reached a comparison with one at a limit. The position in the proof differs; the shared sample is not a root cause. |
| `cluster:prover_fact_cap_2ecbab98` | `prover_fact_cap` | 2 (1) | `deferred` | The four-stream implementation reached 1,701 facts against the 1,600 producer allowance. Raising the allowance changes search for every function; this is not a verifier rejection of the contract. |
| `cluster:spec_need_open_1c96262a` | `spec_need_open` | 2 (1) | `model_limit` | The first output byte still required a link to the field calculation. In one session the next draft isolated four word equations in compute and delivered. The other stopped here. |
| `cluster:arith_need_below_5c43ada6` | `arith_need_below` | 1 (1) | `model_limit` | The intermediate value can reach 15 while the Huffman table accepts at most 11. The early rejection path needs the corresponding case in the model. |
| `cluster:arith_need_below_9d33f347` | `arith_need_below` | 1 (1) | `model_limit` | At the first join, the weight count may be zero or positive. The incoming facts do not identify which case supplies the result. |
| `cluster:arith_need_below_9e674b3f` | `arith_need_below` | 1 (1) | `model_limit` | The sampled output index may lie on either side of the decoded length. The solver stopped during the whole-output proof, not at a native test. |
| `cluster:arith_need_compare_813b1a4a` | `arith_need_compare` | 1 (1) | `model_limit` | The last segment uses the remainder after three rounded pieces. This comparison against zero is part of establishing the merge, not a proof that the segment is empty. |
| `cluster:arith_need_entail_20810a02` | `arith_need_entail` | 1 (1) | `model_limit` | The candidate pads the table from byte 52 to 64. Search sampled the equality needed between computed and promised output bytes. Matching bounds do not prove equality. |
| `cluster:arith_need_entail_a37f12e5` | `arith_need_entail` | 1 (1) | `model_limit` | At the stream merge, nonnegative byte bounds cannot show that the two-byte sum is at most zero. A zero result requires both bytes to be zero. |
| `cluster:reg_alloc_no_free_reg_c9057ec3` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Ten eligible call-preserved registers were occupied. Retain explicit storage choices; a silent spill could change the stack contract. |
| `cluster:repeat_submission_349aefb9` | `repeat_submission` | 1 (1) | `model_limit` | Same whole source and operation. The harness identified the previous report and ran no new proof. Count the reply, not another proof attempt. |
| `cluster:spec_need_open_49bf400c` | `spec_need_open` | 1 (1) | `model_limit` | Opening a recursive ladder equation at the back edge reached the limit. The displayed equation does not establish a need to change recursion or raise depth. |
| `cluster:trace_refusal_16843699` | `trace_refusal` | 1 (1) | `model_limit` | The branch depends on r and the current contract does not permit that dependency in the trace. Keep the rejection. |
| `cluster:arith_need_below_948ab16d` | `arith_need_below` | 38 (0) | `model_limit` | These 38 search samples come from hash and stripes. The model distinguishes short slices in its byte reconstruction. They do not establish 38 bad lane addresses or 38 missing preconditions. |
| `cluster:call_contract_args_0702bd22` | `call_contract_args` | 24 (0) | `model_limit` | The call could not bind a readable region. For example, the two local inputs to plus lacked the next four-byte word at offset four. Extent, content and separation are separate obligations. |
| `cluster:call_contract_args_086ab746` | `call_contract_args` | 11 (0) | `model_limit` | At the output call the reader could not form all the arguments of the stated list. Naming a forwarding list is distinct from establishing an indexed range for a later read. |
| `cluster:arith_need_below_fa51dccd` | `arith_need_below` | 9 (0) | `model_limit` | The raw-output proof still needs the length case in the model when extending the prefix. A loop bound on the destination does not decide a test on the source. |
| `cluster:arith_need_below_70d2fc6e` | `arith_need_below` | 8 (0) | `model_limit` | The two-lane step asks about the eight-byte threshold before the first lane. The contract must support that lane on every admissible input. |
| `cluster:arith_need_below_8222fa6c` | `arith_need_below` | 8 (0) | `model_limit` | The short-input test appears while extending the output prefix. The contract has to account for the choice even when the code just copies a byte. |
| `cluster:arith_need_below_fca8ad74` | `arith_need_below` | 8 (0) | `model_limit` | The update helper covers short and long inputs. The proof could not settle the threshold on these paths. |
| `cluster:arith_need_below_192a273a` | `arith_need_below` | 7 (0) | `model_limit` | Knowing a header width is between zero and eight does not say whether the optional field exists. The corresponding output bytes still need a proof. |
| `cluster:arith_need_compare_8df5144f` | `arith_need_compare` | 7 (0) | `model_limit` | A comparison with zero arose while establishing tree or stream output. A return flag alone does not establish all bytes of the output. |
| `cluster:arith_need_below_0afbf494` | `arith_need_below` | 6 (0) | `model_limit` | An arriving stream path still had to establish a fact depending on whether the weight count is positive. Agreement of register layouts is not that fact. |
| `cluster:arith_need_below_38f7c39a` | `arith_need_below` | 5 (0) | `model_limit` | The format tag ranges from zero to three; deciding which side of one it lies on needs the header case on the return path. |
| `cluster:arith_need_compare_0c92a1f0` | `arith_need_compare` | 5 (0) | `model_limit` | At the prefix step the model compares a byte to 255. Zero filling the destination alone does not show that the model also yields zero. |
| `cluster:arith_need_compare_39f5abec` | `arith_need_compare` | 5 (0) | `model_limit` | The four-stream output equation depends on a comparison with two. The caller must link its rounded segment size and success case to the expected list. |
| `cluster:arith_need_compare_70d21e3b` | `arith_need_compare` | 5 (0) | `model_limit` | The format test with two remains in the header model on a rejection return. The position check does not establish that relation. |
| `cluster:reg_alloc_no_free_reg_536a7070` | `reg_alloc_no_free_reg` | 5 (0) | `model_limit` | The stream loop needs an additional live counter across calls on ARM64. The allocation report names the occupied registers; storage remains explicit. |
| `cluster:word_vector_rule_50b55158` | `word_vector_rule` | 5 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Replace the blanket claim that a loop forgot all words with the narrower statement that this access needs known 32-bit words. The verifier still checks the actual width and offset. |
| `cluster:arith_need_below_5fb3f0eb` | `arith_need_below` | 4 (0) | `model_limit` | Product helper output checks sampled a positive limit test. The loop needs a relation for the chosen number of steps, including zero when allowed. |
| `cluster:arith_need_below_ee0783dd` | `arith_need_below` | 4 (0) | `model_limit` | A length return depends on the four-byte header comparison. A byte range is not a comparison of the assembled value with the file signature. |
| `cluster:arith_need_compare_7b91e298` | `arith_need_compare` | 4 (0) | `model_limit` | The 520-byte table includes status at 512. A data-prefix proof also needs the distinct status and padding cases. |
| `cluster:arith_need_compare_86640e72` | `arith_need_compare` | 4 (0) | `model_limit` | The reduction stores one of two possible values. The case selected by the carry must agree with the model for the corresponding output element. |
| `cluster:prover_fact_cap_8e0a661d` | `prover_fact_cap` | 4 (0) | `deferred` | These drafts reached 1,611 facts in a four-stream path. The cap controls discovery work. Additional proof-state retention needs evidence that its replay cost is justified. |
| `cluster:reg_alloc_no_free_reg_5b6da17c` | `reg_alloc_no_free_reg` | 4 (0) | `model_limit` | The rank construction needs a counter live with six occupied x86-64 registers. The compiler cannot pick which value the author wants in memory. |
| `cluster:reg_alloc_no_free_reg_bbf4db39` | `reg_alloc_no_free_reg` | 4 (0) | `model_limit` | The same allocation limit arose in different kernels. The name of the counter is incidental; six eligible registers were occupied. |
| `cluster:arith_need_below_516e6084` | `arith_need_below` | 3 (0) | `model_limit` | The lower endpoint five is possible. Returning on a zero count does not settle which header length the definition uses. |
| `cluster:arith_need_below_cc3d7788` | `arith_need_below` | 3 (0) | `model_limit` | The product output proof sampled the case of a zero iteration count. This is a limit, not a claim that the loop ran zero times. |
| `cluster:arith_need_compare_0cb6c150` | `arith_need_compare` | 3 (0) | `model_limit` | A search limit sampled equality with the largest byte in a weight loop. Retain the limit and distinguish it from a definite proof request. |
| `cluster:arith_need_compare_617c945d` | `arith_need_compare` | 3 (0) | `model_limit` | The header packs four bytes. Search sampled its comparison with zero. This does not diagnose a faulty byte load. |
| `cluster:arith_need_compare_dc42fb66` | `arith_need_compare` | 3 (0) | `model_limit` | The rank lookup still needed the ordering between its limit and the current value. Knowing both fit their types does not order them. |
| `cluster:arith_need_entail_8def54df` | `arith_need_entail` | 3 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Label the return ceiling separately from the result equation. A nine-bit value can reach 511; the contract needs at most 257. |
| `cluster:arith_need_entail_a184db63` | `arith_need_entail` | 3 (0) | `model_limit` | The call requires a decoded size of at least six. A size between zero and 512 is not enough to make the four-way split. |
| `cluster:arith_need_entail_e19621f1` | `arith_need_entail` | 3 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Keep the output run and its active prefix as context, separate from the address obligation on the input. The calculation must stay in range before the byte is read. |
| `cluster:compile_or_parse_error_a57b3e85` | `compile_or_parse_error` | 3 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Explain the convention chosen for the declaration. The slice consumes two slots, taking these calls to 13 against 12 private slots. No extra argument registers were assumed. |
| `cluster:spec_need_open_5da42a1c` | `spec_need_open` | 3 (0) | `model_limit` | The third output element of the tree still needs an equation. The selected step is a sample from a search limit, not a counterexample. |
| `cluster:trace_refusal_bb23f321` | `trace_refusal` | 3 (0) | `model_limit` | The branch depends on s. The contract must permit this dependency; the compiler may not grant it implicitly. |
| `cluster:trace_refusal_fcf8efdf` | `trace_refusal` | 3 (0) | `model_limit` | The branch on w lacks the required trace permission. A functional equation does not grant permission to branch on its result. |
| `cluster:arith_need_below_1acd4eda` | `arith_need_below` | 2 (0) | `model_limit` | The field proof sampled a multi-byte threshold in the header. Aggregate byte bounds do not fix the header case. |
| `cluster:arith_need_below_1e2306b4` | `arith_need_below` | 2 (0) | `model_limit` | A prefix step reached the distinction between short and longer inputs. The model must yield the stored value on each permitted length. |
| `cluster:arith_need_below_2c07c5a1` | `arith_need_below` | 2 (0) | `model_limit` | The header join requires the selected field to agree across arrivals. It still depends on the assembled byte comparison. |
| `cluster:arith_need_below_36fbee5a` | `arith_need_below` | 2 (0) | `model_limit` | The table prefix still distinguishes zero and nonzero weights. A fixed capacity of 2,048 entries does not establish the contents. |
| `cluster:arith_need_below_4a05fc2c` | `arith_need_below` | 2 (0) | `model_limit` | The proof for the 13-entry limit table depends on whether the current bound exceeds one. The width of a stored element does not settle that case. |
| `cluster:arith_need_below_5e7b82a8` | `arith_need_below` | 2 (0) | `model_limit` | A four-byte UTF-8 read needs room for all four bytes. Both attempts later delivered; the entry still had to cover the short input case. |
| `cluster:arith_need_below_79ec5d32` | `arith_need_below` | 2 (0) | `model_limit` | The output and length models both depend on the weight encoding. A check for excessive result length alone does not decide the encoding. |
| `cluster:arith_need_below_7af75b30` | `arith_need_below` | 2 (0) | `model_limit` | The stream recurrence needs a relation at the next step that covers the initial case. A bound on the loop index is not a proof of that relation. |
| `cluster:arith_need_below_7eb621c5` | `arith_need_below` | 2 (0) | `model_limit` | At entry the prefix is empty, but the scalar assumption still depends on the input length case. The loop guard has not supplied a body fact. |
| `cluster:arith_need_below_bf512000` | `arith_need_below` | 2 (0) | `model_limit` | The selected byte may be inside the result or in the padding. These searches hit a limit during the output step. |
| `cluster:arith_need_below_d0fec050` | `arith_need_below` | 2 (0) | `model_limit` | The possible weight count includes values on both sides of three. The scan needs the relevant case, not just a nonzero count. |
| `cluster:arith_need_below_d6cd2340` | `arith_need_below` | 2 (0) | `model_limit` | The sorted-symbol suffix depends on the weight count. The proof must also account for the preceding 52 bytes of the same output. |
| `cluster:arith_need_below_f2286ccc` | `arith_need_below` | 2 (0) | `model_limit` | The search sample concerns a threshold of three in the weight model. The observed high-bit guard alone does not identify a missing fact. |
| `cluster:arith_need_compare_1f5647c4` | `arith_need_compare` | 2 (0) | `model_limit` | In the final carry step the model tests equality to one. The conditional stores need agreement with that case, not just a bound on each selected word. |
| `cluster:arith_need_compare_79287bc1` | `arith_need_compare` | 2 (0) | `model_limit` | The second arrival must establish the same scalar merge fact. The two control paths reaching a common instruction do not prove equality of their flag values. |
| `cluster:arith_need_compare_94c17abb` | `arith_need_compare` | 2 (0) | `model_limit` | Padding the table after the thirteenth entry still depends on the case for m. A constant capacity does not decide that case. |
| `cluster:arith_need_compare_f819fdef` | `arith_need_compare` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — A byte-prefix comparison is a proof request. The secondary report now prints an identical explanation only once, keeping the individual source sites. |
| `cluster:arith_need_entail_2a6c8618` | `arith_need_entail` | 2 (0) | `model_limit` | The last segment consumes the size left after three rounded pieces. Nonnegativity needs a relation to the original length, not just a separate bound on each value. |
| `cluster:arith_need_entail_4ce17063` | `arith_need_entail` | 2 (0) | `model_limit` | The limit sample compares two bits. Their ranges establish neither their order nor that both bit extraction formulas give the same bit. |
| `cluster:arith_need_entail_50aefe1f` | `arith_need_entail` | 2 (0) | `model_limit` | The path using source byte three needs at least four bytes. Selecting the header format alone does not establish that the bytes are present. |
| `cluster:arith_need_entail_60a21c9b` | `arith_need_entail` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Identify the writable run by name when the output is unique. That prefix appears as context. It is not evidence for the separate no-overflow check on this sum. |
| `cluster:arith_need_entail_cde4a0d1` | `arith_need_entail` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Keep the named output prefix distinct from the sampled address addition. The sample at a limit need not identify the reason search took so long. |
| `cluster:arith_need_entail_e470532b` | `arith_need_entail` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — The sampled bound does not prove the table offset wrong. Separate the active prefix from the load and do not attribute a missing invariant from the instruction alone. |
| `cluster:arith_need_entail_e4d201aa` | `arith_need_entail` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Print the output run separately from the exact addition on the input address. A bound on the source index and a write boundary answer different questions. |
| `cluster:arith_need_entail_e93b4a83` | `arith_need_entail` | 2 (0) | `model_limit` | The input pointer plus p must fit before reading the header byte. The size of the destination does not imply this address bound. |
| `cluster:arith_need_entail_ebad1b1f` | `arith_need_entail` | 2 (0) | `model_limit` | These exact additions require a bound on the sum. The product and header sites share a normalized row but do not use the same operands. |
| `cluster:arith_need_entail_fa7d4bb9` | `arith_need_entail` | 2 (0) | `model_limit` | The parser must bound n before adding twelve bytes of framing. A later length test cannot justify an earlier exact addition. |
| `cluster:arith_need_entail_faf1c942` | `arith_need_entail` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Replay names the output bound at byte eight, width eight, strictly below six. This is not a scalar result equality at return. |
| `cluster:call_write_contract_b8a66564` | `call_write_contract` | 2 (0) | `deferred` | A 52-byte local result ends halfway through an eight-byte frame cell. Accepting that write needs a memory rule with preservation of the neighboring bytes and both soundness and parity work. |
| `cluster:compile_or_parse_error_8dffdc6c` | `compile_or_parse_error` | 2 (0) | `model_limit` | The form for an invariant is a conjunction of supported facts. These comparisons use disequality. Do not assume that bl is a bit from this test alone. |
| `cluster:compile_or_parse_error_f6aca993` | `compile_or_parse_error` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Keep the explicit call before the store. The Quickstart places the binding and the store on separate lines. The compiler may not choose their order. |
| `cluster:other_efe4b883` | `other` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — The two find_model reports now identify a condition that did not produce a truth value. Sequence equality is not a scalar comparison. Classify this separately from arithmetic case selection. |
| `cluster:reg_alloc_no_free_reg_ec93e7fb` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | The four-stream path holds ten call-preserved registers on ARM64. The compiler reports the live competitors. Only the cOder may choose additional stack storage. |
| `cluster:repeat_submission_145e186f` | `repeat_submission` | 2 (0) | `model_limit` | These reports recall the previous local input error on the same source. They spent reply time but performed no extra pack or proof search. |
| `cluster:repeat_submission_48afd49e` | `repeat_submission` | 2 (0) | `model_limit` | Both reports recall the same reduction comparison within their sessions. They are charged replies, not additional proof attempts. |
| `cluster:spec_fact_form_ca6c0952` | `spec_fact_form` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Keep the exact invariant and clause from replay. The earlier hint cited a different clause in the adjacent loop. Remove the second, speculative lookup and state the equality rule once. |
| `cluster:trace_refusal_9c3b083e` | `trace_refusal` | 2 (0) | `model_limit` | The branch depends on n. A name in a scalar equation is not permission for that value to affect the trace. |
| `cluster:trace_refusal_ac0e8e74` | `trace_refusal` | 2 (0) | `model_limit` | At decode_stream the caller still has to establish the callee’s trace dependencies and frame effects. A correct output on a test does not supply these permissions. |
| `cluster:other_5bc01697` | `other` | 1 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Replay identifies offset 40, width eight: fold needs a result below two but the range from carry records only below five. This is a field obligation, not a scalar return equation. |
| `cluster:other_67be452c` | `other` | 1 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Lower pure let bindings in nested branches, with lexical scope. The saved piece now gets past that return; the next stop is a search limit in four. No delivery credit. |
| `straggler:x25519__gpt-6.2-sol__x86_64__split_w1` | `meta_speedup` | 5 (0) | `deferred` | The 511.30 s fifth submission ended at a ladder invariant limit. Sharing can reuse completed dependencies, not a failed invariant search. A proof split at this site requires a separate soundness argument. |
| `straggler:x25519__gpt-6.2-astra__arm64__shared_w1` | `meta_speedup` | 2 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — The private and complete ladder had matching inputs apart from parameter spelling. Normalize local binders by position and replay evidence. The full history now reuses 28 of 30 records at the last pack, but the delivery stays late. |
| `straggler:x25519__gpt-6.2-sol__arm64__shared_w1` | `meta_speedup` | 3 (0) | `model_limit` | The third submission completed the ladder stage but stopped at output byte zero. A long producer run is not a proof of the final projection. A separate editor session established four word equations at a helper boundary. |
| `straggler:x25519__gpt-6.2-sol__arm64__split_w1` | `meta_speedup` | 3 (0) | `deferred` | The last two packs and one helper call each searched mulrun for 6,300 queries. That search produced no reusable proof. Treating a limit as a definite negative result would suppress further evidence. |
| `straggler:x25519__gpt-6.2-sol__arm64__editor_w1` | `meta_speedup` | 12 (0) | `model_limit` | The product proof sampled a bit comparison at the last of five search limits in this session. There is no extra helper facility to charge here: this was an editor assignment. |
| `straggler:x25519__gpt-6.2-sol__arm64__split_w2` | `meta_speedup` | 1 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — The earlier local proof of ladder_part and the whole build used separate caches by design. The repaired shared policy can reuse that work in replay. The final output proof still stops. |
| `straggler:x25519__gpt-6.2-sol__x86_64__editor_w2` | `meta_speedup` | 17 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — After renaming the formal c to bit, choose_fe and mux have the same contract and instructions. Reuse now saves 39 primary queries even within submissions. The separate subtraction search still reaches its limit. |
| `straggler:zstd_huffman_literals__gpt-6.2-astra__arm64__shared_w2` | `meta_speedup` | 10 (0) | `fixed` | `3b4e57c0acb2bda95d97dd82ff26014a228f84e6` — Both cache policies reproduced the local tree disagreement. Resolve list values from the tail after evaluating items in source order. Both readers now accept the same proof. Subsequent whole submissions still reached arithmetic limits. |

</details>
