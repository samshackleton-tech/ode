# The same proof, different instruction addresses

Take the [two layouts](results-one-program.md) of the x86-64 reducer. The decoded statement and the entire certificate match byte for byte. The first instruction fetch does not. At the model addresses used here, one execution starts at 4512, the other at 4384.

**At fixed positions one trace serves every input. Across positions, even the same proof and statement do not determine that trace.** The verifier’s theorem takes a world of programs as well as a job. Those worlds differ.

## What moved

The separate layout contains two packing bodies. The shared layout places the two names on one complete range. The fold and first pack retain their addresses. The second pack and the export move down together. To compare the lists we translated only the fetches in those two ranges, by the differences in symbol offsets. We kept every memory event in place.

Each row gives counts per execution. Both call orders and both output addresses gave the same counts. A memory event records an address and a size, not the value at that address.

| Target | Fetches | Fetches that moved | Shift in bytes | Memory events | Memory events that moved |
|---|---:|---:|---:|---:|---:|
| x86-64 | 141 | 78 | 128 | 59 | 0 |
| AArch64 | 153 | 79 | 144 | 50 | 0 |

On x86-64 the second pack contributes 28 fetches and the export 50. On AArch64 the counts are 33 and 46. After the translation **every event matched in order**. For example, a call can save a different return address at the same stack location. The trace records the location, not the address saved there.

These comparisons fix the order of the calls. [Exchanging the calls](results-reduction-trace.md) or [moving the output](results-next-byte.md) asks a different question and can move data accesses.

## Why a single observation suffices

[Theorem `Reduction.uniform_at`](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) uses the actual relative code positions. Fix the input, output, stack, return and data addresses and the initial trace as in the entry construction. Do not fix the input bytes, other memory, scratch registers, flags or the free choices of the machine.

1. The entry theorem gives a state for every number below `2^255`. From each permitted entry the program has a returning execution. Neither conclusion assumes the observer finishes within a budget.
2. Take any returning execution from the constructed state for any one of those numbers. At the same placement, the export’s `trace nothing` policy gives the entry agreement that `verify_all_trace` needs. Every returning plain execution from any admitted state at that site has the reference trace. Each also has the original postcondition and its own numerical remainder, not necessarily the same answer.
3. `witness_at` connects the successful model observation to the universal claim: a successful `sample` carries a derivation of that execution. We used input one to give the actual list at each site. A sample alone would not establish the claim.

We tested two output addresses, 1024 and 552. The theorem applies to all 151 choices in the construction, one placement at a time. It does not equate different sites.

## What the controls tell us

For each of the [eight pinned jobs](prereg-placed-traces.md) we ran five samples at each output position. We used input one twice, with different machine choices, then zero, the modulus and the maximum input. The answers were 1, 1, 0, 0 and 18. The sixteen reference lists matched the previous observations exactly. All sixteen lists were distinct. In a separate comparison we reconstructed every fetch address from the decoded instructions, expanding each call at its site.

We let the input bytes show in the trace in eight **copies of the statements**. Both ordinary verifiers still accepted the original proof records. The input domain, numerical results and all 80 observations matched those of the actual jobs. But `same_number` proves that entry agreement under this policy requires the two numbers to be equal. The comparison on zero and one no longer follows from this policy. Identical samples do not restore that argument.

Weakening an address equality or changing the reference execution broke the Lean proof. In each layout comparison, exchanging two memory events kept the histogram but failed the list comparison. A version comparing just counts missed that change. The existing 48-byte comparisons still reproduced their results.

## Reproduction and scope

Run `python3 paper/EXPERIMENTS/five_words.py place TWO_ENTRIES_BUILD`. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/five_words.py) uses both ordinary verifiers with the supplied certificates, rechecks the model positions, retains the impossible-entry controls and verifies the previous event digest. The observations use a 512-fetch allowance. The proof and controls add no production rule.

The universal claim concerns the model. Applying it to these files also relies on decoding, reading the inputs, running the tools and matching the reported positions. The comparison of particular lists is a computation, not a general theorem about relocating code. It makes no physical timing claim.
