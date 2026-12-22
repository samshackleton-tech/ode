# Every allowed pair has a machine entry

A proof about **every call that meets a contract** can hold when no call can meet it. For this reducer we can now rule that out. [Theorem `Reduction.exact_domain`](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) constructs a model world for the actual instructions. It identifies precisely which inputs can enter the function there, and what a call returns.

Let `x` be the integer in five 51-bit limbs and `z` the sixth 64-bit word. The rows count distinct pairs of values, not arrangements of memory. The [two contracts](results-sixth-word.md) specify the same answer.

| Contract | Exact range of `x` | Exact range of `z` | Pairs |
|---|---|---|---:|
| Original | `0 ≤ x < 2^255` | `0 ≤ z < 8` | `2^258` |
| Wider | `0 ≤ x < 2^255` | `0 ≤ z < 2^64` | `2^319` |

These counts come from a proof, not enumeration. Each permitted pair has an entry. Conversely, every entry meeting the conditions represents a pair in the indicated range. From **every** such entry the program accesses only what the original permissions allow. It returns with the original postcondition and with `x % (2^255 − 19)` in the 32 output bytes, little-endian.

## How to build an entry

Write `B = 2^51`. Store the following six words, little-endian, starting at byte address 512:

```text
x % B,  (x / B) % B,  (x / B²) % B,  (x / B³) % B,  x / B⁴,  z
```

Division rounds down. The last digit of `x` needs no mask because `x < B⁵`. The proof recovers all six values with the model’s own `load` and shows that the first five reconstruct `x` exactly.

Point the output argument at 1024. Put the stack pointer at 2040 on x86-64, with return address 3072 in the next eight bytes. On AArch64 put the stack pointer at 2048 and the same return address in `x30`. Both arrangements leave room for the 256-byte frame.

Place the two helpers and the export at 4096, 8192 and 12288, respectively. Check that each instruction fits in its region. Look up each function by name and prove the code there is the code in the job. Start at the export. These are addresses in the model, not instructions for a loader.

`Reduction.supply` proves that the constructed state meets the actual preconditions, including alignment, separation and all field bounds. No byte the function may write lies in the code. These jobs have no separate read-only data pieces. For the converse we use the entry bounds and the width of an eight-byte load. The [return theorem](results-reduction-bytes.md) supplies the execution guarantee for the same program.

## An accepted proof with no possible entry

We changed **only copies of the decoded statements**. In the statement reader’s notation `linpre k` with no terms requires `0 ≤ k`. Each row compares three questions. Do both verifiers accept the original proof records? Does the argument from the output promise to the number still apply? Can any input meet the preconditions?

| Change | Machine proof | Byte argument applies | Domain |
|---|---|---|---|
| Reverse the field bounds | 12 shown | 12 yes | Same |
| Add `linpre 0` | 12 shown | 12 yes | Same |
| Add `linpre -1` | 12 shown | 12 yes | Empty |

The last row is **not a verifier error**. Any invocation would have to establish `0 ≤ −1`. `Reduction.no_entry` proves there is no such state for the selected function, in any placement. This is stronger than saying our particular constructor failed. A failed application test alone says nothing about whether some other construction exists.

## Scope and checks

The [registered test](prereg-reduction-entry.md) covered eight objects: two targets, two orders of the calls and two export contracts. The original export admits two choices of helper contract, giving twelve successful object and certificate pairs. Both verifiers checked the complete objects against the independently expected IDs. Exactly one domain matched each job. Selecting a helper or an absent name failed in all 24 trials. A second run reproduced the complete comparison, including every statement, object and proof.

The Lean implication uses `verdictAll` and the explicit `admits` test on the same job. That test includes the earlier byte conditions and sufficient conditions for this placement and calling convention. Bob still relies on the readers and the execution of the tools to connect the files to those premises. The mathematical proof uses only standard Lean axioms. No production theorem or verifier changed.

Nine isolated changes broke the intended parts of the proof: a digit, a word address, overlap of output and code, each return convention, substitution of empty code, each sixth-word limit and replacing the impossible premise with a true one. Run the [sixth-word driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/sixth_word.py) with the [same inputs](results-sixth-word.md). This study concerns the separate reducer and the machine model, not a physical link, a timing measurement or the full X25519 program.
