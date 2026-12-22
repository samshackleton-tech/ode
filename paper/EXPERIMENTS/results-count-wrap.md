# A proof of the wrong addition

Here is a short routine that fails Bob's [chunk-count contract](results-count-client.md). It gets the empty message right. It takes the same instruction path for every length. It gives the wrong answer on exactly 1,023 inputs.

```ode
extern "C" fn round(n: u64) -> u64
    ensures result == (if n == 0 { 1 } else { (n + 1023) >> 10 })
    stack(16)
{
    let sum: u64 = n +% 1023
    let units: u64 = sum >> 10
    let one: u64 = 1
    return select(n == 0, one, units)
}
```

The contract says `+`. The body says `+%`. Take `n = 2^64 − 1023`. The sum in the contract is `2^64`; the sum in the register is zero. Bob needs `2^54` chunks. The machine returns zero.

A failed proof would not establish that. It might mean just that the producer chose a poor argument. So we obtained a successful proof of what these very instructions do.

## Three claims, one instruction sequence

For each unit size `d` and target, the [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/count_wrap.py) compares every instruction byte across three objects. The claim and its identifying symbol vary. The body does not. Here is what each variant asks and what the two ordinary verifiers establish.

| Input lengths | Addition in the contract | Result of verification |
|---|---|---|
| All 64-bit words | `+%` | `shown` for the wrapping calculation |
| `n < 2^64 − d + 1` | `+` | `shown` for the mathematical count on this range |
| All 64-bit words | `+` | Neither proof establishes this claim |

The first proof has one extra record, `t wrap`, compared with the second after their headers. We tried both sets of deductions against all three claims. Only the first two matching pairs passed. The first two contract identifiers also differ from Bob's. A recipient who checks the expected identifier rejects either substitution before running a verifier.

The third object carries **the identifier Bob chose**. We gave it the deductions for the wrapping calculation, addressed to that symbol. Lean asks for an inequality; Rust says the proof ended early. Neither message answers the question: would a better proof work?

## Why no proof can work

[CountWrap.classify](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountWrap.lean) compares the decoded functions, not merely the proposed answers. The first and third functions match in code, bindings, proof items and every other field except name and contract. For a single function with no earlier or recursive premise, [renaming](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountWrap.lean) preserves the successful verdict **for the original promise**. This lets us use the first proof to reason about the third program in its own placement. It does not turn a proof of one result into a proof of another.

The [arithmetic result](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeCount.lean) now applies to actual returns. Let `M = 2^64`. For every word length there is a legal entry and an execution in the chosen family. Every execution from that entry gives the right count up through `M − d`. All the remaining lengths give zero instead of `M/d`.

There are three consequences.

1. **The boundary is exact.** For an input range `0 ≤ n < m`, the code meets the mathematical result and trace obligations exactly when `m ≤ M − d + 1`. The proof for smaller ranges covers all admitted machine states. The converse needs just one legal execution at the first failing length.
2. **The trace promise still holds on the full range.** The argument for the instruction and memory addresses survives the change of result expression. A correct trace does not imply a correct answer.
3. **Different deductions cannot repair these instructions.** Any complete Lean verdict for Bob's claim would, by [verifier soundness](../../proof-core/SoundTop.lean), imply the correct answer on that legal execution. This contradicts the actual return. The exclusion covers any proof sections, annotations, helper selection and verification order in the same linked world, at the same name, with no additional definitions or data.

To meet the full agreement, keep the contract and change the computation. The [delivered counters](results-count-delivery.md) use the last byte index instead of adding the rounding bias.

## Repeat the control

With the same build and `REF` as in the [caller study](results-count-client.md), run from the Ode root with a new directory name:

```sh
ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_wrap.py "$REF" controls
```

Both hosts reproduced the same 12 objects, 12 proof files and 12 statements. For each combination of target and width the function has eight instructions. On each host the plain machine replay stepped all 63 failing lengths for blocks and all 1,023 for chunks on both targets. That gave 2,172 contrary returns per host, in addition to checks at zero, around a unit boundary and at the last correct length. No control object ran on hardware.

In separate controls, 28 edits stopped the formal arguments. Of 72 changes to the replay inputs, 64 stopped the comparison and eight CRLF conversions preserved the reading. This completes the [registered count study](prereg-blake-count.md). It does not establish the correctness of a machine implementation of the hash.
