# What the four words mean

**The scalar definition computes the canonical remainder modulo `2^255 - 19`.** The [Lean proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) covers every tuple of five 51-bit limbs. It uses the actual `Ode.Value` relation. We checked that the definitions to which the theorem applies are the ones in all four [reduction jobs](results-reuse-arithmetic.md).

Two questions matter here. Does a piece of mathematics describe the operation we want? And did these particular instructions carry out the operation described in their contract? This [registered study](prereg-reduction-meaning.md) answers the first question for the scalar part of the contract. The byte interface between the two claims deserves its own proof.

## Why adding 19 works

Let `B = 2^51`, `W = 2^64` and `p = B^5 - 19`. The five input limbs, starting at the low end, represent

```text
x = a + B (b + B (c + B (d + B e))).
```

Add 19 to `a`. At each limb keep the remainder on division by `B` and add the quotient to the next limb. Let `r` be the number represented by the five remainders and `q` the last quotient. The theorem `split_number` says

```text
r + B^5 q = x + 19.
```

Each remainder is below `B`, so `0 ≤ r < B^5`. The input bounds give `0 ≤ x < B^5`. Consequently `q` is either zero or one. If `q` is one, then `x ≥ p` and `r = x - p`. Otherwise `x < p` and we keep `x`. In either case the selected number is `x % p`.

Packing changes the radix, not the value. For instance, the low 64-bit word holds the first 51-bit limb and 13 bits from the next one. The other bits of that limb start the next word. Theorems `pack_number` and `pack_tight` prove the reconstruction and the four word bounds separately.

## How the proof reaches the definition

A proof of those equations alone could describe the wrong program. `Reduction.applies` compares complete syntax trees and formal parameter lists using `findDef`, the lookup that the specification evaluator uses. The four resolved definitions in this contract are `f2` (`red_pack`), `f3` (`pack_w`), `f4` (quotient) and `f5` (remainder).

`Reduction.red_value` proves how a call of `f2` evaluates when its arguments are expressions with the required values. The proof follows the actual calls, operators and branches. It does not replace that definition with a new primitive. `Reduction.meaning` then proves the following implication for **any** definition list that passes `applies`:

* For every input in the domain there are four words, each below `W`, such that `w0 + W (w1 + W (w2 + W w3)) = x % p`.
* For each index from 0 through 3, the corresponding call has a value `v` **if and only if** `v` is that word. This gives both existence and agreement with a value already in hand.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/reduction_meaning.py) audited each object and supplied proof against `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q`. Both ordinary verifiers gave `shown`. The driver decoded the objects again and required exact agreement with the recorded statements. The Lean experiment read each statement and proof with `Job.line`, required acceptance by `verdictAll`, then ran `applies` on that job’s own definitions. Neither hashes alone nor values on examples decide applicability.

## Distinguishing the claims

For each of the four jobs we also ran the following controls on the definitions. The last two columns are **tests** of the low output word, at `x = p` and `x = B`. A dash means that the bounded evaluator gave no number. The controls ask whether the mathematical theorem applies; they make no machine claim about a changed statement.

| Definitions | Applies | Low word at `p` | Low word at `B` |
|---|---|---:|---:|
| Actual, or reordered with the same resolutions | yes | 0 | `B` |
| Add 18 instead of 19 | no | `W - 19` | `B` |
| Halve the packing weight of the second limb | no | 0 | `B / 2` |
| Change only the high-word weight from 4096 to 2048 | no | 0 | `B` |
| Exchange the first two formal parameters | no | 18406211677063217151 | 1 |
| Omit `f2`, `f3` or `f4`, one at a time | no | — | — |
| Omit `f5` | no | — | `B` |

The high-word mutation is especially instructive. **Both numerical tests still passed.** The theorem did not apply. The definition comparison includes the branch neither test visited. Across the four jobs there were eight matches and 32 rejections, reproduced on a second run.

The input bounds also matter. Keep the first four bounds and take limbs `B-38, B-1, B-1, B-1, 2B-1`. They represent `2p`. The last carry is one, so this computation returns `p`, not the required zero. `domain_matters` and `wider` prove the counterexample in Lean. It is outside the contract.

## Reproduction and limits

With both verifiers built, run `python3 paper/EXPERIMENTS/reduction_meaning.py REUSE_DIRECTORY` on the earlier experiment’s output. The principal proofs use only `propext`, `Classical.choice` and `Quot.sound`. No verifier, language or contract changed.

The theorem is about the resolved mathematical expressions. Applying it to a file still relies on the reader, the executable and the front end’s translation. It does not yet connect the input byte loads, the wrapper that orders the four results or the final 32 bytes in memory to the scalar theorem. Nor does it establish a result about the full X25519 program.
