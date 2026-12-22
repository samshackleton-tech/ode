# Three deductions for two machines

We took the arithmetic from a checked x86-64 proof and used it to build the AArch64 proof. Then we went the other way. **Both verifiers gave `shown` in both directions**, including on new code that packs the two candidate results in the opposite order. No receiving export proof or arithmetic solver supplied a step.

Our [first prediction](prereg-reuse-arithmetic.md) was wrong. The question alone did not identify all the arguments of a deduction. The local facts did. This is a test of [derivation reuse](../PROPOSALS/contract-evidence.md), not a rule for importing theorems.

## The six missing values

Most of the arithmetic in this export is about writing bytes, not reducing field elements. Suppose a helper supplies a word `w`. After the machine stores it, the proof needs to show that eight bytes, read little-endian, give back `w`. Here is one direction of the equality:

```text
w ≤ b0 + 256 b1 + 256² b2 + … + 256⁷ b7
```

Write this as a quantity at least zero. The coefficient of `w` is −1. That of `b0` is 1, that of `b1` is 256, and so on. Each coefficient picks out one column in the current question. The problem is that the facts describing the store split the word one byte at a time:

```text
w  ≤ b0 + 256 q1
q1 ≤ b1 + 256 q2
    …
q6 ≤ b6 + 256 b7
```

The six intermediate quotients `q1` through `q6` appear in the proof but **nowhere in the question**. Given the columns for `w` and `b0`, look for a local fact of the form `w ≤ b0 + 256 □`. Exactly one column fills the box. This identifies which variable plays the role of `q1`; the inequality by itself does not determine its numerical value. Either end of this chain offers a starting point. The other direction of the equality uses the opposite inequalities.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/reuse_arithmetic.py) replays a donor proof and groups the deductions by the kind of question, constant and signed coefficients. It retains the premises and steps, not the donor's column numbers. On the receiving side, it binds columns from the question and, in the second treatment, extends the binding through premises like the ones above. Each premise must then be a fact available here or the negation of this goal. No numerical offset or register assignment enters the rule. It stops rather than breaking a tie by position.

## How much repeats?

Each row describes a distinct arithmetic deduction in the export. The counts include the negated goal among the starting rows. There are four output words and two paths through the selection, hence eight uses for each direction of the equality.

| Deduction | Starting rows | Arithmetic steps | Uses |
|---|---:|---:|---:|
| The low input limb plus 19 is nonnegative | 9 | 8 | 1 |
| Stored word ≤ reassembled bytes | 8 | 7 | 8 |
| Reassembled bytes ≤ stored word | 8 | 7 | 8 |

These three pieces contain 25 rows and 22 steps. Expanding them at the 17 sites gives 137 rows and 120 steps. A single comparison choice, `t eq`, also repeats four times. The [carry argument](results-reduction-component.md) still supplies the mathematical decomposition and finds the calls and held values. The arithmetic pieces alone do not say which helper result to use.

## Four receiving programs

We retained the same contract, `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q`. Each row below reports one receiving architecture. We used the original donor on the other architecture for both orders of the packing calls. The request counts and proof sizes apply to **each** order. The byte differences compare the two `.text` sections on the receiving architecture.

| Receiver | Different code bytes | Question only | With local facts | Full proof bytes |
|---|---:|---:|---:|---:|
| x86-64 | 14 of 477 | stopped at 35 | 114 requests | 120,282 |
| AArch64 | 8 of 504 | stopped at 35 | 114 requests | 150,913 |

All four attempts using the question alone stopped at the first word reconstruction. All four using local facts completed. On each architecture, the **entire certificate was byte-for-byte identical for the two instruction sequences**. We compared it with the original only after transfer. The certificate supplies what the verifier needs beyond the instructions. The front end decodes each program separately, and both verifiers check it. A certificate digest alone does not identify a binary.

Reversing the available fact order and the order of the collected deductions reproduced both the stop and the successful candidate. There was no arithmetic search in the transfer, but finding the arguments took work. The simple implementation scans all available rows for each extension. It compared 37,136 rows per x86-64 transfer and 42,240 per AArch64 transfer, at most 2,568 and 2,916 per group respectively. These counts exclude the final membership tests. There is no claim of a speedup or smaller certificates.

## Controls and accounting

* Copying the other machine’s export records literally failed on each receiving object. So did a wrong substitution and a wrong step multiplier. Both verifiers rejected all twelve files at the export. In isolation the Lean arithmetic rule still accepted the calculation with two columns exchanged: it refuted its rows correctly. Those were the wrong rows for this program. The wrong multiplier failed even in isolation.
* A missing deduction or a stronger premise stopped the producer on its first request. It also stopped on conflicting deductions, tied coefficients and a synthetic second possible binding, whichever candidate came first. Replacing the receiver with the ordinary local solver triggered the search prohibition on both targets.
* The two new objects were checked against their expected ABI, the stack and trace policy, and the complete contract by both verifiers. As a further test after audit, each passed the [1,024 hardware cases](prereg-reduction-component.md) on its own architecture. These runs do not prove that the contract expresses integer remainder.

To reproduce, give the driver the earlier component build and a fresh directory. Setup compiles the new variant with the ordinary prover: per target, 64 and 38 requests for the helpers, then 222 and 287 in the two passes that failed at the export. The original inputs are the frozen builds. A complete experimental run used 228 requests for donor replay, 140 for the four direct attempts, 456 for the four extended attempts, 596 for order reversals and 8 for the missing and stronger controls. Earlier exploratory replays and attempts used 938 requests. These counts exclude file audits and separate fault tests.

This study adds no rule or language feature. It uses the [same source](prereg-reduction-component.md) plus the stated call exchange. The object audit now reads a fixed snapshot; all the original component artifacts reproduced exactly. The scope is the reduction component, not the full X25519 program.
