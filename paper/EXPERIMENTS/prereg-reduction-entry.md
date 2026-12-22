# Can every number enter the reducer?

Base `ae0016a`. The [return theorem](results-reduction-bytes.md) says what happens **if** the caller supplies a suitable state. The [empty-domain example](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ContractEvidence.lean) shows why this does not establish existence. Can we prove the exact domain of the two [sixth-word contracts](results-sixth-word.md) and exhibit a machine entry for each permitted pair of numbers?

## Claim to try

For the named export of a decoded job, take `x` to be the integer represented by the five little-endian input limbs in base `2^51`, and `z` the little-endian word at input offset 40. Predict precisely these pairs of natural numbers:

```text
x < 2^255     and     z < 8       for the original contract
x < 2^255     and     z < 2^64    for the wider contract
```

Use the existing Lean model. Starting with verifier acceptance and an explicit, decidable test of the job and selected interface, construct a world of the actual functions, with distinct code regions, and establish `Linked`. In that world prove both directions: an entry satisfying `Loaded`, `Contract.clear` and `Contract.pre` represents a pair in the stated range, and every such pair has an entry. Construct its memory, registers, instruction pointer and stack, including the target’s return convention. Prove the load equalities. Do not assume a linker, an input encoding lemma specific to the desired answer or any of these entry conditions.

Use the return theorem to show `RunsPlain` with the original permissions, the original postcondition and the 32-byte result `x % (2^255 - 19)`. A sufficient test for this construction need not recognize all possible placements or equivalent contracts. Code lives in `Program`, not in an array of instruction encodings. This is not a claim about a physical loader, a processor or an operating system.

## Tests

* Reproduce all twelve successful audits of the preceding comparison: two targets, two orders, three accepted export/helper combinations. These are eight distinct objects. Keep both ordinary verifiers, both expected IDs, exact object and certificate bytes, ABI and coverage checks. Apply the theorem to the same job whose `verdictAll` was checked. Predict exactly one matching domain per job.
* Vary only a copy of each decoded statement. Reverse the order of input bounds and add a true constant precondition (`linpre 0`) separately. Predict both preserve applicability. Add `linpre -1` instead. Predict the earlier byte test still passes, the new construction does not apply, and no entry exists. Prove the last conclusion in Lean. Ask both ordinary verifiers about these three statements with the original proof records. Predict acceptance, including for the impossible entry condition: a promise about every permitted invocation need not imply there is one. Record any contrary verdict. Do not present these controls as object audits.
* Try a helper and an absent entry name. Change the placement to overlap an output and code, change an input digit or its address, and change the sixth-word limit in isolated copies of the proof. Require failure for the intended reason. Repeat the successful comparisons and check the axioms.

No new language construct, verifier rule, task change, proof search, timing or live trial. No change to either contract or to any production theorem. Record premises still needed and any gap in the proposed construction.
