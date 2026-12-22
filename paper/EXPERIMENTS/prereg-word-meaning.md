# When do two readings agree about the bytes?

Base `1508e1d`. In the [word and scalar comparison](results-word-scalars.md), two readers accepted the same certificate for the same `halves` object. One statement had both bounds on `t` and the other had neither. Check the effect on actual model entries and on the bytes required at return. Test the failed readings too: did a prover miss a proof, or could no final state satisfy the formula?

## Evidence

Use the exact `halves-plain`, `halves-range`, `halves-asks`, `mixed-range` and `mixed-asks` cases from [the driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/word_scalars.py). Reproduce its inputs and preserve the SHA-256 of the sorted path-to-file-digest map, `73aa58643ca708889f8f0b12297407679933b78209d8e6cdd5c74c22570e2af1`. On both targets distinguish A, the ordinary interpretation, from the two disposable translations N and P. Retain A's four stops on explicit conditions: no statement means no job. For every remaining case check the actual statement and same supplied certificate with both ordinary engines. No replacement proofs. Recheck object binding, ID, ISA, ABI and coverage at the file boundary, separately from Lean's hypotheses.

## Predictions

* Give the single decoded program a model address of 4,096. Exhibit a state with its read/write array at 1,024, stack top 2,048 less any return slot, return address 3,072 and argument in the second ABI register. Use the actual `Loaded`, `clear`, `pre` and `Linked` predicates. For `halves-range`, predict that A permits every `t < 2^64`, but P permits exactly `1 ≤ t < 5`. Use 0 and 5 to distinguish the ends, 1 and 4 for inclusion, and an input with two different nonzero halves. Check the bare scalar and both spellings wherever translation succeeds.
* For every accepted job, use `verify_all_sound` with its real hypotheses. Preserve the complete postcondition and permissions. For every admitted entry prove that reading the first eight bytes at the **entry** address in final memory gives `t`, and the next eight give zero. Establish agreement on all sixteen bytes for readings with a common input. Work from the exact `EnsureW` expression and actual resolved definition in the job, not a parallel definition of the intended answer.
* For N, `lo` receives an integer, not a counter. In A's `mixed` expression a counter reaches the numeric comparison. Predict that these jobs have entries but **no possible post-state** from an admitted entry. Establish this for every evaluation allowance, not from one evaluator returning no value. In particular the numbered reading of `mixed` needs its upper bound: without it the other branch could have a value.

## Controls and limits

Require a structural test for the entry name, target, layout, bounds, formula and resolved body, independent of the machine verdict. Change the name, bounds, argument conversion, comparison or projected halves separately. Include a form where the verdict survives but applicability to the requested reading does not. Keep all failures. Check axioms of the new theorems. No change to a production file, model, proof format or identity. These are claims about Ode's decoded jobs, not a proof of the front end, a physical link or the correctness of either experimental reader in general.
