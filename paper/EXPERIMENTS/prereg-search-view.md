# How much work went into finding the argument?

Base `2e775ed`. Offline. No live cOder calls, new proof rules or new strategy. The [case view](results-proof-cases.md) shows the evidence that survived. It cannot show the search that produced it. Test a view of the actual search during `pack`, including an attempt that produces no proof.

## Questions

- Can we distinguish discovery, trimming a complete candidate, and replaying an existing proof? Where did the search stop? Did it try a proof split?
- Can we attribute work to functions and search passes without counting work twice or dropping abandoned passes? Report requests to the prover's interactive assistant, not CPU time or verifier invocations. The arithmetic budget charges the stored cost of a memoized result. A charge after a request is a measurement of an interval, not proof that this one request caused all of the work.
- Prediction: the automatic attempts at `changed` stop on a comparison without trying the four-case argument. In `adjust`, the search reaches an order request and tries a split. In the saved ladder helper, we expect a persistent difficulty with a loop obligation, not simply a repeat of the two-bit comparison. If a different obligation is selected, report it.

## Controls

1. Run the [three fixed programs](prereg-proof-choice.md) on both targets with ordinary automatic budgets and proof cache off. Compare the original results, code and certificates with observation enabled and disabled. Require identical successful artifacts, the same failures, and both verifiers on all successes. Do not replace an automatic failure with a directed proof. Compare the reported requests with independently counted calls at the session boundary.
2. Test a cold and a warm proof cache, a deterministic request limit, a retry, and secondary diagnostics after a helper fails. The extra probes must not appear to be the primary search. A diagnostic prefix need not be the last prefix tried. Keep an attempted proof separate from an accepted one. A search limit is not a counterexample.
3. Try saved C335 helper snapshots with their original statement and head. In isolation call `Prover.solve([])` once, without automatic pass escalation, with at most 256 requests and 40 million units of arithmetic search budget. Cases: x86-64 `normalize` (`h10`, SHA-256 statement/head prefixes `b083b17f6e4459159a` / `6cfaf4087f967e5df5`), AArch64 `scaled` (`h15`, `0b1099a47ffd643d11` / `625fe00bdf029b8e67`) and `runladder` (`h16`, same statement / `c0babd7e16ecb0d900`). Do not call a successful helper a complete program. Preserve earlier live scores.
4. Exercise a real multi-function program. Report whether the original frozen objects and proofs are reproduced. Keep the two verifiers, the soundness statements and the existing evidence format. No speed claims or wall-clock cutoffs.
