# One trace for every input?

Base `bcef0ef`. A reduction can take different mathematical paths without making different memory accesses. The [entry construction](results-reduction-entry.md) gives every input a starting state. Can we exhibit an actual trace of the plain model and prove it the trace of every such call, including those returning a different answer?

## One execution, all executions

Use `EndsP`, `RunsPlain`, `verify_all_trace` and the current machine and contract definitions. Hold the constructed code and argument addresses, stack pointer, return address, data addresses and initial trace fixed. Show why the complete contract’s `trace nothing` policy gives `traceAgree` for these states, without assuming equal input words. Do not assume that any execution exists merely because a theorem compares two terminating executions.

Prove that for every permitted pair of numbers there is an entry at that placement and at least one plain execution to return. For each such entry, show that **all** plain executions to return give the specified remainder and have the same complete trace as an execution on the pair `(0, 0)`. Separate the existence proof from a method of finding a particular witness.

Try to produce that witness in Lean, composing the model’s own fetch, step, call and return operations. Require proof that successful production gives `EndsP`. Bound the attempt by 512 instruction fetches including callees; choose zero for each free machine choice. Exhaustion says nothing about termination. The mathematical claim must be independent of this limit and choice.

## Comparisons and controls

Use all twelve [accepted pairs](results-sixth-word.md) from the earlier study, both architectures, both orders, both export contracts and both helper choices where applicable. Require the ordinary dual audits, exact prior artifacts, the job’s verdict and the matching entry condition. Record the whole ordered sequence of model events. A pair `(address, 0)` records a fetch. A positive second component counts bytes touched. Compare the sequences themselves, not only lengths or digests.

* With one call to `fold` and two to `pack_limbs`, the decoded bodies predict 141 fetches on x86-64 and 153 on AArch64. Require success again at the observed fetch count and failure at one less. Test the largest permitted pair and the boundary `x = 2^255 - 19`, with all-ones free choices as a contrast. Check results independently by integer remainder.
* Predict equal traces within an architecture and call order across helper promises and export domains. Predict different traces when exchanging the packs, despite the same proof on that architecture for a given contract and helper choice. Locate the first difference.
* On a **statement copy only**, let the trace depend on the input bytes. Predict both verifiers still accept the supplied proof and the domain argument still applies, but the new trace argument does not. Show why inputs zero and one no longer satisfy the agreement premise. This change in what the contract requires need not change what the instructions do.
* Challenge the trace computation and the premises of the proof separately, repeat the comparison, check the axioms and retain any contrary result.

This is a model experiment. No claim about timing or what a physical processor might reveal. No new verifier rule, instruction semantics, trace policy, active contract, proof search or live trial.
