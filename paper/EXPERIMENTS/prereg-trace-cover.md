# Can two overlapping proofs cover the trace?

Base `cda1232`. A [delay caller](results-delay-semantics.md) meets its contract but admits no ordinary certificate with the selected count import. Can we recover the conditional argument with two local uses of the existing verifier, rather than another proof of each instruction?

The difficulty is the **pair** of executions. If one proof covers zero and another covers every positive length, the proofs between them can settle every return value without ever comparing the trace at zero with a trace at a positive length.

## Prediction

Use length one twice. The two sets of lengths are `{0, 1}` and `{1, …, 2^64 − 1}`. For each pair of starts that must be compared, try to find a legal middle start at length one. Its trace must be that of a real run. Equality through that trace would suffice.

The [comparison lemma](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CallGuard.lean) suggests a converse: no local proof of the straight prefix can cover both zero and an input above one. If so, the proposed overlap is not just sufficient for connecting the cases. It is the only possible one for two cases, even if they need not be intervals.

## First settle the mathematics

1. Characterize the covers for which local unary claims and comparison of every pair within each case imply the global claims. Work within each class of starts the contract compares. Allow more than one possible observation for an input. Seek necessity for arbitrary observations as well as sufficiency. Test missing coverage, disjoint cases, overlap at the wrong placement and a middle start with no execution. Check small finite instances independently.
2. For the scalar caller, work from the two local obligations alone. Prove or refute that they suffice for both `Meets` and `TraceOk` for every admitted start. Establish why changing the input register to one preserves what the trace may depend on, the permissions, entry conditions and availability of an execution. Do not cite the direct service theorem as a premise.
3. Establish what the [prefix obstruction](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CallPath.lean) requires of a case that includes zero. Determine exactly which pairs of cases can meet that restriction, cover the full word domain and connect it. Distinguish a necessary condition for successful local verification from a guarantee that such proofs exist.

## Then try the two local proofs

Use the [seven fixed inputs](prereg-delay-semantics.md) and [full instruction descriptions](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayCode.lean) for both targets. Keep the delay and count promises, identifiers, machine code, call target, stack caps and trace requirements fixed. In Lean only, use the existing entry bounds to state auxiliary obligations with `a0 < 2` and `1 ≤ a0`. Do not give a restricted judgment the identifier of the original promise. Use only the count declaration for the call.

Try to construct the four local deductions by hand using existing proof items and explicit arithmetic steps. Use the verifier to ask what remains, not automatic proof discovery. Test whether establishing the row `n + 1023 ≥ 0` before the call makes the quotient visible as a bit in the first case. Compare with omitting the row and with nearby true bounds. Record further guidance, failures and sizes. If both cases succeed, derive the outward service using the general argument above and compare what the author had to supply across targets. Try changed case bounds, evidence moved between cases and targets, removed steps and changes to the actual instructions.

This is a laboratory study of proof composition, not a proposed file format or an extension to an installed verifier. A local deduction or even a successful pair does not give an ordinary verdict for the caller. No new external contract or proof files, no supplier code, no consumer search, no live model or hardware trial, no change to grammar, proof rules, production tools or semantics. Keep proof caching off and repeat on both hosts.
