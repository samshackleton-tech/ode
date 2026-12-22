# Does the delay caller meet the promise that the verifier cannot show?

Base `fe4e70b`. For every candidate proof of the [delay caller](results-delay-caller.md), the Lean verifier must stop at or before a comparison in the imported contract. Does Bob nevertheless have a correct program, including its memory use and trace, for **every** counter meeting the original promise?

This follows up the [delay experiment](prereg-delay.md) without opening its delivery stage. A proof in Lean about machine executions is not an Ode certificate. We will not bring in a binary supplier.

## Fix the question

Use the same [two promises](prereg-delay.md), [source, objects and decoded statements](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delay_probe.py). The import is a counter on the full word domain, with stack allowance 16. Its reply is one for zero and the mathematical quotient `(n + 1023) / 1024` otherwise. The caller has stack allowance 32 and promises [the delay for exact restoration](results-delay-arithmetic.md). Both keep the argument out of the trace.

These are SHA-256 digests of the two input declarations and the source. Check the separate object and statement pairs against `SUBJECTS` in the driver at the base revision. Decode each object afresh and compare the whole statement. Inspect every decoded instruction, including the return.

```text
46a29936ef06ffe7d315b55df26a0b6a2139042f2f32f40e85922e119b65ce38  kevlcaqifccouqank7jshn44jgfddrdmaozpvpgem6rvlp7nhlhq.ocl
24ce2414b9ee8a8cfc4ce82ea9d82a3f8212c97349876d79e4ef7b6b919d0bd4  rangl57qigd4xmifw25yjdx5z4ocao7x3vji2yb7r4dphtx2iujq.ocl
af6ca3633a30f1ff67d0bc6421d6aaec34a4a3ffd5da0add6ff4ad85c55e921f  distance.ode
```

## Test the separation

1. For each target, assume a fitting caller in a program world and only [the selected counter entry](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Selected.lean) there. No data pieces or extra definitions. Use the existing machine relations directly. Do not specialize either contract, substitute a different arithmetic expression for the imported return, or use knowledge of any particular supplier. No discovery of new proof files.
2. Seek `Meets` for every admitted start, not just the two used to exclude a verifier proof. Account for every choice the model permits, the call and its return, memory permissions, preserved registers, return address and final stack. Relate the returned word to the recovery criterion. If a claim fails, isolate the obstruction. Do not substitute evidence for a different program.
3. Seek `TraceOk` for the same world. Compare any two admitted starts the caller has to compare, including when exactly one argument is zero. Show why the two calls enter the supplier in states its own promise compares. The supplier's trace may depend on placement and implementation. Use actual executions at the call, not arbitrary states satisfying a numerical postcondition.
4. Put the semantic result and the [exclusion theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CallPath.lean) side by side on the **same** decoded caller. Test changes before and after the call, including a changed immediate after the call that still passes the two-path test. Distinguish a failure to match a proof from a proof of different behavior. Test altered premises and proof dependencies separately. Repeat on both hosts with the proof cache off.

No changes to production tools, acceptance, proof rules, ISA, machine or trace semantics. No native runs of the study programs, live model calls or timing experiments. The connection from files to typed inputs remains separate from the Lean theorems.
