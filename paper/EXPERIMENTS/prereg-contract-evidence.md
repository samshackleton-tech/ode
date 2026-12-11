# Test: one contract, two uses of evidence

Base: `0f77fdf23dc2748788bbcaa30e3fc2646c92c8a0`. This is an offline design experiment prompted by C335, not a new Crucible or a language change. No cOder calls. Do not change the compiler, the proof format, either verifier or the eleven soundness statements. Count proof steps, certificate bytes and instruction bytes, not speed.

## Prediction

One set of premises and a result relation can serve both a mathematical deduction and a machine implementation. A proof of the mathematical part can help verify existing instructions without inserting any instructions. It cannot by itself authorize a call, establish a memory effect, or identify a value already in a register. A machine proof should give a mathematical conclusion for each admissible input that can actually be represented at entry.

## Fixed case and comparisons

Use the limb step from the saved X25519 program: `x < B`, `c < 8`, `B = 2^51`, `h = x + 19*c` on natural numbers. Prove the tight strict bound `h < B + 133`. At `x = B - 1`, `c = 7`, reducing the bound by one must fail.

1. Prove the bound separately using the existing linear proof rule. Exhibit a deduction about an existing value, distinguishing a result equality from a mere existence claim. Use Lean to test the reverse direction against Ode's actual `Meets` and `Contract.post`. Try to break it with a machine precondition that no state meets. Test a non-unique result and a circular justification as well.
2. Compile two distinct computations of the same expression with the same interface and stack on x86-64 and AArch64. Pin the expected contract independently of the objects. Require both verifiers to accept each complete certificate. Compare automatic proof generation with inserting the same author-selected deduction at the bound obligation. Preserve the object byte for byte. Report any required argument mapping or additional premises. A mathematical experiment in Lean alone does not count as dual verification of machine code.
3. Try the right mathematical evidence with the wrong computation, an altered proof step, a missing premise, and a call to a specification with no implementation. Require rejection for the intended reason. Change only a machine obligation (stack); compare the canonical contract IDs with the mathematical obligation held fixed. Also try a second legal derivation of the same claim. An ID alone must never supply evidence.
4. Inspect the finished proof separately from the work of finding it. Record the argument in ordinary mathematical terms, the mapping to verifier steps, the scope of reuse, and what Bob still has to check. No new proof language is assumed.

## Decision rule

Reject a single interchangeable fulfillment if either direction admits a counterexample. Count the weaker distinction between common clauses and separate judgments as useful only if the same deduction works in different code on both targets, with causal negatives. Distinguish a reusable recipe expanded at each site from a theorem verified once and imported. Report failures; do not change the claim to fit the result.

A later design proposal, if warranted, requires separate delta and fresh Wirth reviews before a decision. No production rule follows from this test.
