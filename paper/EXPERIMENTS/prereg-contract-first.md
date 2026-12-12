# Can the caller finish before its supplier starts?

Base `845d447`. Bob commissions a routine by its contract. Without an implementation or certificate for it, he wants to finish his own implementation and proof. Carol should later be able to verify the combination without either author's source, compiler or prover.

## The commissions

Choose the following canonical contracts independently of any implementation. Use the same bytes on x86-64 (SysV AMD64) and AArch64 (AAPCS64). Bind each implementation by the full identifier and target. The ordinary C calling convention is part of this test; no private register agreement is assumed.

Bob needs `double`, ID `m2pf5kqrovvvqrmfpo3hi3vhatghbm3beexakcraaomkuh44qksq`:

```ocl
contract (a0: u64<0..9223372036854775808>) -> u64 {
    ensures result == a0 + a0
    stack(0)
}
```

Carol needs `quadruple`, ID `oprokuudsvfdq7btjfwwy46vsixxcbfbgl5bnbppomxjdqmvnvfa`:

```ocl
contract (a0: u64<0..4611686018427387904>) -> u64 {
    ensures result == 4 * a0
    stack(16)
}
```

## Order matters

1. Build the caller on both targets with two actual calls to the first contract. No source, implementation, stand-in body, proof or inferred register behavior for the dependency. Use only its signature and contract, the target ABI and the existing instruction tables. Freeze each object with its two relocations, decoded obligations and separate proof. Check the conditional argument using the existing `verdictFrom` and its soundness theorem. Require a failure with a missing premise, an argument domain one value too wide and damaged evidence. An ordinary full audit must not accept a caller with an outstanding dependency.
2. Publish the frozen digests and the caller reproduction **before writing either supplier**. Only then produce two distinct implementations of `double` per target, each with its own evidence. Confirm independent agreement on the requested ID. Neither supplier gets the caller's source or proof.
3. Close the obligation twice per target, using only the supplied object and proof pairs and the expected contracts. Account for every change of section placement, symbol binding and relocation. Require the same caller instructions, targets, contract and proof decisions in each composition. Test whether the conditional result and a new supplier verdict suffice for substitution in the formal model. Separately run fresh complete audits with both ordinary verifiers. Do not substitute a report from the producer for the consumer's verification.
4. Give Carol only the final pairs, the independently chosen expectations and the audit tools. Remove the compiler and prover from her test installation. Require rejection of missing evidence even for a leaf, damaged caller and supplier proofs, a different contract and a bad implementation. Require rejection at the intended stage. Run the audited combinations on matching hardware, including both endpoints of the caller's domain.

Record every miss. Keep the proof cache off. This is a first scalar example with no shared mathematical definitions or read-only data. No new verification rule, certificate grammar, source language decision, production linker guarantee, timing or model trial. Distribution is by source or by object **and** proof; an intermediate caller is not a complete delivery.
