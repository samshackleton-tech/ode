# Can the caller supply just 40 bytes?

Base `3399210`. In the [observed traces](results-reduction-trace.md) no access touched the last eight bytes of the input. The contracts still require 48. Can the **same instructions and proof records** meet a contract that grants only the first 40? A trace at a chosen placement is a reason to try the change, not permission to make it.

## An independent order for the same code

Use the four [wide builds](results-sixth-word.md) of the separate Ode component. In that study both the export and `pack_limbs` could take any value in the sixth word. Check those objects, proofs and source inputs against their recorded digests, including the original expected ID `rogqtvyq6l7gzx343hk7orhwixz2tg63dfbhchejwasn6anjnujq`.

This test is at the object boundary. Derive the new order from the canonical contract computed from the pinned sources, **before** comparing proofs. Change the export input and the two specification functions that take that input from 48 bytes to 40, consistently. Keep alignment, five 51-bit bounds, mathematical bodies, output, stack and trace clauses. Require the same new canonical bytes and ID for both targets and orders. Package separate copies of the Ode code with the new contract and its symbol. No claim that the earlier 48-byte source interface is now a 40-byte one.

Independently change the input extent in the proof-local contract and both wrappers of `pack_limbs`. The local temporary and the output promise of `fold` stay at 48 bytes: that sixth word really is a carry. Rebind only the export name in `order:` and `for`. Require identical raw proof records after accounting for that name. Bar proof discovery. Compare the complete instruction section, call relocations and symbols. The 48-byte control must also reproduce the original object exactly.

These are predictions for each call order on each of x86-64 and AArch64. Each column gives the input extent that the packing helper requires, in bytes.

| Export input | Helper 48 | Helper 40 |
|---|---|---|
| 48 bytes | shown | shown |
| 40 bytes | reject the proof at the first read or call requiring more than 40 bytes; expect the call receiving the original input | shown |

Use both ordinary verifiers on every complete object with the independently expected ID, target, ABI and full coverage. Check crossed IDs. For each rejection record the reason and locate the instruction. Preserve any contrary outcome, including one caused by a changed argument or proof obligation. Do not infer that the lack of a proof is a numerical counterexample.

## Checks beyond the instruction proof

If all four short jobs succeed, test the [numerical argument](results-reduction-bytes.md) on the decoded 40-byte interface. First check that the earlier 48-byte application condition does not match. Try to reuse the argument over the five actual loads, keeping the exact input extent explicit. Do not borrow an assumption about any byte after offset 39 or silently relax the earlier application tests.

On matching hardware, after fresh audits and object and certificate digest checks, run each new short build on the [128 integers](prereg-reduction-component.md) with a five-word input. Check the whole input and both output guards and compare all four words with integer remainder. No timing claim, active contract migration, compiler change, language feature or new verifier rule.
