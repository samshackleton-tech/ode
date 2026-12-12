# Does a caller need its supplier’s helper contracts?

Base `00c4f8e`. In the [first substitution proof](results-delivery.md), the supplier could change every instruction but had to hand over the same **ordered list** of named contracts. Both sides also used the same mathematical definitions. A supplier who delegates to a new helper breaks those premises even if the one operation ordered by the caller stays exactly the same.

Test the distinction between what the caller may assume and what the recipient has to verify. The recipient must account for the helper. The caller should not need to name it, import its contract or use its private mathematical definitions.

## Prediction

Prove a semantic composition rule in Lean first, before writing the new supplier. Start from the ordinary supplier verdict and a conditional client verdict using **only** the selected imports. For any one linked world, derive the client's execution, trace and result guarantees from the existing soundness theorems. Allow different supplier functions, orders and definitions. Keep the same read-only pieces and require real lookup of each selected entry. Do not infer a verdict for the concatenation merely from the two verdicts.

The same decoded `Contract` can occur under different definition lists. Predict that a supplier postcondition must imply the caller’s reading, whereas entry agreement for comparing two executions goes the other way. Check the extra pass for an explicit result policy. Try to break a rule that compares the record alone, including an example where a mathematical name denotes different functions. Distinguish this from a match of full canonical contract IDs.

## Frozen caller and replacements

Reuse all six [caller files](results-contract-first.md) pinned at `2ecf8d0`. Keep its doubling import, two calls, quadrupling export, C ABI, domains, stack and trace policy. No changes to the original objects, statements or proofs. Establish an admitted entry for each input in range under the tested placements. Use the earlier shift as a control. Then try a supplier that delegates by a tail jump to a local helper with a mathematical definition used only in the helper’s obligations. A normal x86-64 call would exceed the import’s zero-byte stack bound.

On x86-64 and AArch64, audit each supplier against the original expectation and each assembled object against the caller’s expectation, with both ordinary verifiers. Keep the exact proof records. Check the caller and supplier against their own decoded inputs and the assembly against both. Check instruction and symbol extents, direct transfers, relocation targets and padding. Use the model world of that assembly. Check that the earlier ordered-list premise fails on the new supplier. Neither recompiling the caller nor searching for a replacement proof counts as reuse.

Change the entry name, a helper promise, a definition, a proof and a transfer target separately. Test whether direct access to the helper can go wrong even if the original service still works. Keep a positive control for permitted private changes. Run the positive objects on matching processors, including inputs zero and `2^62 − 1`. The native cases test loading and execution; they are not a proof of either.

This is a study of an existing verifier and decoded jobs, not a proposal for language syntax, a namespace rule or a linker. No new production rule, model change, live cOder trial or timing claim.
