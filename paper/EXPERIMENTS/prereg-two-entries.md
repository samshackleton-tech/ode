# Can two calls use different contracts for the same instructions?

Base `816bec5`. The [40-byte reducer](results-reduction-span.md) has two packing calls. One takes a six-word temporary, the other a five-word input. A single contract lost either a mathematical description or the permission to call. An [experimental verifier change](results-frame-prefix.md) recovered the description but broke another certificate. Try choosing the contract at each call instead, **with the ordinary verifiers**.

## Two declarations

Use the [original and exchanged orders](results-sixth-word.md) with the bounded carry. Pin the two Ode sources and the math module to their earlier digests. Keep `fold`, the 48-byte `Fold` and its carry guarantee. Give the export a five-field input with the same limb bounds and no carry. Declare a second packing function, copying the body and the four result formulae but taking the five-field type. Call each function on its own type:

```ode
pack_limbs(&out a,&t)
pack_five(&out b,y)
```

Require the export’s canonical bytes to match the earlier 40-byte order exactly, ID `7lesukzigwpzbdqbpkswykwa2a2sapv5twyz7ldkny4p57ohmlsa`. Compute this from the new sources on both targets before proof transfer. Replay all sixteen earlier extent cases, including the failures, as controls.

## Two layouts

Compile all four functions in each order on x86-64 and AArch64. First pack the two helpers separately. For the second layout require identical leaf instructions, sizes and calling convention, with no data or relocations of their own. Only then put both local symbols on that **one complete range**. Use the existing packer and coverage rule. This is an explicit choice for these Ode units, not a compiler optimization. Stop sharing if the comparison fails.

Keep the previous `fold` and export proofs. Use the previous packer’s proof records twice, under the two distinct local contracts. Account for every record after renaming the function headers. Bar proof discovery and arithmetic search. Use the same full certificate for both layouts of each build. Repack the separate layout from the source with that certificate and compare all bytes.

## Predictions and controls

* Predict `shown` on all eight jobs. Check each object against the expected ID with both ordinary verifiers, cache off. Require the correct ABI, `stack(256)`, `trace nothing`, three local helpers, one export and complete coverage. Compare the decoded calls and each callee’s actual requirements. Record the first difference if proof transfer fails; do not search for a replacement.
* Predict 141 distinct instruction starts for separate packers and 113 for one range on x86-64; 153 and 120 on AArch64. Compare the shared `.text` and resolved call destinations, including relocation sites, kinds and addends, with the earlier three-function build of that order. Report the cost in object and certificate bytes separately.
* On each success, withhold each packer’s proof in turn. Separately change one limb in each packer’s mathematical promise. Expect rejection at that helper. Exchange the two local contracts while keeping the object, proofs of both packers and export records fixed. Expect the helpers to pass but the export to fail at the call receiving the original input, **even when the targets coincide**. Check a crossed export ID too. Distinguish a front-end refusal from a rejection by both verifiers.

Repeat in fresh directories and compare artifacts. This test ends at the object audit. A numerical theorem for the shorter interface, a model placement and hardware tests need their own evidence. No language, verification rule, compiler, active task or timing change.
