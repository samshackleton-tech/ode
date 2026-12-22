# Who needs the sixth word bound?

Base `4f4e5d0`. The [return theorem](results-reduction-bytes.md) uses five word bounds, while the machine proof of `red` needs a sixth because `pack_limbs` asks for it. Does the code itself need the caller to meet this extra condition? Test the export and the helper separately, without changing any instruction decision or searching for new evidence.

## Two contracts, two local promises

Take both orders of the packing calls on x86-64 and AArch64 from the [transfer study](results-reuse-arithmetic.md). Keep the original component ID `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q` for the original domain. In a separate temporary program, replace just `c: u64<0..8>` in `Fold` with `c: u64`. Retain the 48-byte input size, alignment and five 51-bit bounds. Independently canonicalize both orders for both targets before comparing any proof. Predict one new ID, with just the sixth-word precondition absent from the canonical bytes.

Vary the proof-local contract of `pack_limbs` by keeping or dropping `requires x.u64(40) < 8`. Keep the original promise of the helper `fold`, including the bound on its **output** carry: the producer is free to prove more about the result it actually computes. Require its whole proof in every cell. This is an experiment with supplied certificates, not an inference from weaker declarations.

Each cell predicts the result on all four programs. The left column describes what the external caller must establish. The two remaining columns describe what `pack_limbs` demands on entry.

| Export | Helper requires sixth < 8 | Helper accepts any sixth word |
|---|---|---|
| Sixth < 8 | shown | shown |
| Any sixth word | reject the proof at the call receiving the original input | shown |

Rebind the export symbol in `order:` and `for` to the independently expected ID. Change no proof decisions, premises or arithmetic steps. Supply the resulting certificates to `pack` and the ordinary binary audit. Do not regenerate the proof on rejection. Compare `.text`, call relocations, contracts and proof records. Require both ordinary verifiers, full coverage, expected ABI and ID for every acceptance, and the predicted site and reason for every rejection. Check crossed ID expectations separately. Apply the [Lean return theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) to the new accepted jobs. Do not infer acceptance from the fact that the theorem's interface condition holds.

As a further control, remove the packing helper's bound on its fifth limb, at offset 32. Predict rejection in the helper. Distinguish failure of the supplied proof from a numerical counterexample. Check the proposed counterexample for the helper alone: four zero limbs followed by `2^52` give a mathematical top word `2^64`, outside the output range. This is **not** a permitted input to the exported reducer.

## Hardware and interpretation

Only after a full audit, run each new wide-domain object on matching hardware. Use the same [128 integers and independent oracle](prereg-reduction-component.md), with sixth input values 0, 7, 8, 9, 255, `2^51-1`, `2^63` and `2^64-1`. Require the four words, intact input and both flanking words in every case. Compare exact object and certificate digests before running.

If both wider contracts work on identical instructions without any new proof decision, credit the change to the helper promise, not a new optimization or a new inference rule. Record all other outcomes. Keep the proof of each contract with its own artifacts. No active contract migration, compiler change, timing, language proposal or new pilot. The commit also registers reviews of the preceding byte proof.
