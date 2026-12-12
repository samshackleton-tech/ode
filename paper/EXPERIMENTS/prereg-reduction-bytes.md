# From acceptance to the number stored

Base `4373313`. The [scalar theorem](results-reduction-meaning.md) concerns the actual definitions of `red_pack` and its three dependencies. It says nothing about the choice of input words, serialization or the bytes a machine function writes. Can the cOder close that gap with **one theorem about the present verifier's conclusion**, applicable to both orderings of the two packing calls on both machines?

## Claim to try

Keep the existing `Job`, `verdictAll`, `Linked`, `Contract.pre`, `Contract.post` and `RunsPlain` definitions. Under the assumptions of `verify_all_sound` and an explicit application test for the named function, prove that every loaded entry meeting the calling conditions runs to a return with the original postcondition **and** this result:

```text
B = 2^51
x = y0 + B (y1 + B (y2 + B (y3 + B y4)))
load(final memory, output address, 32) = x % (2^255 - 19)
```

Here `yi` is the eight-byte little-endian load from the entry memory at input offset `8*i`. Take both addresses from the argument registers at entry, according to the target. Derive the limb bounds from the caller's actual obligations. Do not assume a result, an interpretation of the byte wrapper, a permission to write, or the condition on value arrays needed for output guarantees. Keep the load, clearance, linking and entry hypotheses explicit. Do not infer that every number has such a machine entry.

## Tests

1. Use the [same four frozen objects and proofs](results-reuse-arithmetic.md), expected ID `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q`, both ordinary verifiers, both C conventions and exact reconstructed statements. Predict one application to each export. Require the scalar conditions plus the resolved reader, word selector and serializer, the relevant argument layout, bounds and exact output clause. Check the function named by the expected symbol in the very job whose verdict is tested. Do not merely check for the presence of a definition somewhere in the list.
2. On **separate copies of the statement only**, change the read weight, a limb offset, the word selector, the number of words, the serialization width, an input bound and the output promise separately. Predict the scalar condition still holds but the new application condition fails. Check an absent or wrong entry name too. Preserve earlier scalar controls and the positive reordering of distinct definitions.
3. The sixth input word has a bound but is absent from the five-limb number. Remove just its bound in a separate statement. Predict the mathematical argument connecting the postcondition to the number still applies. Independently ask both ordinary verifiers whether the old machine evidence works for this changed statement. Predict it fails because the caller must meet a helper's entry condition. Report a disagreement or different outcome rather than changing the contract or proof.

Use standard Lean axioms only. No new verifier rule, reader policy, specification syntax, active identity or model trial. Keep checks on files separate from the formal implication. Record any additional premises or incomplete steps. The commit also registers fresh bug reviews of the preceding work.
