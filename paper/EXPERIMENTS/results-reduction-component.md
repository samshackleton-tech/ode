# One carry argument, two instruction sets

The same argument took the reduction from **no proof found** to **shown** on x86-64 and AArch64. For each object, both ordinary verifiers checked the decoded instructions of all three functions against the same independently expected export contract and the local helper contracts. The symbolic executions assigned different column numbers to the carry. Neither the author nor the recipe had to name one.

This is a [separate component](prereg-reduction-component.md), not a port of the full X25519 program. We took `fold`, `pack_limbs` and `red` from the [recorded source](prereg-carry-link.md), keeping their bodies, local storage decisions and promises. We gave `red` a C boundary and `stack(256)`. Its mathematical module consists of the five definitions needed here, copied verbatim. No enrolled source or identity changed. The earlier [prefix result and AArch64 compilation limit](results-carry-link.md) still stand.

## Which carry?

For five limbs in base `B = 2^51`, add 19 to the low limb and propagate the carry. The computation packs two answers: the five remainders and the five original limbs. For each output word it selects the first pack if the final carry is one, the second otherwise.

The intended modulus is `p = B^5 - 19`. If the limbs represent `y`, the addition produces a carry out of the fifth limb exactly when `y >= p`. Then the low five limbs represent `y + 19 - B^5`, which is `y - p`. Otherwise keep `y`. The machine proofs establish the written `red_pack` definition; the integer interpretation is a separate mathematical question.

The proof has to connect two descriptions of the final carry. One is the word that the machine tested. The other is the division at the end of a chain of quotients in `red_pack`. Recomputing it in the proof can leave two numbers with no known connection. Instead:

1. Look at the saved results. Eight belong to the two packs. Open the helper promise for the one remaining value, the carry. Keep its last division as a reference to that value.
2. On the folded path, keep the five inputs of the selected pack and expose the remainder each denotes. On the other path the arguments are the original limbs.
3. When the definition asks for the final quotient, supply the carry already held for that application. The machine comparison now answers the mathematical question too. Match the arguments of the pack and prove the equality for each selected word.

The [recipe](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/carry_link.py) knows this decomposition, evaluation order and shape of the saved results. It finds the current calls and converts creation order to positions in the growing list of held values. It has no target switch. This is a directed argument, not a general discovery procedure.

## What changed between machines?

We computed the expected contract before proof search. Its identifier on both targets is `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q`. It requires two eight-byte alignments, five limbs below `2^51` and a sixth input word below eight. That last input is **not** the carry in the argument. The output depends only on the first five words. Both audits report `trace nothing` and a stack budget of 256 bytes.

Each row covers the whole component: two local helpers and one export. The instruction count covers the three function bodies. The audit also checks the alignment gaps for NOPs. The two byte counts add up to all of `.text`. Certificate sizes include the helper definitions and proofs. The last column counts hardware tests after audit.

| C boundary | Instructions | Body + padding bytes | Certificate bytes | Run |
|---|---:|---:|---:|---:|
| SysV AMD64 | 113 | 451 + 26 = 477 | 120,282 | 1,024/1,024 |
| AAPCS64 | 120 | 480 + 24 = 504 | 150,913 | 1,024/1,024 |

For each target, ordinary search used 64 requests for `fold` and 38 for `pack_limbs`. In `red` the quick and full passes used 222 and 287 requests and stopped at a comparison. Their first such questions used column 223 on x86-64 and 287 on AArch64. The values tested by the instructions were in columns 133 and 197 respectively.

Starting from the two helper proofs, the directed recipe reached all four folded words by request 76 and finished both paths in **114 requests** on each target, including the first reply. Separate exploratory runs used 9 and 114 requests per target. The comparison, controls, repeats and audits are not part of the directed count. These are not timings.

**An observation after both proofs were complete:** take just the export bodies. All 96 decision tags, 120 arithmetic steps and 17 group endings match, line for line. All 137 arithmetic premises differ. One consistent renaming of 72 columns makes them match too: eight move by 16 and the other 64 by 64. We found this correspondence by comparing the two results, not by using one to produce the other. Even the size difference is visible here: the explicit rows take more space when their last nonzero column comes later. The export bodies occupy 48,458 and 65,130 bytes. The x86-64 body also matches the earlier proof of `red` inside the larger program byte for byte.

## Checks and scope

* A fresh run reproduced both objects and certificates exactly. Repacking with the supplied proof kept its bytes and produced the same object. The old whole-program ID failed the contract comparison.
* Substituting the adjacent held limb failed in the export. Changing the last quotient to a remainder in the proof-local helper promise failed in `fold`. Both verifiers rejected both changes on each target with the original object.
* On matching hardware we compared the four output words with the integer remainder modulo `2^255 - 19`, checking the input and both words flanking the output. We used all eight sixth-word values for each of the 128 registered integers. Separate tests corrupted the input, each flanking word, an output word and the expected answer; the harness detected all five on both machines. The hardware tests exercise the linker or loader too. They do not extend the proof past the object boundary.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/reduction_component.py) needs the saved submission and import identified by digest in the earlier study. Its `build` command checks both source digests and the extracted modules, runs the ordinary passes with the cache off, and checks the directed proofs. Its `native` command audits a private copy again before passing that object to the hardware runner. The original submission and build products are not included here. No proof rule, compiler or production search policy changed.
