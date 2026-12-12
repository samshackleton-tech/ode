# Who owns the byte after the input?

Base `9b0d93c`. The [five-word theorem](results-five-words.md) proves a result for every admitted call. The [placement test](results-one-program.md) supplies a model world with the actual relative code addresses. There are still two questions. Can every 255-bit number enter the reducer in that world? Does supplying 40 input bytes imply that the program can never touch byte 40?

## Predictions

Take the input address to be 512, and use the earlier stack and return convention. The five-word input ends just before address 552. Try two aligned output addresses:

* At 1024, the eight bytes starting at 552 should have neither read nor write permission.
* At 552, the very same eight bytes should have write permission as part of the output, but no read permission. With the older 48-byte argument, these buffers would overlap and this placement should be impossible.

In both short cases predict a permitted entry for **each** natural number `n < 2^255`, and no other number, using the five little-endian 51-bit limbs. Construct the state; do not assume that it exists. In particular, do not ask the caller for a value or bound at offset 40. Prove the original `RunsPlain` conclusion and the remainder in final memory for every admitted entry, and exhibit a returning execution. Try to force a real change at address 552 in the adjacent case: choose input one and initially zero output. Permission alone would not establish that any value changes.

## Checks

Use all eight [pinned jobs](prereg-five-words.md) with both ordinary verifiers, proof search barred. Retain the exact 40-byte test, both call orders, both architectures, the separate and shared positions and the earlier structural controls. Work in the actual `imageAt` worlds. Test the same job whose full verdict is checked.

1. Prove the exact read and write sets from `Contract.perm`, accounting for the whole frame and the return slot. Distinguish permissions at entry, accesses in an execution and changed contents on return. Keep the original permissions and postcondition. Check explicitly that the 48-byte signature excludes this adjacent output. Preserve the earlier entry comparison.
2. Observe one model execution on input one at each placement with the previous 512-fetch allowance. Compare memory at the boundary before and after, the full numerical answer and the trace entries covering that byte. Predict no such event in the distant case and one output access in the adjacent case. Do not derive the universal theorem from samples.
3. On a copy of each short statement add `linpre -1`. Predict that both verifiers still accept the supplied records and the numerical implication still applies, but the entry construction does not. Require a proof that these copies admit no entry. Try isolated faults in the digit, address, permission and return arguments. Require the intended proof steps to fail. Check the axioms and repeat the positive comparison.

These are claims about the present model. Do not change a production rule or an enrolled contract. No new hardware, timing or live study.
