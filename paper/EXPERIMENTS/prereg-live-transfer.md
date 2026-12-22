# What does the next supplier have to receive?

Base `2889d7c`. The [machine client](results-session-delivery.md) works with either complete supplier from the start. Now a client has already fed bytes to one supplier. Can it switch to another without retaining or replaying the input log? Try the mathematical question first. This offline experiment uses Lean and the [existing checksum model](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorClient.lean), not new Accord syntax or new verifier rules.

## A single handover

Keep the exclusive, deterministic service and the query with no effects. Both services meet the whole history law. First consider a transfer function from the old storage set to the new one. Its authors may know both representations. The client may rely only on its stated effect. Require the right answer for **every prefix before the switch and every suffix after it**, including empty lists. Compare three descriptions of a state representing a checksum:

- Some ordinary input history reaches the state with this checksum.
- The next query gives this checksum.
- All future answers are correct starting at this checksum, with no new initialization.

Try to characterize the least and greatest relations satisfying the three operation laws. Compare transfer justified by some pair of relations with transfer justified for every independent choice of the two relations. Derive consequences for a client that chooses later inputs from earlier replies.

## Can the proofs be chained?

Predict that two independently justified single handovers need not compose. Test the exact boundary. Is a transfer safe between **any** earlier and later single handovers precisely when it sends every state with correct future behavior to a state reachable by ordinary use of the receiver, preserving the mathematical value? Quantify over arbitrary correct neighboring services and transfer functions, not just transfers built out of calls. Try to prove necessity as well as sufficiency. Separate this question from the weaker one of whether a particular pair can be justified together.

Count what must cross a separate boundary: if the receiver gets just a message and has no other source of information about the prefix, predict at least 256 possible messages. Try to meet this bound using only the promised operations. The count is about distinct possibilities, not the number of bytes any encoding must send on a particular input.

## Order and controls

1. Publish the general proof and its digest before adding the concrete transfer tests. No storage choice in that proof. Report any first missing obligation. Inspect axioms and break the intended theorems by targeted edits. Use no new axioms, evaluation shortcuts or larger proof budgets.
2. Reuse [the earlier services](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorSuppliers.lean), which already exist. Compare copying raw storage with transferring meaning for all ordered pairs of direct, complemented and rotated representations. Where storage itself is one byte, ask whether the first answer after a transfer is enough. With a spare bit, seek a transfer that gets the first answer right but fails later, another whose answers stay right in a state no ordinary history reaches, and a failing chain of individually correct transfers. Keep proof failures distinct from counterexamples.
3. If a transfer by ordinary calls works, register a separate test on the [existing machine pairs](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_delivery.py). Require a common loaded world, no new supplier code and no knowledge of the representation in the client theorem. A mathematical message theorem does not account for register preservation, permissions, exclusive use, trace or dispatch.

The checksum is a test of a boundary, not a claim that an arbitrary service can be reconstructed from a query. No live model trial or change to contract identities.
