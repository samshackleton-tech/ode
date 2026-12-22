# The same client can switch again

Feed a byte to one checksum service, switch to another, feed a second byte and switch back. The two services need not agree on how to store zero. The caller asks the outgoing service for the answer, saves that byte across the incoming start and feeds it to the new service. All three calls use the same two cells.

**The original session agreements suffice for this caller.** The [frozen proof](results-relay-client.md) covers every finite plan, including a choice of supplier based on a previous answer. The [deployment proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/RelayDelivery.lean) now establishes those agreements for the actual decoded instructions in one program world. No new supplier, certificate, language feature or verifier rule was needed.

This works because the answer to this particular service is a complete description of what future calls need, and entering that answer once restores it. Neither property follows from having a query operation.

## Why two existing proofs were not enough

The two [earlier deployments](results-session-delivery.md) both started at address 4,096, with different programs at that address. `apart` proves that each satisfies its own session obligation but that the two placements do not form a single deployment. Keeping the same instructions does not discharge a new binding obligation.

We gave both services a single feed entry. The two feed programs have the same contract and symbol but different instructions. Each deployment selects just one. These are the five entry positions in the new model and their offsets in the test image:

| Role | Address | Offset |
|---|---:|---:|
| Start at index 0 | 4,096 | 0 |
| Start at index 1 | 4,224 | 128 |
| Feed at either index | 4,352 | 256 |
| Query at index 0 | 4,480 | 384 |
| Query at index 1 | 4,608 | 512 |

`slots` puts every instruction interval within its slot and proves the slots are disjoint. `service` checks distinct names and the exact contract and machine verdict for each role. It applies the original soundness results in this **five-entry world**, not one of the old ones. `connected` then uses the client theorem. The caller can select either index, switch back, move twice in succession or restart at the same index. The proof keeps the memory from every return. The external caller sets up each entry and retains the saved byte; the proof does not allocate a register for it.

## What a switch costs and what it reveals

A switch adds one query, one start and one feed. These are counts of the instructions in those three leaf routines, including their returns but excluding caller instructions. The destination makes no difference to the count because the two starts have the same length in instructions.

| Target | Feed operand order | From direct | From complement |
|---|---|---:|---:|
| x86-64 | Old byte first | 9 | 10 |
| x86-64 | Input first | 10 | 11 |
| AArch64 | Either | 9 | 11 |

`quiet` proves equality of the combined instruction and address traces of the three calls at fixed dispatch, cell roles, data bases and prior trace. `after_return` passes the entry conditions and the data bases to the next comparison. The payloads can differ. This is not a claim about timing, the external caller’s trace or a client choosing different destinations.

In a separate test the replay executed the model under each operation’s permissions, with free choices set to zero. Each of eight worlds gave four ordered source and destination choices and two possible live cells. For every such case we compared all 256 checksum values, 16,384 trials per host. An independent calculation predicted every fetch and data access in order. There were four cell accesses: read the live byte, write the first cell, read it and write the second. On x86-64 each return also read the stack slot. Changing the feed program changed every corresponding x86-64 trace, but none on AArch64. Neither result is required for substitution.

## Controls

- `mistake` starts with input 1. Losing the payload and feeding zero produces 0. Feeding the right byte but querying the wrong cell also produces 0. **Every individual call is legal.** These are proved outcomes, not diagnoses inferred from a rejected proof. `wrong_queries` proves that selecting the opposite query violates the session agreement even with all programs in place.
- Removing or emptying any of the twelve proofs stopped verification. With both targets, the replay stopped all 38 changed inputs: those 24, four name collisions, four instruction ends beyond the slot, four changes to the trace promise and two query substitutions. The image test rejected 72 changes per host, including substituting the other legitimate feed for the one selected. That is a mismatch with the checked layout, not a defect in the other feed.
- Eleven theorem changes broke the intended proofs. The initial separate-world control had an ambiguous index type. After specifying `Bool`, it failed on the actual world and service obligations. In the first positive proof of the lost-payload case, rewriting needed the explicit equality for the second cell. No proof budget changed. Nine new axiom reports use only standard axioms. Two further changes to the model test, dropping the payload or checking the wrong cell, both stopped it.

A Linux replay began with just the 24 supplier files in a fresh input directory. It read each once. The Python harness invoked the two ordinary verifiers twelve times each and Lean twice, with no producer invocation. It reconstructed one statement per original pair and used the same statements in both placement studies. A particular world uses five objects (3,856 bytes) and five proofs (305 bytes). The additional session and deployment arguments live in Lean, not in those proof bytes. The reader, decoding tables and association of decoded statements with file bytes remain part of the recipient’s reasoning.

## Hardware

For each architecture we used both assignments of the two services to the two indices and both feed implementations. The hosts produced identical binding reports, ordered trace samples and digests for all eight test images. The [harness](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/relay_delivery.py) checked each entry, gap and final extent. The drivers frozen at `f189be0` each ran their four matching images. The following counts combine the two hosts, counting one run per image.

| Initial sessions | Moves to a different index | Moves to the same index | Total moves | Total calls including ordinary use |
|---:|---:|---:|---:|---:|
| 1,052,688 | 2,125,856 | 4,096 | 2,129,952 | 12,791,952 |

The drivers checked every pair of input bytes in both directions, repeated queries, adjacent moves before input, adaptive destinations and inputs, canaries and source preservation. These tests concern physical code. The theorem concerns the machine model; it does not establish the correctness of C compilation, loading or actual dispatch.

## Reproduction

Use `PAIRS` from the [original experiment](results-session-delivery.md#reproduction) and the [frozen client and driver](results-relay-client.md#freeze). Record the SHA-256 of `DRIVER/trial` before assembling images. Compile the earlier session proof as a module and run the experiment with a fresh `OUT`:

```sh
export ODE_PROOF_CACHE=0
(cd proof-core && lake env lean -R ../paper/EXPERIMENTS \
    -o .lake/build/lib/lean/SessionDelivery.olean ../paper/EXPERIMENTS/SessionDelivery.lean)
python3 paper/EXPERIMENTS/relay_delivery.py PAIRS OUT ARCH DRIVER SHA256
```

Set `ARCH` to `x86_64` on Linux or `arm64` on Apple silicon. `binding.log` gives the modeled sites and traces, `images.log` the image lengths and digests, and `native.log` the counts by image. The [registration](prereg-machine-relay.md) fixes the scope.
