# The old agreement is enough to switch

Can a caller move a live checksum to a new service, repeatedly, without knowing how either one works? **Yes, in the machine model for this checksum.** The [client](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/RelayClient.lean) needs only the [earlier agreement](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionClient.lean) at each service index to prove the functional result. It does not need a transfer routine, a shared encoding or the proofs that established those agreements.

A switch makes three ordinary calls. Ask the old service, save the returned byte, start the new service on the first cell, then feed it that saved byte. The second cell is now live. The caller has to hold one byte across the start, in addition to reserving the two cells. The ABI passes it extended with zeros. We make no claim about how much space a compiler allocates for it.

## Why a proof about fresh sessions suffices

Cut the caller’s plan at the first switch. The old service sees a plan ending in a query. Its agreement guarantees an actual return with the current checksum in register zero. The next service sees an ordinary fresh plan whose first update uses **that register result from the old query**, not the register contents after the new start. XOR with zero restores the value. Induction on the rest of the plan proves every subsequent answer, including after another immediate switch.

`switches` works for any set of service indices and any finite tree of calls. An answer can determine the next input or the next service. The theorem retains the memory from each preceding return, even when the new service starts. It uses the original requirement that a session may start in **any** ready state. It would not suffice to know that a supplier works once on a particular initial memory.

`deploy` separately requires one machine profile and one program world, and retains the trace property for every operation. A caller that chooses different services from different replies can make different calls. The theorem does not promise equal traces for those plans. Binding two services into one world and testing the drivers remain separate obligations in the [registration](prereg-machine-relay.md).

## Freeze

The supplier pairs exist. These SHA-256 digests precede assembling the new five-entry images.

| File | SHA-256 |
|---|---|
| `RelayClient.lean` | `1bc68887e98f5104e6c79b0d958ba5bf70a2bab24bdf69af647a6301eef58143` |
| `RelayClient.olean` | `d9e09931241cadfee4163b90fa00b70c3ba6d2b390df25624f53c79b20fdaa59` |
| [relay_native.py](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/relay_native.py) | `5c436f1457fe33d8e4aa377b4dc19272228fa7796c09c0fe26de5b51b29be259` |
| `client.c` | `67f3782b20864b7b6a3fdc57b61e792ad597da5951d7ab4c4524a344b479a6d3` |
| Linux x86-64 `trial` | `db161dc97e8e1ed77d8097a7ebbb6a640ad069a01ddec87c31385a74cc170867` |
| Apple silicon `trial` | `104223106261eee1ef95dcdc6a8682bb020fc0561e8926d36a9c48196c099512` |

Both hosts compiled the same Lean module. The two axiom reports use only standard axioms. In another test, removing `Joint`, `Implements` and their proofs from a disposable copy of the earlier definitions left this proof intact. Nine changes broke the intended proofs, including losing the payload, using the register after start, feeding the wrong cell, keeping the wrong cell live and dropping the common world. The first proof used too narrow a simplification for `0 XOR x`; ordinary simplification settled it.

Build the [original session client](results-session-client.md#frozen-inputs) first. From the root:

```sh
(cd proof-core && lake env lean -R ../paper/EXPERIMENTS \
    -o .lake/build/lib/lean/RelayClient.olean ../paper/EXPERIMENTS/RelayClient.lean)
python3 paper/EXPERIMENTS/relay_native.py DRIVER
```

The driver checks the transfer result against its expectation only after feeding the actual byte. It uses the earlier loader and cell guards. Compiling this C program is not a proof about its instructions or the physical dispatch.
