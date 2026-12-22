# Two correct handovers that fail in sequence

A checksum starts at zero. Transfer it twice before feeding a single byte. The answer is now **one**.

Both transfers meet the [single-handover law](results-transfer.md) for every input prefix and suffix. The mistake is in composing their proofs. The first can produce a state that works perfectly for ordinary use but that the second never promised to accept.

## The extra bit

The first and last services store the checksum directly. The middle service, `spareCopy` from [the earlier study](results-xor.md), stores a bit and a byte. It starts at `(0, 0)`. An update leaves the bit alone and XORs the input into the byte. A query returns the byte.

1. **Transfer in.** Take the old checksum `x` to `(1, x)`. It gives correct answers after every possible sequence of further inputs. But no sequence starting at the middle service’s own initialization ever sets the bit.
2. **Transfer out.** Copy the byte if the bit is clear. If the bit is set, flip the low bit of the byte. This transfer works on every state reached from the middle service’s initialization. It works after any number of inputs, and subsequent results remain correct.

Put them together: `0 → (1, 0) → 1`. [TransferCases.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/TransferCases.lean) proves correctness of each move and proves the failure of the composition. Even inserting the identity between them fails the test of working between arbitrary neighbors. Leaving storage alone cannot reconcile two different assumptions about it.

A different middle service, `spare`, makes the distinction between the first query and later ones concrete. With its bit set, updates do nothing. The same transfer in gives the right first answer for every prefix. But transfer after the empty prefix and feed `1`: the answer is still 0.

## The exact condition for this pair

`common` is a general result for two handovers and a correct middle service. Require each handover to work by itself, and both together with any inputs before, between and after them. This holds **if and only if** there is a single relation for the middle service that:

- satisfies its initialization, update and query laws;
- includes the result of the first transfer from every ordinary source state;
- permits the second transfer from every related state, preserving all future answers.

For necessity, relate a state to `x` if ordinary use gives the right future answers from `x` **and** switching out after any further inputs also does. The individual promises and the joint promise establish all three conditions. For sufficiency, follow that same relation across each input in the middle. `no_common` proves no such witness exists for the failing pair.

There are two repairs. Change the exporter to copy the byte regardless of the bit. Now the first move and this particular exporter work together, even though the first move still fails with other exporters. Or keep both transfers and insert **ask, start, feed the answer** on the middle service. This resets the bit without changing the checksum. `bridge` proves a general version: a transfer meeting the stronger `Between` condition can repair a pair either immediately after entry or just before exit. Any number of inputs in between is allowed.

## When storage is exactly one byte

For the [three earlier encodings](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorSuppliers.lean), `only_map` proves that every correct transfer computes the same function as the three-call method. It need not use those instructions. Copying the stored byte works for every input only when the two encodings agree.

Each cell counts the single-byte inputs for which the next query is correct after a **raw copy**, out of 256. Sending the mathematical answer instead gives 256 in every cell.

| From / to | Direct | Complement | Rotation |
|---|---:|---:|---:|
| Direct | 256 | 0 | 2 |
| Complement | 0 | 256 | 2 |
| Rotation | 2 | 2 | 256 |

The accidental matches are 0 and 255 between direct and rotation, 85 and 170 between complement and rotation. Trying one more input in every case gives 512 correct continuations for each cell with two matches. A successful example is not evidence of a general right to copy. `too_small` also rules out a message with only 255 possible values as the sole way to hand over the checksum.

## Reproduction

The [generic proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Transfer.lean) was frozen at `e6f6f9f` before these cases. Build it and `XorSuppliers` as in the [transfer](results-transfer.md#freeze-and-scope) and [checksum](results-xor.md#reproduction) receipts. In `proof-core/` run:

```sh
lake env lean ../paper/EXPERIMENTS/TransferCases.lean
```

Both hosts retained the frozen module and printed the same nine rows. After the names, the counts are immediate and next answers for a raw copy, then immediate and next answers for the three-call method. An independent calculation checked all 1,184,256 observations and detected four changed counts. All 16 axiom reports use only standard axioms. Eleven changes broke the intended proofs. In the first draft Lean needed the definition of the pair made explicit to distinguish the bits, and a proof about querying a byte rather than definitional equality with `0 XOR x`. Neither fix changed the model. This is still a mathematical result, not a test of a machine handover.
