# Count BLAKE3 chunks without a 65-bit addition

Base `2fa4680`. Take a scalar operation out of the [streaming proof](results-blake-stream.md) and ask for actual machine instructions. BLAKE3 rounds up the number of chunks, counting one even for an empty message. At the next level it uses the same convention for the number of blocks in a chunk. The mathematical expression adds a constant before dividing. A 64-bit machine addition need not give that sum.

## Commissions

Use the [same independent definition](prereg-blake-stream.md) and the same `BlakeClient.lean`, `BlakeTree.lean` and `BlakeFeed.lean`. Test both widths below. The caller takes any `u64` byte length `n` and returns a full `u64`. The supplier takes a byte index `i` with `0 ≤ i < 18446744073709551615` and returns a full `u64`. The columns give exact mathematical results, not instructions. Right shifts divide by the corresponding power of two, rounding down.

| Unit in bytes | Supplier result | Caller result |
|---|---|---|
| 64 | `i >> 6` | `if n == 0 { 1 } else { (n + 63) >> 6 }` |
| 1,024 | `i >> 10` | `if n == 0 { 1 } else { (n + 1023) >> 10 }` |

Use the C calling convention on x86-64 and AArch64, at most 16 stack bytes for the caller and zero below the entry stack pointer for the supplier. Keep the argument out of the instruction and address trace. No buffer effects, read-only data or mathematical definitions in the files. Give the block-count function the full word domain even though a BLAKE3 chunk contains at most 1,024 bytes. The number of **output** blocks of an extendable output is a different question at length zero.

## Caller first

1. Establish the numerical connection to `Blake3.blockCount`, the number of leaves in `Blake3.blake3` and the count of earlier chunks in `BlakeFeed.Represents`. Identify exactly where rounding up by a wrapping addition gives a different answer. Use the entire word domain, including zero and the largest word.
2. Bob selects the index `max(n, 1) − 1`, calls the supplier once, and adds one to the result. Prove the exact image of that index. For this plan, which numerical answers can the caller afford to leave to the supplier? Distinguish the requirements on the reachable indices from the spare word.
3. Use only the [laboratory signature mapping](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/contract_first.py). Freeze the four canonical contracts and IDs, sources, caller objects, decoded statements, call targets and conditional proofs. Seek one caller instruction sequence per architecture. Check the resulting promises against the chosen mathematics and prove the caller conditional on the supplied service. An ordinary complete audit must stop on the external symbol. No supplier bodies, stand-ins or evidence until these results are published.

## Delivery

Seek two different implementations of each supplier. In particular, can they disagree at the spare word? Check their original instructions and proofs separately against the selected IDs. Bind them to the saved callers with no new proof search for the caller and none at receipt. Check all code, padding, call relocations, symbols, contracts and proof sections. Audit the complete deliveries with both ordinary verifiers. Seek a proof of the service from the separate evidence and the earlier conditional proof, and a common model trace for each fixed placement over the entire caller domain.

Check zero, unit boundaries, powers of two, both ends of the overflow interval and the largest word. Compare correct deliveries on matching processors with mathematical expectations. Keep any arguments outside the supplier domain and any changed or failing programs in the model only. Try the straightforward wrapping calculation as a negative control and seek a legal contrary return, not just a refusal. Check mismatched expectations, bindings and evidence. Distinguish mathematical, decoded, file and hardware results.

Use ordinary Ode 2.0, with proof caching off. No new lowering, verifier rule, contract syntax, production import path, BLAKE3-Servil changes, performance measurement or live model trial. A proved count does not prove an implementation of the hash.
