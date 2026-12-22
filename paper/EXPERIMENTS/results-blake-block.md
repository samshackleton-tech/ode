# Byte 65 changes what Bob can throw away

Bob has fed 64 bytes to a BLAKE3 session. If he asks for a digest now, the block is both the first and the last in its chunk. If he feeds one more byte, it is no longer the last. The compression flags differ. Asking for a digest does not settle which computation Bob will need next.

The [whole-chunk implementation](results-blake-stream.md) keeps up to 1,024 input bytes between calls. We proved that Bob can change to an implementation that keeps at most **64 input bytes**, even in the middle of an adaptive computation. He can do it using just the running state and the session parameters. He need not find the original input or send it to either supplier.

The maximum retained payload falls from **2,751 to 1,824 bytes**. At some lengths the new implementation actually holds more. Here is how both statements can be true.

## What changes at a boundary?

Within the current chunk, let `r` be the number of bytes received. Keep the last block even if full. Here `done` counts the full blocks before it.

```text
done = floor((max(r, 1) − 1) / 64)
kept = r − 64 × done
```

In addition to the `kept` bytes, save the eight 32-bit words that will enter the compression of this block. At the beginning of the chunk these are the starting words. As soon as byte 65 arrives we can compress the first block without the end flag. The first eight words of the result become the chaining input to the second block.

The table counts retained input and chaining values, including the stack of earlier chunks. It charges 32 bytes for the current chaining input even when it equals the starting words. It excludes counts, fixed parameters, capacity, bookkeeping and temporary space during a call.

| Total input bytes | Whole-chunk payload | Last-block payload |
|---:|---:|---:|
| 0 | 0 | 32 |
| 64 | 64 | 96 |
| 65 | 65 | 33 |
| 128 | 128 | 96 |
| 1,024 | 1,024 | 96 |
| 1,025 | 33 | 65 |
| 8,192 | 1,120 | 192 |
| 8,193 | 33 | 65 |

The earlier stack is the same in both implementations. The new one saves `64 × done` bytes of input and pays 32 bytes for the chaining input. So it uses less **exactly when the pending chunk has more than 64 bytes**.

## Fifteen peaks

There can be at most 54 chaining values on the earlier stack. The [tree proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeTree.lean) shows that all 54 occur together only when the number of earlier chunks is `2^54 − 1`. This leaves room for 1,023 bytes of the final chunk before the input limit.

The new maximum is therefore

```text
  1,728   earlier chaining values (54 × 32)
+    32   chaining input to the pending block
+    64   a full pending block
-------
  1,824   bytes
```

Exactly 15 lengths attain it: `2^64 − 1024 + 64 × j` for `j` from 1 through 15. At the largest legal length, `2^64 − 1`, the pending block has only 63 bytes. The payload is then **1,823**. [BlakeCompact.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeCompact.lean) proves the bound, both directions of the equality criterion and existence at each peak, without evaluating those enormous messages. These figures describe this representation, not a minimum for streaming BLAKE3 or a measurement of allocated memory.

## Why a running session can move

`pack` keeps the count and the stack. It compresses the earlier blocks of the pending chunk, then saves the chaining input and the last block. Both implementations answer a query from the root and keep their state as it was. For this pair, two equalities suffice:

```text
pack(update(s, bytes)) = updateBlock(pack(s), bytes)
root(s)                = rootBlock(pack(s))
```

[BlakeBlock.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeBlock.lean) proves the step inside a chunk against the loop in the [selected one-shot definition](prereg-blake-stream.md). It accounts for the absolute chunk index, little-endian words, padding and flags. It recovers all five inputs to the last compression. At the next chunk boundary the two implementations consequently push the same chaining value and make the same joins.

`BlakeCompact.live` proves that **every adaptive continuation** gives the same result whether Bob continues in the old state or changes to the new one. This includes feeding an earlier reply back as input. The [original client](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeClient.lean) and [original supplier](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeFeed.lean) have not changed. The extra equality about `pack` is what justifies a live transfer; the common client agreement alone did not promise one.

## One difference a digest misses

We added one to the counter on the last chunk’s node, leaving the earlier block compressions alone. On every single-chunk input in the official vectors the node changed but the output did not. At the root the output block number **replaces** the chunk counter. [BlakeTrials.rootCounter](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeTrials.lean) proves this for every output length. Below the root the chaining calculation uses the chunk counter.

Here are comparisons with the correct 32-byte hash on the 35 official input lengths. The last column gives the first difference in that set.

| Change | Different answers | First length |
|---|---:|---:|
| Close a full last block too soon | 13 | 64 |
| Remove the end flag | 35 | 0 |
| Change the last chunk's counter | 18 | 1,025 |
| Discard a partial last block | 21 | 1 |

These are tests, not an assumption that changing compression inputs must change the digest.

## Replay

Use the `c2sp/BLAKE3` directory from the [registration](prereg-blake-handover.md), as in the earlier streaming study. Run from the repository root:

```sh
python3 paper/EXPERIMENTS/blake_stream.py "$REF"
```

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/blake_stream.py) checks the selected files and builds a fresh Lean project. Both hosts reproduced 105 official answers of 131 bytes. Three suppliers for hashing, three for keyed hashing and all nine pairings for the two phases of key derivation gave 525 feedback comparisons per host. These are executable models and proofs, not machine-code or speed results.

[Going in the other direction](results-blake-handover.md) poses two different questions. Can Bob get back the exact bytes the whole-chunk implementation would still hold? Does he even need those bytes to get all the right future answers?
