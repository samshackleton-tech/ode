# A right answer from a wrong chunk count

Bob has fed 1,025 bytes to a BLAKE3 implementation that keeps only the last block. He wants to [restore the state of one that keeps the last chunk](results-blake-handover.md). How many more bytes does he need?

**None.** The current chunk has just one byte, so Bob still has every byte he needs. His calculation asks a counter how many chunks the message occupies. The correct reply is two. What if the counter says one?

## Two ways to get zero

Here is the [calculation](prereg-delay.md) for a message of `n` bytes. The counter counts at least one chunk, even for an empty message. A full chunk remains current until another byte arrives.

```text
q    = chunks(n)
base = (q − 1) × 1024
r    = n − base
left = 1025 − r
wait = 0 if r ≤ 64, otherwise left
```

With a correct count, `r` is the number of bytes in the current chunk. If those bytes fit in the last 64-byte block, Bob can switch now. Otherwise he must reach the first byte of the next chunk.

Here are the two replies on either side of the first boundary. Every subtraction and multiplication in all four rows gives a result between 0 and `2^64 − 1`.

| Bytes fed | Reply | `r` | `left` | Wait | What happened? |
|---:|---:|---:|---:|---:|:---|
| 1,024 | 1 | 1,024 | 1 | 1 | Right count, right wait |
| 1,024 | 2 | 0 | 1,025 | 0 | Switch one byte too early |
| 1,025 | 1 | 1,025 | 0 | 0 | Wrong count, right wait |
| 1,025 | 2 | 1 | 1,024 | 0 | Right count, right wait |

At length 1,025, a reply of one makes `r` too large to describe a chunk. The caller takes the other arm of the selection. It returns `left`, which is **also zero**.

## All the alternatives

[DelayMath.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayMath.lean) proves this classification for every length from zero through `2^64 − 1` and every proposed reply. It requires both arms of the selection to be safe to compute.

* The promised count always works. It gives the actual pending size and exactly the [least delay for guaranteed restoration](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeRestore.lean), at most 960 bytes. The delay is still a distance when Bob cannot legally append that much input.
* At length `1024 × k`, a reply of `k + 1` also fits the arithmetic. It gives a wait of zero instead of one.
* At length `1024 × k + 1`, a reply of `k` also fits. It gives the correct wait of zero.

In both exceptions, `1 ≤ k < 2^54`. Every other departure from the promised count makes at least one operation fall outside the word range. To see why the two lengths come in pairs, note that `r` must lie between 0 and 1,025 inclusive. Changing the reply by one moves `r` by 1,024. Only the pairs (0, 1,024) and (1, 1,025) fit.

The first two chunks illustrate a distinction that matters for Accord. **The right wait alone does not identify the count the caller used.** If Bob also requires `r ≤ 1024`, then safe arithmetic and the right wait force the exact count. Neither observation changes what the commissioned counter must deliver.

This proves the mathematics, not the machine code. On both x86-64 and AArch64 the prover stopped at the test of the argument against zero in the counter’s promise. The [caller and delivery study](prereg-delay.md) requires a separate proof of the caller before bringing in a binary supplier.

## Replay

Run `lake build SoundTop` in `proof-core` first. Set `REF` to the absolute path of the [selected BLAKE3 specification](prereg-blake-stream.md). From the repository root:

```sh
cd paper/EXPERIMENTS
python3 -B - "$REF" <<'PY'
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from blake_stream import HERE, HANDOVER, select, stage, build

core = HERE.parents[1]/'proof-core'
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    select(Path(sys.argv[1]), work)
    stage(HERE, work, 'prereg-blake-handover.md', HANDOVER)
    for name in ('Blake3', 'Theorems', 'BlakeClient', 'BlakeTree', 'BlakeFeed'):
        build(core, name, work)
    for name in ('BlakeBlock', 'BlakeCompact', 'BlakeMove', 'BlakeRestore', 'DelayMath'):
        build(core, name)
PY
```
