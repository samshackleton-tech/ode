# When can Bob get his old state back?

Bob is hashing a message on his own machine. Alice supplied an implementation that keeps the last 1,024-byte chunk. Dave supplied one that keeps just the last 64-byte block and its chaining input. Bob can [move from Alice’s implementation to Dave’s](results-blake-block.md) at any point.

He asks to go back after 65 bytes. He no longer has the original input. Can he get exactly the state Alice’s code would have at the same point?

**Not for every message. But after 960 more bytes he can.** He can keep asking for digests while he waits. The first byte of the next chunk completes the handover. We proved that no procedure can guarantee exact restoration one byte sooner, even if it knows all the new bytes in advance.

## The rule

Both implementations count the earlier chunks and keep the same stack of chaining values. What differs is the current chunk. The whole-chunk state contains its bytes. The compact state contains just the final block, the chaining input to that block and the number of preceding blocks.

Fix the starting words and mode. For a message of length `n`, let `r` be the number of bytes in the current chunk. A full chunk stays current until the next byte arrives.

```text
r    = 0 if n = 0, otherwise 1 + ((n − 1) mod 1024)
wait = 0 if r ≤ 64, otherwise 1025 − r
```

Here is the earliest guaranteed switch for several requests. The last column counts all the bytes Bob has fed by the time the switch finishes.

| Bytes at request | Bytes to wait | Bytes at completion |
|---:|---:|---:|
| 64 | 0 | 64 |
| 65 | 960 | 1,025 |
| 1,023 | 2 | 1,025 |
| 1,024 | 1 | 1,025 |
| 1,025 | 0 | 1,025 |
| 1,088 | 0 | 1,088 |
| 1,089 | 960 | 2,049 |

The [procedure](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeMove.lean) copies the stack, count and remaining bytes if the entire current chunk fits in the block. Otherwise it keeps using Dave’s code. On the first byte of the next chunk, Dave’s code combines the previous chunk into the stack exactly as Alice’s would. The new pending chunk consists of that one byte, so Bob can switch. If the byte arrived in the middle of an update, Alice’s code handles the rest.

`Tracks.live` proves that every adaptive continuation works during the handover. `after` identifies the exact state after every extension. Bob need not know how long the next update will be. Waiting counts **bytes**, not calls. Queries and empty updates do not bring the switch closer.

The agreement limits the total input to fewer than `M = 2^64` bytes. The last request length that permits a guaranteed exact return is `M − 960`. At that point the current chunk has 64 bytes. For each of the last **959 legal lengths** the next chunk would start at length `M + 1`. Bob can still get answers. He cannot feed enough legal input to force an exact return.

## Why no procedure can beat it

Suppose the pending chunk has at least 65 bytes. Fix all the earlier chunks, the first byte of this chunk and every byte after its first block. Vary the other 63 bytes of that block.

That gives 504 bits of choice. In the compact state the only field that can vary is a chaining value of 256 bits. Two different histories must therefore give exactly the same compact state. The whole-chunk states still contain the different bytes.

Now append the **same** bytes to both histories. Up to and including the end of this chunk the whole-chunk states still differ. A procedure given the same compact state, length, parameters and new bytes in both cases cannot return two different states. At the next byte the whole-chunk states become identical.

[BlakeRestore.meeting](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeRestore.lean) proves the stronger statement: at each length with a positive wait, **the same pair of histories defeats every early switch**. Their whole-chunk states agree if and only if the extension is long enough. Yet no adaptive plan of updates and queries can ever tell them apart. The proof does not find such a pair or assume any security property of compression.

There is an exact connection to space. With the [same accounting](results-blake-block.md) as before, the compact state saves space **if and only if** immediate exact restoration cannot be guaranteed. This is a theorem about these two representations, not a universal price of compression.

## What if Bob only wants the right future answers?

The [client agreement](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeClient.lean) asks for correct answers, not the contents of a particular buffer. We gave the **same whole-chunk code** two interpretations:

* [The original interpretation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeFeed.lean) requires the actual pending bytes. `original` proves that it determines the entire whole-chunk state, including the stack.
* `ByBlock` requires that converting the whole state to compact form gives the correct compact state. This also suffices for initialization, update and query. `coincide` proves that the two interpretations agree on every state at exactly the lengths where immediate restoration is possible.

Under the second interpretation, a mathematical transfer exists at **every** length. For each reachable compact state, choose one input that leads to it. Use the whole-chunk state for that input. The length is right and every future plan gives the right answer, even if the chosen input is not Bob’s.

`representative` uses classical choice. **It supplies no algorithm for finding that input.** The executable procedure above makes no such choice. It waits until the missing bytes no longer matter even to the original interpretation.

For Accord this is the distinction between a supplier’s proof and Bob’s entitlement. A stronger interpretation may help Alice prove her code. It does not make restoration of that representation part of the agreement. If Bob needs that operation, he must ask for it.

## Replay

Use the selected `c2sp/BLAKE3` directory from the [registration](prereg-blake-handover.md). From the repository root:

```sh
python3 paper/EXPERIMENTS/blake_stream.py "$REF"
```

On each host the [trials](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeTrials.lean) requested 106 handovers: the 35 official lengths for hashing, keyed hashing and key material, plus the derivation context. Of these, 58 switched immediately and 48 waited. We used the first reply to choose further input. We compared the states at the switch and after a single update extending 64 bytes past it.

In each delayed case we also tried a wrong conversion one byte early: we gave the whole-chunk code just the last 64 bytes as if they were the entire 1,024-byte chunk. All 48 trials gave a different 32-byte answer. Those differences are observations. The impossibility proof concerns the exact state, not the probability of a different digest.
