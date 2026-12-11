# What blocked the ten final attempts in Pilot C335?

One X25519 implementation needed a better proof search, not a different program. The last source Astra produced for x86-64 now gives **`shown` on both architectures**. Both native runs passed 26/26 cases. The separate source Astra wrote for AArch64 still has **`no proof found`**.

This was an offline replay. It does not change the [pilot result](results-pilot-c335-ode2-x25519-unlock.md): **2/12** in 57 rounds. The [prediction](prereg-pilot-c335-ode2-x25519-unlock.md) failed. Compiling one saved source twice is not two independent model successes.

## What the two verifiers established

At `00c8fd6` we replayed all ten final sources that had failed, each on its original target, with `ODE_PROOF_CACHE=0`. We also compiled the x86-64 X25519 source for AArch64. We did not edit that source. We checked the object and certificate against the contract ID in [the task](tasks/x25519.json), not an ID read from the object. Lean and Rust checked the same certificate for each target. Repeating those two builds at `1ac18f0` gave identical object and certificate bytes for each target.

Each row describes the full `x25519_scalarmult` export and its local functions. The code column counts `.text` only. The last column reports a test on the matching processor, not a proof or a speed measurement.

| Target | Functions | Instructions | Code bytes | Proof bytes | Lean | Rust | Native run |
| --- | ---: | ---: | ---: | ---: | --- | --- | ---: |
| x86-64 | 24 | 1,566 | 7,497 | 1,570,113 | `shown` | `shown` | 26/26 |
| AArch64 | 24 | 1,618 | 6,648 | 2,015,064 | `shown` | `shown` | 26/26 |

Both audits covered all of `.text`. The contract gives a 3,072-byte stack budget and permits the trace to depend on no input. The conclusion concerns [the task specification](tasks/x25519_spec.ode); it does not establish that the specification itself is the right one.

These are BLAKE3-256 digests of the saved source, the expected contract, and the four files checked. The source and certificates are experiment artifacts, not part of this report.

```text
source         hjvf6tz5yoxoqz6ydonfwe5begru2tmritemnt7hiqzyyp2q5hra
contract       o4n5hagpni5crat3xjqy4lnz5y3dkcafrxsvnwkjgth2bd7f2i6q
x86-64 object  56yqc67cvk3crsg6k7vo2vns765a2ag5am3ud7dgtggadbcw4lxq
x86-64 proof   2hs2qy4sxkyo3uifjo6yck3fpd4hjpynmq3xivazzwcpo5mz2ina
AArch64 object kdvrftzanh4r4y4j2tzvckqgy5gkqbc5yvujstsgcsqipexxkx2q
AArch64 proof  b72hwixlshjbsj632fjsncfpexvhxqi2q2tpoqhqb4t3stcrarjq
```

## What changed

Consider a helper that writes a word and a caller that reads the same word back. Expanding the read into eight byte expressions can hide the fact that the caller already knows the word. `c85608f` recognizes the exact little-endian sum over a sequence element. It requires matching width, alignment and bounds. The Lean proof reconstructs the element from the bytes; Rust independently recognizes the expression. Neither uses the reader's name as evidence. This cut the failing `normalize` comparison from 1,250 inequalities to 434, but did not prove it.

`00c8fd6` made the prover try the call arguments it already held before expanding their arithmetic. That closed `normalize` and `nz`. `1ac18f0` let it follow the other end of an existing equality and keep a proof that closes without a further step. The separate AArch64 `scaled` obligation then took 19 queries. [Tests 26–31](../../lang/test_ode2.py) exercise these changes and the arithmetic and search regressions found during replay.

## Where the other nine sources stopped

Each row below means **`no proof found`**, not a counterexample. Line numbers refer to the saved source. Changes to a guard or invariant in a diagnostic probe are separate experiments, never part of a pass. The locations include follow-up replays at `1ac18f0` and `f544b3b`.

| Task | Model and target | Evidence from replay |
| --- | --- | --- |
| X25519 | Astra, AArch64 | After `scaled` at 252, `runladder` at 365 reached the 6,000-query limit on the loop back-edge. A bit in `0..1` did not settle the comparison with 1. |
| X25519 | Sol, x86-64 | `red` at 118 selects on a carry read from a frame. Search did not connect it to the carry computed from five input limbs in `red_pack`. |
| X25519 | Sol, AArch64 | `norm` at 104 reached a comparison between the first remainder and the remainder after adding 19 times a carry. The failed match does not imply those values must agree. |
| Frame decode | Sol, x86-64 | The join at 279, not `materialize` at 290, needs the header position while interpreting `blks_pack`. Naming the position and carrying its equality and bound moved the failure to the output-copy loop. |
| Frame decode | Sol, AArch64 | `checksum` at 395 needed `start <= 256` at the byte call. Repeating this bound and its relation to the header across loops and joins exposed a separate payload condition in the eight-byte loop. |
| Huffman | Astra, x86-64 | `weights` at 50 has `p <= src.len`, not the strict bound for `src[p]`. Testing the end position explicitly moved the failure to the next indexed read at 60. |
| Huffman | Astra, AArch64 | `header_ok` at 39 needs four bytes for format 2 and five for format 3. Explicit size guards moved the failure to `weights`, at `src[t]`. |
| Huffman | Sol, x86-64 | `compressed_size` at 39 took a short-input exit while the format could still be 2 or 3. Checking format 2 first moved the failure to `parsed_weights`, at `src[tp]`. |
| Huffman | Sol, AArch64 | `symbols` at 288 needs a decision about `w <= 11` while assuming the conditional `zhl_sorted_sym` invariant. The guard has not run yet. Reordering the guard did not fix it. |

The last row exposed a diagnostic error. The tool blamed `decreases 13 - w - found`, although `w + found <= 12` already implies the measure is positive. `f544b3b` reports the exact invariant at the loop head or join, before attributing any failure to the measure. The [CLI test](../../lang/test_ode_tool.py) distinguishes those cases on both architectures.

The replay gives a reason to keep the proof-search changes. It gives no estimate of how often a fresh model will produce code that passes. No further live run is part of this report.
