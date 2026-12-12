# A question the prover can skip

The [search view](results-search-view.md) showed the prover repeatedly asking to use `t each` while trying to establish a scalar return. This tag requests a pointwise proof about a written range. The two inputs of `changed` are bits and its result is a number. It has no such range.

The prover already reads the statement for the current function. If there is no written-range `ensures` record, the return rule cannot reach `symEnsureRangeEquiv`, the only consumer of `t each`. A scalar `returns` record, a word-level `ensuresw`, or an output of another function does not qualify. The prover now skips that attempt. This does not change any rule in either verifier.

## Results

The [registered prediction](prereg-each-probes.md) was that at least half of the 812 probes would disappear. **576 disappeared (70.9% of these probes, not of all search work).** For each pair of builds, the remaining recorded events, including their arithmetic charges, matched in order. The objects and certificates matched byte for byte, and both verifiers gave `shown` against the original expected contracts.

The table counts queries ending at a pointwise probe, before and after the change.

| Program | x86-64 | AArch64 |
|---|---:|---:|
| Recovered X25519 | 0 → 0 | 0 → 0 |
| Reference X25519 | 8 → 0 | 8 → 0 |
| Zstandard frame | 6 → 0 | 6 → 0 |
| Zstandard Huffman | 378 → 104 | 406 → 132 |

Across the eight builds, total queries including trimming fell from 72,853 to 72,277. The arithmetic charge stayed at 308,525,176 units. The fact-inspection charge went from 12,666,560 to 12,665,984 units. These are deterministic work counts, not timings. The remaining 236 probes were in `decode_one_stream` and `zhl_write_out`. They all stopped on the proposed prefix, but both functions have output obligations. This experiment does not establish that all probes there can be removed.

For the small examples, on each ISA, `adjust` went from 35 requests to 30 and `either` from 72 to 66, including trimming. Both retained the same proofs. `changed` went from 14 to 8 requests and still gave **no proof found** at the same comparison. Its machine code was identical. The four-case proof designed by the cOder still works.

## Why not delete the pointwise operation?

The two structured-output controls in `lang/test_ode2.py` test 15 each retained one `t each` in their accepted certificate on each target. Disabling all pointwise attempts made both controls fail on both targets. The loop stopped at `need same` and the heterogeneous structure at `need below`. Removing only the new restriction brought back the pointless probes on all six scalar controls.

A separate review found that an application passing the same report dictionary to two `pack_verified` calls could see the first search again if the second call stopped on a concrete counterexample before proof discovery. The packing entry points now clear the report at entry. The [tests](test_search_view.py) also check the complete query count across a quick stop and several join retries in the full pass, and keep a written-output example where the selected diagnostic differs from the final guess.
