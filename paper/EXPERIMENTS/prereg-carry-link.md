# Use the carry already in hand

Base `2e2d985`. In the [return-position experiment](results-case-start.md), the query in `red` asked whether column 223 was 1. At the place where a proof can divide, there were only 198 columns. But the machine had already **selected on a carry**. Can we prove that this existing value answers the mathematical question?

## Fixed case

Use the saved final x86-64 Sol X25519 program of [the pilot](replay-pilot-c335-ode2-x25519-unlock.md), source SHA-256 `7861c9bbd9801003baef8351b485d938193f092e6bfb1a7d7743c40b497097b7`. Keep the original import and contract `o4n5hagpni5crat3xjqy4lnz5y3dkcafrxsvnwkjgth2bd7f2i6q`. This is historical evidence; the [specification interface discrepancy](results-swap-carrier.md) still stands. Do not change any source, instructions, helper promises, verifier, rule or active task.

Freeze the following x86-64 snapshots by SHA-256. The declaration header contains the earlier functions' evidence through `for h5`, with no decisions for `red`.

| Input | SHA-256 |
|---|---|
| Object | `16918167dffd29d359c30bdac801204b9df957549747424a132e570074e30d80` |
| Decoded statement | `c8d92831732343ddea0369cb09244eb28051fa8bf5f4b4fe681d7c577df268b5` |
| Declaration header | `e19f47385ee2a8b8c19b60c3b61ebedf5f07b6a60375534d88b0cb88ad268a9a` |
| Earlier body to the first failed comparison | `03341c75d8420ff113269ae57af7f78a5b012dc734b1db501f359c9f34568501` |

## Test

The helper `fold` takes five arguments `s0..s4` and promises five remainders and a carry, the sixth value of `fold1_w`. In `red`, the first argument is `y0 + 19` and the rest are `y1..y4`. The test in `red_pack` uses the same nested `c51` applications. Try opening the sixth promise before the guard. When a number is needed, try to match a value already obtained by the machine rather than compute the guard again. Match the four result words to the appropriate call of `pack_limbs`. Do not assume a bound or identity just because the terms look similar. Use only ordinary evidence.

1. Replay the original comparison. Start the directed attempt with the same earlier functions and no decisions for `red`. The experimenter may inspect replies, choose the order of openings, and supply a schedule for this fixture. Keep the final repeatable attempt separate from exploration. Count every incremental request including the first, with at most 2,048 per attempt. Do not divide on a result that comes into existence only after the return proof starts.
2. Predict that the earlier carry settles the first guard. Try to finish `red` on every path. If a held value cannot be reached, report the first missing connection, not just the last attempted arithmetic goal. Withhold the carry link and deliberately substitute a different word as separate controls. Distinguish a failed construction from a rejection of a completed certificate.
3. For a function claim require both ordinary verifiers on the prefix through `red`, retaining every definition and checking all prior functions too. Require both to reject altered evidence. Only if the x86-64 prefix succeeds, try transferring the argument to AArch64 by compiling the same source and collecting its own earlier evidence. Report the actual state on each machine. Neither a successful prefix nor two builds of one submission constitute a new pilot success or verification of all X25519.

No timing or automation claim. The commit also registers two fresh bug reviews of the return case work.
