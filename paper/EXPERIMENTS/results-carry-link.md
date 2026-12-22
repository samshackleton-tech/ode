# The carry was already there

Both ordinary verifiers gave **shown** through `red`, the sixth function of the saved x86-64 Sol X25519 program. No instruction, definition or helper promise changed. The decisive move was to open the promise **about the carry the machine used**, before asking which value the mathematical calculation returns.

This is a proof of a prefix of a decoded statement. It is not a successful audit of the entire program. We used the [registered snapshots](prereg-carry-link.md) with their original contract identity. The [interface discrepancy](results-swap-carrier.md) remains a separate issue.

## The computation and the argument

A field element here has five limbs `y0` through `y4` in base `B = 2^51`. To reduce it, add 19 at the low end and see whether the result carries out of the high end. The mathematical definition computes these quotients:

```text
c0 = (y0 + 19) / B
c1 = (y1 + c0) / B
c2 = (y2 + c1) / B
c3 = (y3 + c2) / B
c4 = (y4 + c3) / B
```

Division here discards the remainder. If `c4 == 1`, pack the five remainders. Otherwise pack the original limbs. The machine program calls `fold` once and `pack_limbs` twice. Here is the decision for the first of four output words:

```ode
let c = t.c
out.w0 := select(c == 1,a.w0,b.w0)
```

At byte offset 111 the first conditional move selects the word. The proof already has the distinction between `c == 1` and `c != 1`. The return at offset 198 must justify the selected word against `red_pack`.

The missing step was supplied by `fold` itself. For its sixth output, `t.c`, the helper promises `fold1_w(y0 + 19, y1, y2, y3, y4, 5)`. Open that application. Its definition computes the first four quotients and **refers to** the final division. Keep that last application as the description of the value already in hand. Now open `red_pack`. Where it needs the last quotient, use the value held for that very application. The comparison is the machine's own question again.

The proof also has to connect the words, not just the guard. In the first case, keep the five inputs of the selected pack as values of `fold1_w` and expose the remainder each denotes. Match these to the five arguments of the mathematical pack. In the second case the arguments are the original limbs. The saved disequality is enough there: the proof need not replace “not 1” by a guess that the carry is zero.

## Isolating the missing equality

Separate trials stopped at the first guard, before exposing either packed word. The table counts available arithmetic facts, not proof items. Column 133 is the carry that the conditional move tested. Column 206 is a new quotient in these shorter trials. Column numbers refer to a particular replay; the longer [original failure](results-case-start.md) reached column 223 instead.

| Treatment of the helper promise | Guard | Facts | Local decision |
|---|---|---:|---|
| Omit the link and compute the quotient | `v206 == 1` | 422 | no proof found |
| Expose the link and compute the quotient | `v206 == 1` | 424 | equal |
| Expose the link and reuse the value | `v133 == 1` | 418 | equal |

The first two questions and all 422 original rows matched exactly. Here are the only two additional rows, expressed as inequalities:

```text
v133 - v206 >= 0
v206 - v133 >= 0
```

Together they are the missing equality. Reusing the value avoided creating the last quotient and remainder at all. Independent prefix replays reported the same column, its origin in `fold1_w`, and the same test at offsets 111 and 198. The completed proof uses the third route; the first two trials measure only the local question.

## Evidence and limits

The automatic quick and full passes used 222 and 287 requests respectively in `red`, exhausting their arithmetic allowances. The directed recipe started with the earlier five proofs and no evidence for `red`. It passed four folded words by request 76 and finished both cases in 114 requests. The body has 113 items: 96 decision tags and 17 arithmetic groups containing 120 steps. It occupies 48,458 bytes. There is no return division. Both verifiers checked the whole prefix through `red`, including the 56 instructions in its 199 bytes. The 148,625-byte prefix reproduced exactly on a second run.

The 114 requests do not measure the work of discovering the recipe. Twelve exploratory probes and runs used another 526 requests. The repeatable comparison and negative controls use 52 further requests per run, plus two location replays. Withholding the link left the first comparison pending. Substituting the adjacent limb in the complete evidence instead asked for an argument equality that the evidence did not supply. Both verifiers rejected each faulty file in `red`.

**AArch64:** the same source did not compile. In `multiply`, line 230, `q0` must remain live across a call to `step`. All 12 eligible registers are occupied. The source explicitly puts several locals in frames on x86-64 only. Selecting just `red` as the export still encounters `multiply` while preparing this file for AArch64. We did not add a spill, change the source or substitute a smaller program. There is no AArch64 prefix result in this comparison.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/carry_link.py) takes the original saved source with its original import beside it and a fresh output directory. It checks the snapshot digests before replay. Its order of openings and several value positions are specific to this fixture. This is evidence about how to design the argument, not an automatic proof, a new pilot result or a speed measurement.
