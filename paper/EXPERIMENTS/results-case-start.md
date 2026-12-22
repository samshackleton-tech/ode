# Give the prover a position, not a search window

The [previous experiment](results-comparison-placement.md) chose useful proof cases, then tried up to 95 positions to find where to start them. This time the adviser supplied **one position or none**. The new producer found the same 14 small proofs as the best scan, preserved all eight larger successes and made no division proposal that the adviser rejected on the spot.

The [registered](prereg-case-start.md) work limits held. One prediction failed: the two frame decoder proofs changed. We also found a cost the request count misses. The adviser sometimes evaluated a return case again to locate the question. This is a laboratory result, not a speed claim or a change to the installed search.

## A position needs a scope

On AArch64 `inline_change` has already used twelve lines of arithmetic evidence when it asks whether the input bits are equal. Those twelve lines are just **two proof items**. A single refutation can have any number of rows. The adviser gives this note alongside the comparison:

```text
case-start 2 35 8 0
```

Start after two items. The 35 columns numbered 0 through 34 are available there. Eight more levels of division are allowed. The last zero counts extra evaluations of the return body to obtain the note. The otherwise identical `changed` has also opened a mathematical definition before asking. Its answer is still item 2: insert the division **before** that opening.

The adviser remembers the item index and available columns when it starts a return. For an existing tree of cases it reuses the [case walk](results-proof-cases.md), stopping at the leaf that reports the same question as the ordinary replay. The producer translates the item index to a line boundary. It does not search earlier in the proof if that position is missing, the depth is spent or the proposed row needs a column that does not exist there.

Two examples give different reasons to stop. The question in `before_return` belongs to a loop invariant and has no return position. In `parity` the position exists, but evaluating the postcondition introduces the two remainders. On AArch64 the row needs columns 37 and 39, while only columns 0 through 35 exist at the return. Neither example prompted a division. Both retained the original question and location.

## Costs

The table separates discovery from later trimming. Arithmetic units measure the Python solver's work. The last column counts immediate rejections of proposals ending in a division; it is not the number of divisions in the delivered proofs. Original is the ordinary producer. Cursor is the earlier scan that began at the end of the proposed proof.

| Input set | Producer | Shown | Discovery | Trim | Arithmetic units | Stopped proposals |
|---|---|---:|---:|---:|---:|---:|
| Small | Original | 4/18 | 288 | 12 | 75,734 | 4 |
| Small | Cursor | 14/18 | 438 | 30 | 154,238 | 28 |
| Small | Position | 14/18 | 402 | 30 | 119,334 | 0 |
| Larger | Original | 8/8 | 71,033 | 1,244 | 308,525,176 | 74 |
| Larger | Cursor | 8/8 | 71,899 | 1,244 | 308,525,176 | 940 |
| Larger | Position | 8/8 | 70,935 | 1,244 | 308,531,573 | 0 |

On the larger set, against Original, total requests fell from 72,277 to 72,179. Arithmetic work rose by 6,397 units, about 0.0021%. Only `payload_byte_fn` and `blks_pack_fn` in the frame decoder had different histories. Each target saved 15 requests in the first function and 34 in the second. The first used 4,240 extra arithmetic units on x86-64 and 4,241 on AArch64. The second saved 1,042 on each.

The adviser printed 8,006 notes during these larger builds. Of those, 7,692 needed no case walk. The other 314 cost 404 extra evaluations of a return body, including the attempts that ended at the question. On the small set the figures were 104 notes and 96 extra evaluations. We counted at the adviser, not again when Python reused a reply. A leaf evaluation is not a request or a solver unit. These figures alone cannot tell us which procedure runs faster.

In the disposable builds `ProveMain.lean` grew by 27 lines, three for the measurement. `prove.py` grew by seven lines relative to Original, including the new comparison handling and the conversion from item numbers to lines, less the scan. These counts exclude the experimental harness. `Core.lean` and both ordinary verifier binaries stayed byte-identical.

## Two questions moved

Every object and six of the eight larger proof files matched the frozen versions byte for byte. Each frame decoder proof retained its total length and 17 divisions. The earlier proof asked a question twice inside a single return. The new one asks it at two separate returns. Here are the two changes on each target in `payload_byte_fn`; the line numbers refer to the complete files, and offsets are bytes from the function's entry.

| Target | Earlier nested division | New division |
|---|---|---|
| x86-64 | line 2,658 at +217 | line 2,707 at +270 |
| x86-64 | line 2,821 at +353 | line 2,850 at +248 |
| AArch64 | line 2,310 at +200 | line 2,359 at +252 |
| AArch64 | line 2,461 at +328 | line 2,490 at +232 |

The earlier second arm already followed from its parent. At each new position the same test for a direct implication found neither arm settled. Does that make the division necessary? **No.** In a separate check after discovery, we kept just the first arm, dropping each new division separately and then both. Both verifiers accepted all six files. With both gone, the proof on each architecture was byte for byte the earlier [15-division proof](results-proof-cases.md): 591,801 bytes on x86-64 and 698,142 on AArch64. Finding a legal position and finding a necessary argument are different tasks.

## The carry still needs a link

The saved x86-64 Sol X25519 replay kept its original search history and `no proof found`. An additional observation pass recorded all 18 questions comparing `v223` with 1 in `red`. Every note put the start of the case before column 198 existed. Column 223 was created later. Inserting that very comparison at the reported start of the first case failed in both ordinary verifiers on the statement through `red`, because the row referred to a column outside the available range.

This suggests a different argument. The instructions had already selected on a carry read from a local frame. Can the proof relate that value to the mathematical carry instead of trying to divide on a later calculation of it?

## Controls and reproduction

With the usual tools built, use two fresh directories:

```sh
python3 paper/EXPERIMENTS/comparison_placement.py baseline
python3 paper/EXPERIMENTS/case_start.py baseline position
```

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/case_start.py) runs the 18 small inputs and checks complete files with both ordinary verifiers against the expected IDs. The ten gains over Original matched Cursor's evidence exactly. Both verifiers rejected deletion of a required division in all ten. Withholding the note cost the producer all six tested proofs. Counting an arithmetic group incorrectly lost `inline_change`. Removing the column bound brought back the misplaced `parity` trials. We also checked the first item, later siblings, rollback and the depth limit. Removing the notes from the sampled replies left the complete ordinary replies.

The larger controls and the saved submission were separate replays on the same inputs as the placement comparison. We used the historical X25519 identity, not the corrected experimental one. These measurements do not change a live result.
