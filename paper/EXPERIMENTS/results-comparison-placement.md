# The right division at the wrong place

**Neither variant met the adoption threshold.** Both produced the [three-case argument](results-comparison-cases.md) in ordinary search. One also solved four more small examples. But searching for a place to put the division cost hundreds of requests, all for proposals the adviser immediately rejected. The extra requests came from just two functions on two architectures.

The [registration](prereg-comparison-placement.md) required at most 1% extra total requests and arithmetic units on eight larger programs. The variants used 1.12% and 1.20% more requests. Arithmetic work and every delivered byte on those programs stayed the same. These are work counts, not timings. We did not install either variant.

## Where can the proof divide?

Consider a function that returns `x`. Its contract says to return `y` when `x == y`, otherwise `x`. Those are compatible answers. The proof needs to use the equality in the first case.

```ode
extern "C" fn keep_left(x: u64, y: u64) -> u64
    ensures result == (if x == y { y } else { x })
    stack(0)
{
    return x
}
```

On AArch64 the whole computation is one return instruction. The proof begins with the comparison. Here are all its decisions and rows after the function header:

```text
t split
k 0 1 -1
t split
k 0 -1 1
t eq
t gt
t lt
```

The proof divides at the start of a return case, **before** justifying its result. Here that is also the beginning of the proof. Searching earlier in the file cannot possibly find the right place.

The original prover can divide for a two-way order test. In [isolated copies](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/comparison_placement.py) we shared that search with the three-way comparison. **Previous** retains the original scan, starting one line back. **Cursor** begins at the present end of the proposed proof. Both consider at most 95 positions, skipping cuts inside arithmetic groups or between a division and its row.

## Small programs

Each row reports two targets. The entries are discovery requests plus trimming requests **per target**. A dash before a count means `no proof found`; otherwise both ordinary verifiers gave `shown`. The table separates the three earlier comparisons, the two successful controls and the four placement challenges.

| Program | Original | Previous | Cursor |
|---|---:|---:|---:|
| `changed` | — 8 | 25 + 3 | 27 + 3 |
| `low` | — 8 | 25 + 3 | 27 + 3 |
| `distance` | — 26 | 34 + 3 | 35 + 3 |
| `adjust` | 28 + 2 | 28 + 2 | 29 + 2 |
| `either` | 62 + 4 | 62 + 4 | 64 + 4 |
| `keep_left` | — 2 | — 4 | 9 |
| `inline_change` | — 6 | — 16 | 16 |
| `parity` | — 2 | — 4 | — 6 |
| `before_return` | — 2 | — 4 | — 6 |

On the five earlier programs both variants reproduced the earlier directed certificates exactly. On `changed`, the comparison appears after opening a definition. The place to insert the division is **before** the opening. `inline_change` has identical machine instructions but puts the conditional directly in the postcondition. Now the last item before the comparison is evidence for the addition. Previous tried to put a division where arithmetic evidence was required. Cursor found the right position, immediately **after** that group.

Two failures expose limits to scanning in either direction:

* `parity` computes `(x ^ y) & 1`. Its mathematical definition compares `x % 2` and `y % 2`. The columns naming these remainders appear only when evaluating the postcondition. At the start of the return proof, they do not yet exist. Cursor proposed a row using them. The adviser refused it on both targets. In contrast, `low` has already computed the two bits before returning.
* `before_return` asks the question in a loop invariant at entry, not in a return. The proof rule for a return division does not apply there. The adviser expected a comparison decision instead.

Both failures retained the original selected question and location. Across the 18 inputs, Original, Previous and Cursor used 75,734, 152,010 and 154,238 arithmetic units respectively. The latter two include successful proofs where Original stopped. Both verifiers rejected the loss of the first required division in all 16 new successes across the two variants.

## What did guessing cost?

These are totals from 258 function instances in eight larger controls: X25519, the previously recovered X25519 program, Zstandard frame decode and Huffman literals, each on both targets. The controls use the historical X25519 identity, not the separate [corrected copy](results-swap-carrier.md). A request counts even if it repeats a prefix. The last column counts only replies that stopped a trial ending in a proposed division.

| Search | Discovery | Trim | Total | Arithmetic units | Stopped division trials |
|---|---:|---:|---:|---:|---:|
| Original | 71,033 | 1,244 | 72,277 | 308,525,176 | 74 |
| Previous | 71,842 | 1,244 | 73,086 | 308,525,176 | 883 |
| Cursor | 71,899 | 1,244 | 73,143 | 308,525,176 | 940 |

Removing the stopped division trials from each log left every other recorded request in the same order, with the same arithmetic charges. All 89,608 bytes of code and 9,262,888 bytes of evidence matched the frozen files. The largest local change was in `payload_byte_fn` on AArch64: 352 requests became 576 or 590. The other affected function was `blks_pack_fn`, also in the frame decoder. For Cursor, 204 proposals met a demand for arithmetic evidence, 124 met a branch question and 104 mentioned a column that did not exist yet. These are totals within its 940 stops, not counts to add to them.

The saved x86-64 Sol `red` case did not move. The same carry comparison `v223 - 1` appeared six times in quick search and twelve times in full search. The search exhausted its arithmetic budgets before trying a division. The three histories matched, as did the selected question at offset 198, byte zero of the output. This says nothing about the result of dividing that proof in the right place.

## Reproduce and interpret

Run `python3 paper/EXPERIMENTS/comparison_placement.py trials` at this revision with the normal tools built. It freezes the nine small programs on each target, creates the three tool directories and checks each complete file and each new negative control. Each directory under `trials/tools/` can also run `python3 lang/ode_tool.py pack` with `--verifier both --show-search --json` on a separate input. The eight large controls and the saved pilot submission were separate replays, not part of that command.

The useful distinction is between **choosing a question** and **locating the start of its case**. The arithmetic supplies the first. The return procedure knows the second, including which columns exist at that point. That suggests asking for the location directly rather than searching a longer stretch of the proof.
