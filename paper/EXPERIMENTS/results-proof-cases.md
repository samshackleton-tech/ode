# The proof asks a question twice

The [first proof view](results-proof-view.md) told us that a premise was available. We wanted to know where it came from. Showing which case supplied a premise also exposed a way to shorten a real decoder proof on both targets, without changing an instruction.

## From an instruction to its argument

Reproduce the [four-case example](results-proof-choice.md) with both verifiers and the current `odeprove` built:

```sh
python3 paper/EXPERIMENTS/proof_choice.py results
f=results/changed/arm64/changed
python3 lang/ode_tool.py advise "$f.direct.o"
python3 lang/ode_tool.py advise "$f.direct.o" --line 35 --asm
```

The computation adds two bits and masks the sum. The proof considers the four possible input pairs at one return, twelve bytes from the start of the function:

```text
split at line 14  (return +12)
  v0 == 0    lines 16..67
    split at line 16  (return +12)
      v1 == 0    lines 18..42
      v1 == 1    lines 43..67
  v0 == 1    lines 68..125
    split at line 68  (return +12)
      v1 == 0    lines 70..94
      v1 == 1    lines 95..125
```

The two questions about `v1` have the same text. Only the first supplies a premise at line 35. Here is the part of the argument that the cOder sees there:

```text
  +12  .ret
  Split at line 14, case 1: v0 == 0
  Split at line 16, case 1: v1 == 0
  Before this group: need entail
  To show: v34 <= 0
  v34 = (v0 + v1) % 2
     33  [0] v33 >= 0    after +8  .and64 .x0 .x0 .x12
     34  [1] v0 + v1 >= 2*v33 + v34    after +8  .and64 .x0 .x0 .x12
     35  [2] v0 <= 0    split at line 14, case 1
     36  [3] v1 <= 0    split at line 16, case 1
     37  [4] v34 >= 1    negated goal
```

Two rows come from the effect of the mask, two from the design of the proof, and one from supposing the goal false. Adding the inequalities with the multipliers in the certificate yields `-1 >= 0`.

At line 97 on AArch64 the inequality `v0 >= v1` uses `v0 >= 1` from the second case at line 14 and `v1 <= 1` from entry. At line 103 the reverse inequality uses the second split on `v1`, at line 68. The x86-64 proof establishes the two inequalities in the other order. Both cases use the same mathematical idea.

## How the view finds the boundary

The two independent verifiers first verify the complete proof. Only then does the adviser interpret it. A split gives a row `r` and two obligations: establish the postcondition with `r >= 0`, then with `-1 - r >= 0`. The file has no end-of-case marker. Even the number of proof items consumed by a case can be zero.

At a direct return the [advice driver](../../proof-core/ProveMain.lean) records how many items the instruction consumed. It walks the cases once, passing the remaining split depth to each child and replaying the return body at each leaf. The position after the first case starts the second. The final position has to match the end of the original return. The [view](../../lang/ode_proof_view.py) maps those positions to physical lines, including any helper header. It shows the cases of `-v >= 0` as `v == 0` and `v == 1` only if both bit bounds follow before the split. It does not infer that either case occurs in execution.

For a selected derivation the view reports a match to an entry fact or an active assumption, not a unique reason for believing a premise. It credits a straight-line instruction when it sees the instruction allocate a new symbolic column and produce the cited row containing that column. This history stops at control transfers, calls and places. It is not a general account of how all facts are established. The view retains the weaker context label when it cannot give a more specific explanation. The replay adds no rule to either verifier.

## An extra observation: shorten a proof

This was not a forecast in the [protocol](prereg-proof-cases.md). In helper `h12` of the AArch64 Zstandard frame reference, the display included:

```text
split at line 2300  (return +200)
  v1 >= v2 + 3    lines 2302..2309
  v2 + 2 >= v1    lines 2310..2315
    split at line 2310  (return +200)
      v1 >= v2 + 3    lines 2312..2313
      v2 + 2 >= v1    lines 2314..2315 (already follows before split)
```

The second case of the parent **already establishes the second case of the child**. Try keeping only the child's second argument. This is a proposed proof edit, not a verifier rule. A different certificate may need other adjustments: always verify the edited proof against the original object and expected contract.

We made two such edits per target, first separately and then together. These are inclusive physical line ranges in the original files; when making both edits, start at the bottom. Each edit leaves the last two lines of the inner proof, `t open 1` and `t lt`.

| ISA | Remove first range | Remove second range | Proof bytes before → after both | Splits before → after both |
|---|---|---|---:|---:|
| x86-64 | 2658–2661 | 2821–2824 | 591885 → 591801 | 17 → 15 |
| AArch64 | 2310–2313 | 2461–2464 | 698210 → 698142 | 17 → 15 |

Both verifiers gave **shown** on all six variants against the same respective objects and contract `x2n7jqk6e45n5ftjauhqc7svo2erks3kkbqckddg2cojx6753u2a`. The byte savings are small. The useful result is that an inspection of the argument suggested a successful change to the argument alone. The adviser does not automatically edit the certificate. We kept the original proofs in the regression set and made no timing claim.

## Coverage and controls

We replayed the original fourteen object and proof pairs. Eight files contained splits. All 46 splits mapped to 38 trees with 84 leaves. The [independent prefix test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/proof_cases.py) stopped before individual tags and arithmetic groups inside each leaf. Of 440 requests, 298 reported facts. Every leaf had at least one such request. Every fact-bearing request in these leaves reported the expected return offset and all its case assumptions. This checks the ranges against a separate mode of the same advice tool, not a third verifier.

Additional tests repeated a question, added a duplicate premise to only one side, exercised empty cases, and kept two machine returns distinct. An optional split on the identity function revealed a limitation of prefix inspection alone: the prefix already sufficed. The view now gives the return location from the complete replay while reporting that the prefix needed no more items. Moving a boundary by one item, retaining a sibling's assumptions, losing a machine origin and treating a sufficient prefix as an error each broke the corresponding test on both ISAs.

**A boundary case from review.** The maximum depth is eight, not a limit of eight split records per return. With the identity function, a leaf can consume nothing. After eight nested splits, a ninth tag then starts a sibling. The first display restarted the depth allowance at each node and drew a chain of nine. Both verifiers had read the tree correctly. The corrected view shares the depth constant with the return rule. On both architectures it displays a complete eight-level tree for 255 such tags; both verifiers reject a 256th tag at that return. The change affects the explanation, not the proof rule.
