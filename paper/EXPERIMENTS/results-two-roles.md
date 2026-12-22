# Two names for one step

A loop increments both its position and its answer. Should the cOder have to say which one advances? **Not if both prescribe exactly the same proof.** A second loop shows why picking the first plausible name would be a different rule.

These are the [registered programs and predictions](prereg-two-roles.md). The [earlier producer](results-loop-roles.md) required one advancing formal. The new experiment also tries requiring one action. Neither procedure tries a second induction if the first one fails.

## When the names agree

In `once` the machine increments `i` and `x` by one. The loop invariant supplies the first equality below. The proof must establish the second.

```text
whole(n) == remaining(n, i,   x)
whole(n) == remaining(n, i+1, x+1)
```

Both `cursor` and `answer` identify the same predecessor. Open it, take one step of `iterate`, then open the successor. The two sides now denote the same application. At the return both names identify the same final state too.

The producer keeps **both** names. It requires the same proposals from both as the evidence grows, including at the return. An opening can move other applications in the table, so the producer asks again at each stage. A missing proposal is not a vote for the remaining one. Withholding one at the return stopped the procedure on request 5 on each target.

## When the names disagree

In `offset` the answer is `2*n + 1`. The cOder wrote `remaining(n, cursor, answer, bias)` to mean `iterate(n, cursor, answer + bias)`. The 1 starts in the accumulator in one description of the initial state and in the offset in the other. Both describe the same number.

```text
                     cursor   answer   bias
initial   remaining(n,  0,       1,      0)
current   remaining(n,  i,       x,      1)
required  remaining(n, i+1,     x+2,     1)
```

The `cursor` of the current call is one less than the required cursor. The `bias` of the **initial** call is also one less than the required bias. The two roles point to different states.

* Advancing on `cursor` produces `iterate(n, i+1, x+3)`, exactly what the required call means. The remaining arithmetic includes showing that the machine's final addition of 1 fits.
* Advancing on `bias` produces `iterate(n, 1, 3)`. This supplies no direct link to `iterate(n, i+1, x+3)` for a general iteration. The same equality remains after all three openings. Stop there, rather than repeat the step.

The attempt with `bias` gives an incomplete proof, not a counterexample. In the doubling control, `twice`, the answer advances by two and only `cursor` advances by one. **The ordinary automatic prover already solves all three programs.** This trial does not show that a hint is necessary. It identifies a choice for one simple procedure.

## Measurements

Each entry below gives the verdict and number of requests after the fixed entry prefix. The numbers were the same on x86-64 and AArch64. A dash means that the definition has no such parameter. The two policies on the left take no name.

| Program | One formal | One action | `cursor` | `answer` | `bias` |
|---|---|---|---|---|---|
| `once` | no proof found, 1 | shown, 8 | shown, 8 | shown, 8 | — |
| `offset` | no proof found, 1 | no proof found, 1 | shown, 9 | no proof found, 1 | no proof found, 6 |
| `twice` | shown, 8 | shown, 8 | shown, 8 | no proof found, 1 | — |

An absent name gave no choice on request 1 throughout. Reversing the order of proposals preserved every decision, count and byte. The 64 trials in these three programs, including the absent names and reversals, used 284 requests altogether, at most 9 of the allowed 100 apiece. Both ordinary verifiers accepted all 28 complete certificates and rejected the other 36 prefixes. These are repeated checks on six objects, not 28 different programs. The tests withholding proposals at the return and the early completion tests below are separate controls.

For each object every successful directed file was identical. The automatic file differed only in the decision records, starting with the successor rather than the current call. The arithmetic rows and steps were identical. The table gives the entry prefix in lines, the actual openings in the directed step, full automatic requests (including trimming), and complete certificate sizes. Automatic counts include discovery of the prefix; directed counts do not.

| Program | Entry | Current, step, successor | Automatic (trim) | x86-64 bytes | AArch64 bytes |
|---|---:|---|---:|---:|---:|
| `once` | 28 | 3, 4, 6 | 46 (7) | 925 | 1,115 |
| `offset` | 29 | 4, 5, 7 | 57 (9) | 1,196 | 1,468 |
| `twice` | 28 | 3, 4, 6 | 46 (7) | 924 | 1,114 |

The `bias` attempt opened 3, 1, 6. These positions describe the outcome; they are not inputs to the selection procedure.

## Two ways to finish early

Review of the preceding experiment found two places where the producer could demand another opening after the goal was already settled. A separate control reproduces both on both architectures. Let `walk(i)` always call `lower(0)`. Expose `walk(i+1)` first. Opening `walk(i)` now closes the equality without taking a recursive step. The next question concerns the return. Opening the identity function there finishes the proof without selecting any final state.

The earlier driver asked for a recursive step at the return and a final state after `shown`. The producer now follows the replies: the opening count resets for a fresh specification goal even at the same instruction. Four requests suffice for this control. Both verifiers accepted the resulting proofs. Neither verifier changed.

We also made a tie for the greatest argument explicit, tested malformed and missing proposals, and checked differing proposals at every stage in both orders. Replaying the earlier ladder trials gave the same four complete certificates as before, including the two with shifted entry evidence. A greatest argument is a way to suggest a state, not a proof that the rest of that state is right.

## What if no one proposes a final state?

Two further review controls exposed opposite errors. In `once`, withholding *all* the relevant proposals made the producer open the return operand again. The proposals then reappeared and it finished a valid proof, but it had not followed the stated procedure. In `tied`, two positions were equally far along at the return. The producer stopped, even though the return asked only for `identity(n)`.

Use the question itself. Open an isolated output application, or a scalar definition that cannot forward to another call. Otherwise require agreement on the connected wrapper. In `once` removing either one or both proposals now stops at the same question, without an extra opening. In `tied` the scalar definition gives the answer directly. The whole object and exported contract are identical to `early` on each target. The proof uses different loop facts.

This control also exposed a separate error in ordinary search. Its quick pass skipped a definition in the interior of the equality graph. A depth note appended to `need spec` changed the name of the question, which prevented the full pass from running. With the note on its own line, the existing full pass finds the proof. On each target the quick pass used 22 requests and the full pass 26. When `identity` forwards once more, the counts are 22 and 40. Neither change gives the verifier a new rule.

## Reproduce

Build the ordinary tools first, then choose two fresh directories:

```sh
python3 paper/EXPERIMENTS/loop_roles.py build lab
python3 paper/EXPERIMENTS/two_roles.py lab trials
```

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/two_roles.py) checks the expected IDs, compiles once per program and target, and locates the first back-edge question by prefix replay. It gives the [producer](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/loop_roles.py) only the entry evidence and the [adviser's](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Advance.lean) replies. Names come from the source glossary. It checks each file against the same object and expected contract with the ordinary tools. Using the preceding adviser as a control produced identical files for the registered comparison. The later `tied` control requires the explicit tie report. The role policies remain experimental. The separate repair to ordinary search changes neither the language nor any live result.
