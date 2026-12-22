# The same proof, four inputs or all 64-bit integers

Take the register value 5. In the [word comparison](results-word-scalars.md) both the ordinary reader A and a disposable reader P accepted the same instructions and the same certificate for `halves` with `t: u64<1..5>`. Is 5 an allowed input?

**Yes under A, no under P.** In [the Lean argument](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WordMeaning.lean), `boundary` puts the two readings at exactly the same machine state. The program starts at 4,096. The writable array starts at 1,024. The stack pointer is 2,040 on x86-64 and 2,048 on AArch64. The return address is 3,072, on the stack or in the link register. The second argument register holds 5. The state satisfies A's entry conditions, but not P's. Zero distinguishes the lower ends too.

This is not just a difference at the endpoints. The following are the **exact sets of register values** for which an entry exists, with proofs in both directions. We use the model's actual `Loaded`, `clear`, `pre` and `Linked` predicates. The table applies to the refined `halves` argument, not to a bare `u64`.

| Reading of the same text | Admitted values of `t` | Can the postcondition hold? |
|---|---|---|
| A: pass a counter to the definition | `0 ≤ t < 2^64` | Yes, on return for every admitted entry. |
| N: pass an integer without a conversion | `1 ≤ t < 5` | No, for any admitted entry. |
| P: convert at the two projections | `1 ≤ t < 5` | Yes, on return for every admitted entry. |

Only A is installed. In this example A requires the computation to work over a larger domain than the text suggests. This is not an example of wrong output on an input in `1..5`.

## What the code leaves

On the shared inputs, the affirmative readings require **the same sixteen bytes**. With `a` the array address and `t` the number, both taken from the entry state, the conclusion about the final memory is:

```text
load(final, a,     8) = t
load(final, a + 8, 8) = 0
```

`result` starts with the complete `Contract.post`. The word clause describes the bytes of four words. The actual resolved definition gives `t mod 2^32`, `t / 2^32`, zero and zero. The proof recovers the four little-endian loads and joins each adjacent pair. `agree` compares every byte of two such results from the same entry on the same target.

`checked` uses `verify_all_sound` and keeps the full permissions and postcondition in `RunsPlain`. It requires the verdict on the decoded job, not an assertion by the producer. The result covers every admitted entry for the specified model placement, not just the states chosen for examples.

## What a failed proof did not tell us

Consider the conditional definition:

```ode
if t < 5 { [lo(t), hi(t), 0, 0] } else { [0, 0, 0, 0] }
```

A counter has halves, but the model has no numeric `<` between a counter and an integer. A bare integer can be compared, but `lo` and `hi` have no value on it. In N the upper bound forces the branch that needs those projections. At 5 the other branch really does have a value, as `outside` shows, but 5 is not admitted by N.

The verifier's rejection alone would not establish this. `meaning` evaluates the requested expression for **every** sufficiently large allowance. A value at a smaller allowance would persist at a larger one by `evalSpec_mono`. Hence `no_value` excludes every allowance on the failing readings. `impossible` supplies an admitted entry with `t = 1` and proves that no final state can meet the postcondition at any admitted entry. No implementation could meet that decoded contract at this placement. More proof search would not help.

## Application to the files

Run `python3 paper/EXPERIMENTS/word_meaning.py NEW_DIRECTORY` after building the ordinary tools and `SoundTop`. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/word_meaning.py) reproduces the pinned [comparison](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/word_scalars.py), including the binary audits, and checks the [registered](prereg-word-meaning.md) set of jobs. The files are connected to the theorems by a test using `Job.line`, `finishChecked`, `verdictAll` and `covers`. Lean checks the mathematical implications. It does not prove the file handling, translation from Ode text or physical linking.

Of 30 readings, four stopped before a statement existed. Fourteen of the 26 decoded jobs passed both verifiers: four A and ten P. The impossibility result applies to the other twelve: two A and ten N. The executable model also returned the expected bytes and return address in 52 sample runs, including a register with two different nonzero halves and the largest 64-bit integer. These runs are tests, not the proof.

The applicability test rejected every wrong name and target and all 202 altered statements. Both verifiers **still accepted 62** of those statements with the supplied certificates. For example, changing the comparison from `< 5` to `< 6` preserves the result under the bound `t < 5`, but it is not the requested expression. The distinction matters when connecting a general theorem to a particular job.

The fourteen reported theorems use only the standard axioms. Two complete runs matched across 722 files. No production reader, verifier, model or contract identity changed.
