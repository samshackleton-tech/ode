# When no proof file can help

How many chunks does BLAKE3 use for an empty message? One. For a two-byte message? **Also one.**

Those two inputs suffice to exclude every caller proof in a [test of composition](prereg-delay.md). The obstacle is a question the Lean verifier asks **before it evaluates either branch**.

## The call

Bob wants to know how long he must wait to [switch hash implementations](results-blake-handover.md). Here is the body of his [caller](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delay_probe.py). It takes a byte count `n` and calls a chunk counter once.

```ode
let count: u64 = chunks.entry(n)
let previous: u64 = count - 1
let base: u64 = previous << 10
let current: u64 = n - base
let end: u64 = 1025
let left: u64 = end - current
let zero: u64 = 0
return select(current <= 64, zero, left)
```

[The arithmetic works](results-delay-arithmetic.md) for every word input if the counter delivers this promise, where the addition is mathematical:

```text
if n == 0 then 1 else (n + 1023) / 1024
```

The caller may use that promise without knowing the counter's code. To record the reply, the verifier first evaluates the condition on symbols. It wants to know which expression supplies the answer. The caller has yet to make any distinction between the two inputs. Its one selection comes **after** the call.

## What would a proof have to say?

Here are the possible answers to the comparison and what the verifier needs for each. A row in the middle column must hold for every input still possible.

| Answer | Required fact | An input that defeats it |
|:---|:---|---:|
| Less | `−1 − n ≥ 0` | 0 |
| Equal | `−n ≥ 0` | 2 |
| Greater | `n − 1 ≥ 0` | 0 |

There is a reason to use **two**, not one. For a bit, the verifier can represent the truth of `n == 0` by `1 − n`. It need not pick an ordering. [CallGuard.mixed](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CallGuard.lean) proves the exact exception at this comparison: if zero and some positive value are possible, the comparison succeeds exactly when the verifier can see both bit bounds. It then returns that row and consumes no proof item. The value 2 rules out this exception.

Ode has a proof-only case split, `t split`. The [return rule](../../proof-core/Core.lean) can use it. The comparison inside the **imported** return expression cannot. In fact, the obstruction at this call would remain if the promise read `if n == 0 then 1 else 1`.

## Could the author prepare better facts earlier?

The proof file can give more than arithmetic deductions. It can name registers, state facts to check, put an invariant at a loop header or give a common description of states at a join. A proof that considered only the table above would leave all those possibilities open.

[CallPath.refused](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CallPath.lean) uses the verifier's own soundness lemmas to follow **two executions through the same candidate proof**. The executions may give different values to the same symbols.

1. At entry the verifier's facts describe both machine states.
2. Each instruction before the call has one symbolic successor. It must describe both next states. A fact established along the way cannot exclude either one.
3. The offsets increase strictly. Every loop header is a first visit. No other path has arrived at a join. Each proposed generalization must still describe each arrival. Forgetting a register can add possibilities; it cannot remove the two we have.
4. The call makes fresh symbols for registers the supplier may change. Their word bounds do not exclude either **input**. The comparison uses the argument from before the call.

Consequently the verifier must stop at or before this question. The argument covers any proof items, checks and places, not just the ones the prover tried. It works for any two branch expressions in this form of scalar promise.

## Which programs does this cover?

We compiled the caller with the two chosen promises and no supplier input. The table gives the size of each caller, the number of ordinary instructions before the call and its byte offset from entry. Both offsets are decimal.

| Target | Instructions | Code bytes | Before call | Call offset |
|:---|---:|---:|---:|---:|
| System V AMD64 | 17 | 59 | 3 | 7 |
| AAPCS64 | 20 | 80 | 5 | 20 |

[DelayCaller.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayCaller.lean) proves that both starting states meet the entry conditions. It follows the decoded instructions up to the call, enforcing the caller's memory permissions. The argument register holds 0 in one run and 2 in the other. Two paths suffice because a successful proof would have to account for both.

* `single` proves that `verdictFrom` cannot accept the caller given the counter declaration alone.
* `excludes` allows other definitions and earlier promises, provided lookup at this call still gives the chosen contract. `assembled` uses [the cut theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Substitution.lean) to show that `verdictAll` cannot accept any such assembly with these caller instructions and contract and no read-only data pieces. It does not require a supplier file.

These are results about the **Lean verifier on decoded functions**. The file readers, object decoder and connection to the processor are separate questions. We have not proved this limitation of the Rust verifier. Nor have we proved that the instructions compute a wrong result.

The prover reported `no proof found`. A larger search budget cannot change the theorem. The ordinary object audit stopped on the missing body, as it should. **There is no caller certificate to distribute.** We did not bring in either binary supplier or run the caller on hardware.

## Replay

Set `REF` to the absolute path of the [selected specification](prereg-blake-stream.md) and `NEW` to a fresh directory. From the repository root:

```sh
export ODE_PROOF_CACHE=0
(
    cd proof-core
    lake build odeverify odeprove odespec arith odemachine SoundTop
    cargo build --release --locked --manifest-path verify2-rs/Cargo.toml
)
python3 -B paper/EXPERIMENTS/delay_probe.py "$REF" "$NEW"
```

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delay_probe.py) checks the identifiers, call relocations and digests of both objects and statements. It compares 18 diagnostic attempts per target with the corresponding Lean decisions. Twelve reach the same comparison, five require an inequality that fails on at least one input and one asks for a split where the verifier expects an ordering. These tests illustrate the proof; they are not its basis.

As controls we changed one byte at a time in three instructions per target. Changing either argument move broke the two-path witness. Changing 1,025 to 1,024 after the call left the witness intact. The digest check caught all six changes. A proof about the beginning of a program does not identify the rest of it.
