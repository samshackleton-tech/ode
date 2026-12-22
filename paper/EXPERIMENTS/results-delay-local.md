# Two proofs where one is impossible

Bob can prove the [delay caller](results-delay-semantics.md) before
receiving the counter, using two local deductions from the existing
verifier. The same hand-written arithmetic works on x86-64 and AArch64.
Only the numbers identifying the symbolic variables change.

There is still **no ordinary Ode certificate** for either caller. The
verifier takes one contract at entry. We invoked it twice in Lean, each
time with one extra bound on the input. A separate theorem removes the
bounds and proves the original claim. We did not give either local
judgment the identifier of the original promise.

## The fact that made a difference

Let `n` be the number of bytes Bob has processed. The counter promises
one chunk at zero, otherwise the quotient of `n + 1023` by 1024. The
addition here is mathematical. The caller asks for the count once, then
computes how long Bob must wait before he can recover the whole-chunk
state. There is no branch or selection before the call.

These are all the instructions to the verifier **at the call**:

    Lengths 0 and 1:    establish n + 1023 ≥ 0
    Positive lengths:   take the greater-than outcome for n versus 0

Why tell the verifier an obvious fact? In the first case it can already
see that the input is a bit. The test for zero therefore gives the bit
`1 − n`. But the verifier must still interpret the two possible replies.
Call the quotient `q`. If it can see that `q` is also a bit, it can express
the whole reply as a bitwise OR:

    z = (1 − n) OR q

The existing [division logic](../../proof-core/Core.lean) records the
bounds on the quotient when it recognizes a nonnegative dividend.
Here `knownNonneg` looks for the exact row for that dividend. With this
row present, `symDivide` gives both `q ≥ 0` and `q ≤ 1`, the latter because
`n ≤ 1`. The OR now applies. The verifier checks the added row against
the entry facts; it is not an assumption.

With no row, or with the constant 0, 1022 or 1024 in place of 1023,
the next request was to decide whether `1 − n < 1`. No one answer covers
both inputs. With 1023 the next request instead concerned the first
subtraction: is the reply at least one? The author can answer that from
the following three inequalities:

    1024q ≥ n      z ≥ q      z ≥ 1 − n

They imply `1025z ≥ 1`. Since `z` is an integer, it cannot be zero.
This is the first arithmetic deduction in [DelayProofs.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayProofs.lean).
There is no OR instruction in the caller. The OR is a way to reason
about the counter's promise, not a claim about its implementation.

## The rest of the argument

Both cases establish that the shift of the reply minus one is exact,
then bound each subtraction. For lengths zero and one, only the zero
answer can be selected. At the return the proof splits those two inputs
to check the two arms of the promised delay. For positive lengths both
selections are possible. The proof relates the quotient and remainder of
`n + 1023` to those of `n − 1`: the quotients differ by one and the remainders
are equal. This lets it compare the selected result with the promised
one in both arms.

The table counts the evidence supplied on **each** architecture. An item
is a tag, a fact to establish, or an arithmetic group. A group starts
with rows and combines them in explicit steps. The totals count repeated
uses, not just distinct expressions in the Lean source.

| Local entry condition | Items | Arithmetic groups | Starting rows | Steps |
|---|---:|---:|---:|---:|
| `n < 2` | 17 | 8 | 44 | 36 |
| `1 ≤ n` | 18 | 10 | 56 | 46 |

Together the local proofs require 82 arithmetic steps for the 17 x86-64
instructions or the 20 AArch64 instructions. Their shared description
occupies 133 lines of Lean. That is only the author's deductions. It
does not count the proofs that justify putting them together.

## What Carol can conclude

[DelayLocal.service](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayLocal.lean) takes both local verdicts, the
match to the decoded code and the count service as premises. It applies
the verifier's soundness theorems for execution and trace, then
[connects the cases at length one](results-delay-cases.md). This proves
termination, the return, the memory and register obligations, and the
trace guarantee for every admitted start. It does not use the direct
proof of the caller's service.

The theorem is general in the called name. For the two fixed objects,
the replay reads the statements, checks the names, code and contracts,
and evaluates the two verdicts per object. Those evaluations are runs
of Lean code, not closed proofs of four concrete equalities in the Lean
kernel. The reader, decoder and correspondence with hardware remain
separate questions. No counter was supplied, no binary was executed,
and the ordinary delivery remains blocked.

## Attempts to break the argument

On each host the [controls](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayTrials.lean) removed each of the 70
items and each of the 164 arithmetic steps separately. They also changed
each of the 200 starting rows separately. None of the resulting 434
deductions passed. All twelve transfers to a different case or processor
failed. So did eight changes to the entry bounds, including tighter
bounds. A failed replay is not evidence that a more restrictive claim
is false. For example, raising the lower bound from one to two takes
away the exact starting row named by the arithmetic deduction.

We also changed one byte at a time in copies of the objects. On each
processor the decoder confirmed that just one immediate changed: 1025
to 1024, 64 to 65, or 1 to 2. Neither local deduction passed with the
corresponding changed instruction. Eleven isolated changes to the Lean
composition argument each stopped its proof. Both hosts repeated the
original run with the caller compiler and proof discovery entry points
disabled and gave identical reports.

To repeat the [registered study](prereg-trace-cover.md), use the same
reference and seven inputs as in the [direct study](prereg-delay-semantics.md).
Build `SoundTop` and `Reader` in `proof-core`, then from the repository root:

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/delay_local.py REF INPUT

The experiment separates two jobs. The author can supply the arithmetic
for each case. Someone must also prove that every required comparison
crosses the case boundary correctly. Checking that all input lengths
are covered would do only half of that second job.
