# Why the two proofs must meet at one

Bob wants to prove the [delay caller](results-delay-semantics.md) by
cases. One proof for zero and another for all positive lengths would
leave a gap: neither would compare the trace at zero with a trace at a
positive length. Can Bob put a length in both cases?

**Yes. And with two cases there is only one possible choice.**

    First case:    0  1
    Second case:      1  2  3  …  2^64 − 1

There are two claims here. If Bob proves both local obligations, they
establish the original contract, including the comparisons across cases.
And no other two sets of lengths can both connect the comparisons and
escape the obstruction at the call. Neither claim guarantees that the
verifier can establish the local obligations.

## One run connects the cases

Take any legal start. Replace just the input register with the number
one. On x86-64 that register is RDI. On AArch64 it is X0. Leave the
other registers, memory, placement and prior trace alone.

Why can we do this? The input is a number, not a buffer length or a
parameter of the stack size. It does not determine what the caller may
read or write. The frame still occupies the same 32 bytes. The return
address stays where it was, on the stack or in the link register. And
the contract does not let the trace depend on this number.

[DelayCover.middleRun](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayCover.lean) shows that the new start is
legal, has the same permissions and agrees with the old start on all
that the trace may depend on. Given the first local obligation, it also
has an actual execution to return. This last step uses termination:
without a run, there would be nothing to compare.

Now take any two starts that the contract asks us to compare. If they
belong to different cases, construct the middle start from the first.
It agrees with the second as well. Both local proofs must work for
**every** run at the middle start, so we can use the same one twice.
The two equalities give the desired equality.

[DelayCover.liftCases](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayCover.lean) uses the [general theorem](results-trace-cover.md)
to conclude both `Meets` and `TraceOk`. The local entry bounds are the
only extra assumptions in the cases. The proof checks that they change
neither the conclusion about the return nor any permission or comparison
requirement. It does not use the earlier proof of the instructions.

## Why no other length works

Now consider the actual code. Whenever the input is zero the first call
passes zero. For **every** larger word the same straight sequence of
instructions passes that word. So if a local deduction includes zero and
any length above one, it reaches the [comparison obstruction](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CallGuard.lean):
there is no single ordering against zero, and the argument is not a bit.

[DelayCases.excludes](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayCases.lean) applies this argument to both
instruction sequences with the chosen count promise. It covers arbitrary
proof items and annotations, no read-only pieces or value arrays, and the
selected first lookup under the called name. It needs only one admitted
start per assigned length at a common fitting placement, not a claim
about every start. No counter implementation enters the argument.

Pick the case containing zero. It cannot contain any length from two
onwards. All of those must therefore belong to the other case, which in
turn cannot include zero. The only length left for a common start is
one. Both cases must include it.

[LengthCases.criterion](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LengthCases.lean) proves this classification in
both directions for any domain of at least three consecutive lengths
starting at zero. The sets need not be intervals. The converse is about
coverage, connectivity and the restriction on a case containing zero,
not sufficiency for an Ode verdict.

## Checks

The [finite test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/trace_cover.py) takes all subsets for each case, in
both orders. With nine lengths it starts with 262,144 ordered pairs.
Of these, 66,564 respect the restriction at zero. Just two also connect
the whole domain: the displayed pair and its reverse. The same two orders
survive at every size from three through nine. With only zero and one,
seven pairs work: there is no larger length to force the separation.

Both hosts matched on the enumeration and the Lean axiom reports.
Fifteen changes to the lifting argument and twenty-one to the two
necessity proofs each stopped the corresponding proof. One change we
initially expected to fail succeeded: reversing both prior event lists
in the definition of the view. This makes sense. Two lists are equal
exactly when their reversals are equal. Dropping the prior events from
the view instead broke the proof of agreement. Neither test changes
the events recorded by the machine.

This completes the mathematics in the [registration](prereg-trace-cover.md).
Next come the four local deductions: two cases on each architecture.
Even success there would not be an ordinary certificate for the caller.
