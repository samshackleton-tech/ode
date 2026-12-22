# What else did Bob have in scope?

Bob proves his caller using a promise for a counter. Later Carol checks
an implementation of the counter and discovers that it uses several
helpers. Can she leave their promises in scope when she checks Bob's
evidence? Or must she reproduce the list Bob saw, in the original order?

She need not reproduce the list. But **checking just the names Bob calls
is not enough**. A helper can conflict with a function Bob defines,
even if his code never calls the helper.

## Two questions about names

Consider this example from the [trials](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ScopeTrials.lean). The client
function `relay` ends by transferring control to `other`. It never calls
`relay`. The following lists show promises already in scope, not programs
to be linked. The verifier looks from left to right.

    other                   The caller passes with the chosen promise.
    third, other            Same verdict.
    relay, other            Refused: two functions are named relay.

The first question is whether a name is **already defined**. At that
point the contract under the duplicate name makes no difference. The
verifier stops before reading the body. In contrast, for a call the
question is **which contract comes first** under the target name.

This distinction matters even for the reason given on failure. With
no promise for `other` the verifier reports the missing tail call target.
Add a promise named `relay`, still with no `other`, and it reports the
duplicate instead. Neither list yields a proof.

## What suffices for identical decisions

Fix the definitions and the ordered functions, including their code,
annotations and proof items. Compare two environments as the verifier
works through those functions. [FuturePieces.decision](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FuturePieces.lean)
proves that the complete result of `verdictFrom` is equal if the following
conditions hold:

1. At each definition the duplicate test agrees. If both sides find a
   duplicate, no further condition is needed.
2. Otherwise the function selects the same read-only bytes. The other
   bytes need not agree.
3. At every instruction the verifier can fetch by offset, each ordinary
   or tail call finds the same first contract, or no contract on either
   side. A function marked for recursion sees its own binding here.
4. Repeat with the current definition added to both lists.

We compare all fetchable call sites, not just those the proof visits.
These conditions are sufficient, not necessary. We saw two different
promises for `other` that both worked.

[FuturePieces.sufficient](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FuturePieces.lean) lets Carol do the comparison
on the initial lists instead. Adding the same binding to the front of
two lists preserves agreement on every name where they already agreed.
In particular, [VerdictScope.insert](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/VerdictScope.lean) lets her add a
promise under any name the clients neither define nor call.

The proof follows the verifier, including the second pass for a result
dependence claim. A shared proof builder generates 245 lemmas for the
operations that consult the context. Lean checks these lemmas. The
instruction step uses the actual lookup at the fetched instruction;
induction over the exploration budget preserves the result along every
path. The earlier theorem about [selected bytes](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FuturePieces.lean) is
now a special case.

## What the second pass caught

In the example, `relay` promises that its argument affects neither the
trace nor the result. We tried a promise for `other` that keeps the
argument out of the trace but allows the result to depend on it. The
first pass succeeded. The second refused the proof at the tail call.
Putting the stronger promise first restored success. Putting it second
did not. These are tests of the lookup rule, not permission to deliver
two definitions with the same name.

We also tried a recursive call with the argument left as it was. On
AArch64 the verifier reached the obligation that the argument strictly
decrease, asking for a proof of `−1 ≥ 0`. An extra name left every row of
that request intact. A duplicate of the recursive name stopped the
verifier before it reached the call.

## Back to the counter

[VerdictScope.delay](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/VerdictScope.lean) proves that for the fixed delay
code, on either processor and in either [local case](results-delay-local.md),
the one count lookup suffices for identical decisions on **all** evidence.
This is the single-function judgment, before any list-level duplicate
test. Both hosts replayed the four successful local deductions. Every
one of their 70 shorter prefixes still produced exactly the same request
or refusal after adding a fresh name and a second binding behind the
chosen one. Moving a 17-byte stack promise ahead of the 16-byte promise
made every complete deduction fail the stack check.

Both hosts repeated the theorem and trial runs. Twenty-two separate
changes to the arguments or claims stopped the proofs. The original
sources produced the original reports again. With the modules from the
[local study](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delay_local.py) built, compile `FuturePieces` and
`VerdictScope` in that order in the same Lean project, then run
`lake env lean ../paper/EXPERIMENTS/ScopeTrials.lean` from `proof-core`.

The [study](prereg-verdict-scope.md) establishes equality of decisions,
not satisfaction of the promises. Carol must still verify the additional
functions and establish that calls reach the right code. No supplier
was brought in, and the delay caller still has no ordinary certificate.
