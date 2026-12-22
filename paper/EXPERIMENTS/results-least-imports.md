# What does this proof really need?

Consider a caller whose input is below 64. It ends with a tail call:

    if n < 64 then go to small else go to large

Which promises does Carol need to replay Bob's proof? The code alone
cannot tell her. Here are two proofs of the same caller, with the same
contract and the same two promises available.

* **Check both paths.** The verifier asks for both promises. Without
  `large` it stops, even though no admitted input goes there.
* **Rule out the second path.** The entry gives `63 − n ≥ 0`. The second
  path would give `n − 64 ≥ 0`. Add them to obtain `−1 ≥ 0`. The verifier
  now needs only `small`.

[ImportTrials.difference](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ImportTrials.lean) proves this difference in
Lean. If we widen the domain by one input, 64, the second proof fails.
The first still works.

## A least set, not just a small one

Fix a successful replay. Keep the code, contracts, annotations, proof
items and verification order fixed. Remove imports **by name** from the
initial list. Keep all entries of a retained name, in the same order.
This preserves the first answer to every lookup that still succeeds.

[The theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LeastImports.lean) says there is a unique least set of
names. A restriction succeeds **if and only if** it contains that set.
There is a direct way to characterize it:

    For each name, remove that name alone from the original list.
    Keep the name if replay then fails.

Everything this test lets us drop individually can be dropped together.
We need not try combinations to establish that fact. This is a theorem
about a fixed proof, not a new search procedure for the recipient.

Why does it work? Imagine two successful replays under different
restrictions. They start with the same symbolic state and evidence.
Whenever they reach a call, both must find a promise, and the two answers
must agree. So both take the same next step and consume the same items.
The common names suffice for that step. This continues through loops,
joins, tail calls and the second pass for the result. [Joint.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Joint.lean)
proves the argument for the verifier itself, including the remaining
proof items at each step.

It follows that the intersection of two successful sets succeeds. We
can also put back any names from the original list. A name that would
collide with a client's definition could not have been in a successful
initial list. Taking intersections over the finite list of deletions
proves sufficiency. Conversely, if a successful restriction omits a name,
put back everything except that name. The single deletion must succeed.

### Why names and not list positions?

Suppose the same promise occurs twice under one name. Either position
alone works, but the empty list does not. There is no least set of
positions. And if two entries under the same name differ, deleting just
the first can change the answer rather than remove the name. These are
examples about lookup in the verifier, not permission to deliver two
functions with one name.

Nor is this a theorem about arbitrary additions. A new name can still
[collide with a definition](results-verdict-scope.md). In a list of
functions an earlier definition can itself supply a later call. Only
the initial imports are candidates for removal.

## Four concrete judgments in the kernel

In the [earlier delay experiment](results-delay-local.md) a general Lean
theorem used two local verdicts to prove the service of a caller on each
architecture. We evaluated the four verdicts by running the verifier.
Could we remove those verdicts as premises of the proof?

[DelayClosed.conditional](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayClosed.lean) does so. Lean's
`decide +kernel` asks the kernel to reduce each fixed local judgment on
the actual hand-written items. The conditional service theorem now asks
only for the match to the specified instructions and the count service
at the chosen name. It has no premise asserting that a verifier returned
yes. [DelayClosed.least](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayClosed.lean) proves that for each of these
four proofs the one count name is necessary and sufficient, even starting
with extra names, if the first count promise is the chosen one.

This does not make two local proofs into an ordinary Ode certificate.
The correspondence between the object, its decoded description and the
processor is a separate question. No counter implementation was supplied.
And a call that a particular proof can ignore may still matter to the
linker. The least set is a property of **replay**, not of deployment.

## Checks

The [trials](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ImportTrials.lean) compared the prediction from individual
deletions with all 416 restrictions across nine examples on each host.
They agreed in every case; 176 restrictions passed. Both hosts checked
the four original judgments and the four contrary results after removing
the last proof item. The latter are proofs of rejection, not conclusions
drawn from failed attempts to prove acceptance.

In an early negative test, reporting a failed reduction and matching the
changed statement against later uses consumed excessive memory. We stopped
that run. The final proofs use a short diagnostic on kernel failure and
rewrite the exact verdict rather than asking the elaborator to compare
whole computations. Neither change can turn a failed proof into a success.
We repeated the changes in isolation and checked the original reports
again. In total 46 isolated changes stopped the corresponding proofs.

To repeat the [registered study](prereg-least-imports.md), build the
[local delay modules](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delay_local.py). In the same pinned Lean project
compile `FuturePieces`, `Joint`, `LeastImports` and `DelayClosed` in order,
then run `lake env lean ../paper/EXPERIMENTS/ImportTrials.lean` from
`proof-core`. The declarations report their axioms. The finite enumeration
is a test, separate from the proofs.
