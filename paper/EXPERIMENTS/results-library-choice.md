# Every pair works. Three libraries fail.

Bob wants a running checksum. Start at zero. For each input byte, take
the bitwise XOR of that byte and the checksum. A query returns the
checksum and leaves the state alone.

Suppose Bob can switch between A and B as often as he likes, and likewise
between B and C and between A and C. Can he use all three in one session?

**No.** Here is a complete counterexample. In addition to the 256 ordinary
byte values, allow two more storage states, red and blue. Both mean zero.
Each library normally starts at zero, updates to an ordinary byte and
reads the value just described. These are the only exceptions:

* A starts at red.
* B, given red and a zero input, writes blue.
* C reads blue as one.

Now try three calls:

    A.start()       red
    B.update(0)     blue
    C.query()       1       expected 0

Without A, red cannot arise. Without B, blue cannot arise. Without C,
nobody reads blue incorrectly. Every pair works for **all finite
histories**, even when the next input and the next library depend on
previous answers. [The proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LibraryMarkers.lean) needs only one update
to exhibit the failure.

## What did Bob agree to?

A library implements the whole contract. Choosing a different library
for the next session is one thing. Choosing a different library for the
next call on the same state is another. No conversion of state occurs in
this example. Bob owns the storage, and no other writer intervenes.

* **A caller obligation.** Bob promises to select one library at the
  start and use it throughout that session. A proof of correct answers
  does not prove he kept that promise.
* **A guarantee with limited scope.** Each library promises correct
  answers for sessions conducted with it. This alone neither prohibits a
  switch nor promises a correct answer afterward.
* **A guarantee of interchange.** Bob may select any qualifying library
  at each call. Now the suppliers owe him the right answer after every
  legal mixture.

In the [direct and complemented libraries](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorSuppliers.lean), the two
updates are the same mathematical function. Change the selected library
for one update. Even the complete list of inputs and answers can be
identical. To check an obligation about selections, Carol needs evidence
about the selections. The author of the code is not such evidence.

## How many libraries matter?

For this checksum, if storage has at most `256 + r` possible states, the
[exact group bound](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LibraryGroups.lean) is

    max(2, r + 1) libraries.

If every group up to this size supports arbitrary switching, so does the
whole family. Count storage **states**, not bits. Pairwise proofs suffice
at 256 and at 257 states. At 258 states the example above is possible.
This is a bound on how many different libraries need to participate, not
on the number of calls.

Here is why. Suppose every group of up to `k` libraries works, where
`k ≥ 2`, but the whole family fails. List the storage states reachable
using at most `j` libraries. For `j < k`, every library agrees on the
answer there: add that library to the group and ask it.

1. Single-library sessions already reach at least 257 states **between
   them**. Each checksum can be reached by feeding one byte. If each
   checksum had just one representation across all those sessions, any
   library could continue from its own representation, so all mixtures
   would work.
2. Each increase from `j` to `j + 1`, up to `k`, must reach a new state.
   Otherwise all the old states and meanings are preserved by every
   possible next update. Even at the last step, **one reader from the
   group** can tell us what the new state means. If it was an old state,
   every reader agrees. This gives a common interpretation and rules out
   failure.

That accounts for at least `256 + k` states. Taking `k` larger than `r`
is enough. The [matching examples](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LibraryMarkers.lean) use a chain of
markers for zero. Each successive marker needs its own library and a
zero byte; only the final library misreads the last marker. With no
extra states the direct and complemented libraries already show why
testing each library alone is insufficient.

## Can a new supplier qualify independently?

Yes. Write `R(s, x)` for “storage state `s` represents checksum `x`.”
Require initialization to establish zero, update to preserve that
interpretation with the new checksum, and query to give the represented
value. A library need not use every representation the rule permits.

[LibraryChoice](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LibraryChoice.lean) proves the difference in order:

    One choice per session:   for each library, some R works.
    A choice at every call:   some R works for every library.

These are equivalences, not just proof techniques. In the second case
take the pairs reached by mixed histories. They give the least common
interpretation. For exactly one byte of storage, interchange even forces
the three mathematical operations to agree across libraries. It does
not force identical instructions.

Fix any interpretation that admits at least one library. Admit **all**
libraries that meet it. No outsider can join without breaking interchange.
For each outsider Q there is a member P that exposes the failure with
at most two updates. One of these three conversations goes wrong:

    Q.start → P.query                                  expect 0
    P.start → P.update(x) → Q.query                    expect x
    P.start → P.update(x) → Q.update(b) → P.query      expect x XOR b

P might not have been written yet. It can choose any permitted
representation of a checksum after one input. And where the rule assigns
no meaning, two permitted readers can disagree. [LibraryAdmission](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LibraryAdmission.lean)
proves the test exact when it ranges over the whole class. It also proves
that every nonempty family permitting all switches that cannot be enlarged
arises this way, with a unique rule.

This distinction matters for independent development. Suppliers can
prove the same rule separately. Bob can reason about checksum values
without inspecting that rule. If he has no need to switch, there is no
reason here to make suppliers agree on representations at all.

## Independent checks

The [table program](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/library_choice.py) repeats the [registered tests](prereg-library-choice.md)
with one-bit inputs and answers. It closes the reachable states under
all calls and, separately, enumerates every candidate relation. Each
fraction below counts groups that work out of all groups of that size
among the individually correct libraries.

| Storage states | Libraries | Correct alone | Pairs | Triples | Maximal families |
|---:|---:|---:|---:|---:|---:|
| 2 | 128 | 2 | 0 / 1 | None to try | 2 |
| 3 | 17,496 | 156 | 1,350 / 12,090 | 6,744 / 620,620 | 12 |

The two methods agreed. Trying each library against each full class
also agreed with the short tests. The marker examples with zero through
eight extra states failed as predicted for both bits and bytes; all 92
single omissions worked. Both hosts produced identical reports. Fifty-two
changes to Lean statements or arguments and twelve changes to the table
program failed their controls. These are results for deterministic
mathematical operations, not object-code verdicts or new Accord syntax.

To repeat, run `python3 paper/EXPERIMENTS/library_choice.py`. From
`proof-core`, compile the Lean files in order with the pinned toolchain:

```sh
mkdir -p .lake/build/lib/lean
for m in XorClient XorSuppliers LibraryChoice LibraryGroups LibraryMarkers LibraryAdmission; do
    lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" \
        "../paper/EXPERIMENTS/$m.lean" || exit 1
done
```
