# Which promises must Carol establish?

Base `93962c3`. The [least set](results-least-imports.md) characterizes
which names a fixed proof needs for successful replay. The [service
theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Selected.lean), in contrast, asks for the meaning of every
first answer in the starting list. Can Carol use the list for replay
but establish service only for the required names?

## Prediction

Fix a successful ordered list of clients, with proofs, definitions,
read-only pieces and initial bindings fixed. For a name, its service is
`Selected.Entry` for the first contract found at that name in the
client's vocabulary. Test the following equivalence in an arbitrary
world, before asking for any conclusion about execution:

* Some restriction by name still passes and all its first answers have
  service.
* All names identified by the single deletions have service.

If true, prove that either premise suffices to obtain the entry of each
linked client. Preserve the second result pass and the ability to read a
contract in another vocabulary. Check whether Carol can instead use any
one successful restriction and its service premises without computing a
minimum at receipt. Do not assume that merely keeping a name proves its
service.

## Distinguish replay from meaning

Use the same mathematical caller with an input below 64 and tail calls
to `small` and `large`. Test whether the two-path proof needs the name
`large` even though Carol can justify the very same body without a
service premise for it using the other proof. Check the order of the
quantifiers: is this merely a conditional implication, or can we exhibit
an actual world with legal inputs and no entry under that name? Seek a
witness using existing laboratory mathematical descriptions only. Do
not use a false precondition, an impossible supplier obligation or an
empty world as evidence of an executable start.

Prove the general results in Lean. Test dropped required names, a wrong
first answer, absent code and a missing link. Distinguish a missing
premise from a wrong computation. Run both hosts, caching off, with
isolated changes to statements and proofs. No actual supplier input,
object generation, new external contracts or evidence, changes to
production, live trial, hardware experiment or proof discovery.
