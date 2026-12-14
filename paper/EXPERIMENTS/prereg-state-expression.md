# Can an expression skip a broken state?

Base `485d77b`. Suppose Bob's checksum library can reach state 512
but never state 256, and feeding zero at 256 changes the reading.
A proof that keeps **every** state below some bound cannot both keep
512 and skip 256. Can an ordinary expression in the proof describe
exactly the states the library needs?

## What an expression can say

Keep the [running agreement](results-live-states.md). Bob chooses
one library per session. After any nonempty message he wants the XOR
of its bytes. Start takes the first byte, feed takes the current state
and another byte, and readout gives the answer. The operations are
deterministic and total on their declared domains. The state is a
number from zero through `n − 1`, for positive `n`.

Use the same [four entry facts](results-wide-receipt.md). Write `T(z)`
for a copy of a single expression with `z` in place of **each** `s`:

    A    answer(initial(x))          == x
    B    T(initial(x))               == initial(x)
    C    answer(absorb(T(s), b))     == answer(T(s)) ^ b
    D    T(absorb(T(s), b))          == absorb(T(s), b)

Here `initial`, `absorb` and `answer` describe the three operations.
`T` is notation on this page, not a call, declaration or machine
operation. Use the existing [decoded expressions](../../proof-core/Contract.lean)
with natural number literals, the name `s` and binary arithmetic
`+ - * / %`. A remainder by a literal is one example.

Try to prove or correct these predictions in Lean:

1. Every table from the finite state space to itself has such an
   expression. Try even tables with missing entries. One construction
   to test uses the difference of two integer quotients as a one at
   position `i` and a zero elsewhere:

       (s + (n − i)) / n  −  (s + (n − 1 − i)) / n

   Use constants for the offsets. Try storing each result plus one
   and zero for a missing entry, then subtracting one at the end.
   Independently test all partial tables on one through six states.
2. The four assertions are true for some such expression **if and
   only if** the running agreement holds. Try to keep exactly the
   reachable states, both with a total map and with a map defined
   only there. For the forward implication try to require no premise
   at all about the value of `T` away from states it fixes. An Ode
   equality compares possible values: two missing results agree.
   Establish the existence of every result used.

This asks about the meaning of expressions. It does not presume a
size limit, a proof search procedure or even the existence of ordinary
deductions for every true assertion.

## What the supplied proof establishes

Keep the [wider callers and fixed procedure](results-wide-receipt.md).
Try a separate Lean test. Take candidates only from actual C assertions
at feed entry. Require the same expression in all the indicated places,
with the original argument bindings at entry. Prove exactly what the
test detects. Use the three verified operations alone to establish the
agreement on actual calls and supply the premise of Bob's caller proof.
Use neither a sample reply nor the three-byte result in that inference.

Apply the argument to the twelve original [Low and Stamp](results-wide-proof.md)
files and the four [Toggle](results-toggle.md) files that passed the
ordinary application audit. Expect a common expression just where the
four facts give one common divisor in these files. Keep the earlier
[inclusion result](results-two-bounds.md) separate. Publish, compare
and report the proof, the test and its application to these objects
**before** writing any new supplier code, operation bodies or records.

Then try a library with a reachable state above a broken one. Seek
proofs both of the running agreement from ordinary records and of the
failure of **every** single remainder bound for those operations.
Compare the same code with and without the four facts. Count evidence
bytes and instructions. If a step fails, distinguish a false claim, a
missing obligation and a limit of the available deductions.

Use both targets and repeat on both hosts. Each producer sees only
its own work, the order and tools. Assemble only from objects. For
receipt use Carol's contract ID, the target and one object. Take proof
records only from that object's `.ode.proof`. Require both ordinary
verifiers with the cache off. Compare the statement, records and
instruction table at the engines. Change individual premises,
bindings, occurrences and deductions, then restore the originals.
Keep earlier readers, installation, rules, semantics and contract
identity fixed. No live models, timing or native runs of library code.
