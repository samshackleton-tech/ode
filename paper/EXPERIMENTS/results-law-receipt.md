# Two equations instead of a test message

Bob wants a library for a running XOR. He gives it a byte to start,
feeds it more bytes and can ask for the checksum at any time. He keeps
the storage between calls. He wants to prove his caller before he
knows how the library encodes that checksum.

The supplier defines three mathematical functions: `initial` for start,
`absorb` for feed and `answer` for readout. Carol can require these
facts at the entries named on the left:

    start(x):     answer(initial(x)) == x
    feed(s, b):   answer(absorb(s, b)) == answer(s) ^ b

For example, the second line says that reading after a feed gives the
old reading XOR the new byte. It says nothing about **how the state is
stored**. It applies even to a state no message produces.

With the verified contracts of the three operations, these facts suffice
for every nonempty message. The proof uses **no sample answers**.
It covers storage values from 0 to `n − 1` for any `n ≤ 2^64` on
both targets. This page fixes the [recipient's procedure](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/entry/accept.py)
before the [trial](prereg-entry-laws.md) of adding the evidence to
existing libraries.

## Why the result follows

Consider an ordinary proof that carries the first equation in a
`check 0` block for start. What gives Carol the right to use it?

1. [Follow the verifier](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/EntryFacts.lean) through the first instruction
   lookup, any initial trace steps and all checks at that point. Demand
   the exact assertion at entry, with no local bindings for registers or
   stack slots. A successful verdict establishes the assertion in the
   original argument environment at every legal entry. An assertion
   somewhere else might be on a path that no execution takes.
2. [Get actual values](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawCalls.lean). Equality in a proof can also
   mean that neither side has a value. For each argument of each role,
   construct a legal entry, with the return address and the
   arguments in their prescribed locations. Use the verified program
   to get a return. The **whole register** is in range and its value is
   the one specified. Every possible return agrees. All the calls use
   the same set of programs. In this model the code starts at or above
   address 4096 and the library has no read-only data.
3. [Read the storage](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawReading.lean). Give each storage value the
   meaning that the readout operation returns. The first equation
   establishes this meaning after start. The second gives the right
   update for every feed. Induction gives the answer at every length.
   Conversely, any interpretation covering every state must agree with
   readout and satisfy the equations.

The [substitution theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawLibrary.lean) compares two complete
libraries that meet these conditions. Start each on the same message:
they give the same answer, even with different storage bounds or
architectures. Two saved states give the same replies on **every future
continuation** exactly when they agree on readout now. One direction
uses the two equations; the other uses the empty continuation. This
compares two sessions. It does not give Bob permission to switch
libraries during a session or to copy a raw state between them.

## What the stronger agreement buys

Imagine 256 ordinary storage values and a spare one. Normal use always
stays in the ordinary states and gives the right answer. The spare
reads as zero. Feeding it any byte leaves it in place. No message of
any length can reveal the problem, yet feeding it a one should make it
read as one. [This example](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawReading.lean) has total, deterministic
operations. It separates a guarantee on reachable states from one on
**all** states.

With exactly one byte of storage, start must represent all 256 possible
first bytes. No two can share a state, since readout must distinguish
them. There is no spare. At this size the two agreements coincide and
the proof gives exactly the [premise Bob needs](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionMeaning.lean)
for his [earlier caller](results-session-caller.md). At larger sizes
we no longer need to count how many [test replies](results-spare-state.md)
might suffice for the weaker agreement.

## What the recipient checks

The experiment uses the byte layout of the [previous delivery](results-answer-receipt.md).
Carol supplies a target, the contract ID she chose and **one object**.
The ID still names the XOR of three bytes. The two laws are a separate
request. The reader checks the same caller, local contracts, definition
signatures, jump, symbols, padding and relocations as before. It takes
evidence only from the object's `.ode.proof` section and requires the
full application audit by both ordinary verifiers. It neither executes
the supplier code nor runs the prover.

The [additional decision](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawReceipt.lean) checks the decoded declarations,
physical placement, all proof sections and the ordinary verdict. Then
it asks for [both designated facts](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawOrder.lean). The [proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawSound.lean)
shows exactly which decoded jobs get each answer. A positive answer
gives the library law from the three verified routines alone. It also
discharges the earlier caller proof with only Carol's formula in the
conclusion. A missing fact gives **no proof found**
by this procedure. It is not a proof that the equation is false.

The theorem starts at the decoded job. For correspondence to the bytes,
Carol relies on the readers, decoders, tables, layout checks and her
installed tools. The additional decision has a Lean proof, not a second
implementation. The theorem concerns the machine models, not a general
linker or hardware. Nothing changes in either ordinary verifier, including
the [reported difference on shorter evidence](results-two-bits.md).

## Checks before the trial

Take the original objects for Direct, Flip, Mask and Drift on x86-64
and AArch64. On both hosts all eight earned **shown** for the application
and **no proof found** for the entry laws. None carries these checks.
That is the point of trying the originals first: the recipient cannot
silently substitute an earlier result about these libraries.

Each process had 23 local files and one object, with no producing
toolchain. We compared the complete statement, proof records and
instruction table at all three engines. They matched byte for byte.
Changing the contract ID or the target stopped every delivery.
Restoring the choices restored all eight reports.

On Linux x86-64 and Apple silicon, a fresh build reproduced each host's
engine byte for byte. The 33 axiom reports for the new proofs use only
standard axioms. Each of 101 isolated changes broke its intended proof;
restoring the original source restored the result. These checks do
not yet tell us whether the suppliers can produce the extra evidence.

## Reproduction

With the [ordinary verifiers](results-answer-receipt.md#reproduction)
installed and an [original object](results-session-link.md#reproduction)
in `choices`, run from the repository root. The build also checks the
soundness theorem. The original object should give exit status 2 for
missing evidence. A positive decision would give 0.

```sh
set -e
(
  cd proof-core
  lake -d ../paper/EXPERIMENTS/entry build
)
id=ejzvjlh4x5fsyg63eghg42yezyy3brnxoun2nopcdvpt7uzqwroq
rc=0
ODE_PROOF_CACHE=0 python3 -IB paper/EXPERIMENTS/entry/accept.py \
  x86_64 "$id" choices/x86_64/direct.o || rc=$?
test "$rc" -eq 2
```
