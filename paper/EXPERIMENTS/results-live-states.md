# Which states must the proof keep?

A library can get every message right and still fail the
[two entry equations](results-entry-laws.md). Suppose it has two ways
to store zero. The first works. The second reads as zero but stays at
zero on every feed. If no message can reach the second state, why should
Bob have to care about it?

He need not. The supplier can give Carol a map in the proof that leaves
the first zero alone and sends the second to the first. **Bob never
applies the map.** He uses the library exactly as it is.

## Four equations

Start takes a byte. Feed takes a storage value and a new byte. Readout
returns the checksum. Let the proof supply a map `P` from storage to
storage. Here is the [test](prereg-live-states.md), written as equations
on all inputs:

    A    read(start(x))       = x
    B    P(start(x))          = start(x)
    C    read(feed(P(s), b))  = read(P(s)) XOR b
    D    P(feed(P(s), b))     = feed(P(s), b)

The operations and the map may lack results. Where they have results,
these must be unique. An expression with a missing argument has no
result. Equality means the two sides give the same results, so two
missing results agree. Why can we still count on getting a reply?

Take a state `s` that the map keeps, meaning `P(s) = s`, and suppose
it reads as `x`. The right side of C has a value: `x XOR b`. The left
side must have it too. So the feed must give an actual next state, and
reading it must give the new checksum. D now says the map keeps that
next state. A and B start the argument. Equality between two missing
results can never excuse a missing reply on a message.

[The proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LiveStates.lean) even works if the proposed map is a
relation with several possible results elsewhere. B and D force it
to give exactly one result, the state itself, wherever the argument
needs that fact.

## Exactly the original agreement

For deterministic operations, the following claims are
[equivalent](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LiveReach.lean):

* Every nonempty message has an answer, exactly its XOR.
* One interpretation of storage satisfies the [three laws](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean)
  for start, feed and readout.
* Some map satisfies A, B, C and D.

Here is the converse construction. Associate each state a message reaches
with the XOR of that message. Every reached state can be read. To see
that a feed exists, append one byte to the message. The longer message
must have an answer. Determinism takes it through the same states up to
the new byte.

Now keep exactly the reached states. On any other input, either give no
result or send it to the starting state for zero. Both choices work.
The first gives the **least map**: every solution contains every one of
its input-output pairs. The second gives a total map that is idempotent:
applying it twice does the same as applying it once. Neither construction
says how cheaply a supplier can write the map.

## When can we use a standard map?

Two [simple choices](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LiveChoices.lean) are to keep the state as it is
or to start over with its readout. Starting over works for a correct
library exactly when no checksum has two reachable encodings.

* **256 states.** The first byte alone needs all 256. Every solution is
  the identity. If Carol prescribes it, only A and C remain to check.
* **257 states.** If all the states can occur, the identity is again
  compulsory. Otherwise only the starting states can occur, so starting
  over works. Each choice can fail where the other succeeds.
* **258 states.** Neither choice need work. Give zero **three** encodings.
  Use the first to start at zero, the second when a feed gives zero and
  never use the third. The first two behave correctly. The third reads
  as zero and stays put on every feed. Starting over would move the
  second zero, which the proof must keep. Identity would keep the
  third, where C is false.
  A map that moves only the third to the second works.

## Can we drop an equation?

If Carol checks a map the supplier chose, rather than prescribing the
identity, A and C alone do not suffice even at 256 states. A map sending
every state to zero would test feeds at just one state. B suffices to
rule this out, as does D if the map has a result somewhere. From one
reading, varying the next byte requests all 256 possible replies.

At 257 states **each equation matters**, even for total operations and
a total idempotent map. These [examples](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LiveByte.lean) give wrong
answers while satisfying the other three equations:

* Without A, always start at zero. Even the message `1` fails.
* Without B, start zero in the state that stays at zero, outside the
  map's image. The message `0, 1` fails.
* Without C, ignore all feeds. The message `0, 1` fails.
* Without D, start correctly but use the state that stays at zero
  whenever a feed gives zero. The message `0, 0, 1` fails.

## Independent calculation

We [enumerated](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/live_states.py) every deterministic partial library for
a one-bit checksum. We compared the equations with a separate exploration
of reachable pairs of a state and a checksum. The two decisions agreed
on all 6,561 tables with two states and all 1,769,472 tables with three.
Failure of A alone excludes 6,399 and 1,695,744 respectively. Only the
omission study needs to try any maps for those tables.

Two of the two-state tables are correct. With three states, the table
below groups the 360 correct libraries by which standard maps work.
Each row gives the number of libraries, then the number of valid maps
**per library**, first allowing missing results, then requiring a
result on every input.

| Standard maps that work | Libraries | All valid maps | Of those, total |
|---|---:|---:|---:|
| Identity only | 72 | 1 | 1 |
| Start over only | 240 | 3 | 2 |
| Both | 48 | 4 | 3 |

For example, in the second row the extra state can map to either
starting state or have no result. Keeping it would fail equation C.
In the third row that fourth choice works too.

That gives 984 valid library-map pairs, 696 with total maps. We also
tried all 16 subsets of the equations on every total library paired
with each total idempotent map. With two states, exactly ABC, ACD and
ABCD excluded every incorrect library. With three, only ABCD did.

These are mathematical results, not a claim that every such proof can
be written in Ode. The study adds no machine instructions, syntax or
verifier rules. Fresh builds on Linux x86-64 and Apple silicon reproduced
the calculations and all 46 new axiom reports. Only standard axioms
occur. We tried 64 isolated changes to the final proofs and 20 to the
calculation. Each failed at the intended step. Restoring the originals
restored the results.

## Reproduction

From the repository root, with the pinned Lean toolchain and Python:

```sh
set -e
(
  cd proof-core
  mkdir -p .lake/build/lib/lean
  for m in OneAnswer AnswerLimits CommonSteps SpareState LiveStates LiveReach LiveChoices LiveByte; do
    lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" \
      "../paper/EXPERIMENTS/$m.lean"
  done
)
python3 -B paper/EXPERIMENTS/live_states.py
```
