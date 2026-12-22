# What one spare state costs

Suppose Carol already has a proof that a library computes the bitwise
XOR of **every three-byte message**. She wants the running agreement:
start with one byte, feed any number of further bytes, then read the XOR
of all the inputs. How many more answers does she need?

Count one question for the final reply to a fresh nonempty message.
Carol can choose the next message after seeing earlier replies. A
missing answer counts as a failure. She cannot inspect the storage or
read the code in this experiment. The operations are deterministic
where defined and may be partial.

The table counts distinct storage states, not bits. The number of
questions is a worst-case requirement **in addition to** the three-byte
guarantee.

| States | Further questions | What to ask |
|---:|---:|---|
| 256 | Minimum 1 | [Two zero bytes](results-one-observation.md) |
| 257 | Minimum 257 | All 256 single bytes and any one positive even length |
| 258 | At least 65,536 | Every two-byte message is individually necessary |

The last row is a lower bound. It does not say that all pairs suffice.
These costs do not apply to a supplier who can give a direct proof of
the representation and transition laws.

## An error that only one question can find

Pick any first byte, say 42. Store all ordinary checksums as themselves.
Use the one extra state only for `start(42)`. Feed treats this state as
42; readout returns 43.

Every answer on every message of length two or more is right. Of the
one-byte messages, only 42 is wrong. Carol must ask about 42. Since
we could have picked any byte, she must ask about every one of them.
She also needs an even length. A library that flips the low bit on
every feed gives the right answer on every odd length, because there
are then an even number of feeds.

Choosing questions adaptively cannot save a question in the worst case.
Follow the path where all the answers are right. Each example above
would have followed that same path if its distinguishing question were
missing. [SpareQuestions](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SpareQuestions.lean) proves the lower bound
and gives a procedure attaining it.

## Why nothing else is needed at 257

Write down the intermediate states of a successful conversation:

    start(a) → s     feed(s, b) → t     feed(t, c) → u     readout(u) → a XOR b XOR c

Call `s` a starting state and `t` a middle state. A state can belong to
both sets. Label a starting state by its first input. Label a middle
state by the XOR of its first two inputs. The labels are well defined:
appending zeros to complete a triple would expose a conflict.

The 256 first inputs therefore give 256 distinct starts. Feeding all
256 possible bytes to **any one start** gives 256 distinct successors.
Each of these sets misses just one of the 257 states. In particular,
there are states with both labels.

Take two such states. They have a common successor, possibly via
different inputs. Look at one route into that successor. Its middle
label is the starting label of the predecessor XOR the input. Its
readout is the middle label of the predecessor XOR that same input,
by the guarantee on triples. The input cancels when we XOR those two
results. Both routes give the same difference `k` between the predecessor's
labels.

Every middle state has a predecessor with both labels. If its original
predecessor is never a middle state, that predecessor must be the sole
state missed by **every** start's successors. Any start in the overlap
can therefore reach the middle state in question. It follows that

    readout after (a,b) = a XOR b XOR k

for every pair. [SpareState](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SpareState.lean) also explains a puzzle
from the [earlier calculation](results-two-bits.md). If two tables give
the same complete conversations on triples, apply this argument to
the steps they have in common. They must agree on the two-zero reply.
They can still differ on the immediate readout of one first byte.

Suppose now that all immediate readouts work. From a starting state a
feed leads to a middle state. From a middle state outside the starts,
a feed must either stay there or enter a starting state: there is only
one state outside the starts. Throughout that set we can use readout to
interpret storage. Each feed contributes its input and the same `k`.
[SpareWalk](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SpareWalk.lean) proves the result for every positive length.
One even length reveals `k`; zero gives the running agreement.

## Two limits

* **The immediate replies matter even for long messages.** At 257 states
  it is possible to get every pair and every triple right yet answer
  zero on `(0,0,1,0)`. Use the spare as the start for zero. Read the
  spare as one, but feed from it as if it were zero. From ordinary zero,
  feeding one writes the spare. The four states on that message are
  spare, ordinary zero, spare, ordinary zero. The right answer is one.
* **One more state changes the price again.** At 258 states pick any
  two-byte message `(a,b)`. Reserve one state for starting with `a` and
  another for having seen exactly `(a,b)`. Read only the second state
  incorrectly. On any further input, resume with the correct checksum in
  an ordinary state. The sole wrong answer is on `(a,b)`. Thus even all
  other messages together cannot replace that question.

[PairException](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/PairException.lean) proves both examples. The second
one works for any choice of the pair, not just two zeros.

## Independent calculation

The [table calculation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/spare_state.py) uses bits instead of bytes and
three storage states. Of 1,769,472 deterministic tables including all
patterns of missing entries, 792 meet the premise about triples.
Among those, 720 give both single bits correctly, 48 give a wrong bit
on one of them, and 24 lack a reply on one of them. Of the 720, exactly
360 satisfy the law. Starting with the tests `0`, `1` and `00`, dropping
either single bit admits 18 more tables. Dropping `00` admits 360 more.

We compared the rule above with the tables that actually agree at all
reachable states, for every subset of the 62 nonempty bit strings of
length at most five. At each question we count both choices: ask it or
skip it. We group choices that leave the same tables and cover the
same test classes. The resulting 38 groups account for all `2^62`
subsets. The two criteria agree in every group.

Both hosts reproduced the [registered study](prereg-spare-state.md)
in fresh directories. All 36 new axiom reports use only standard
axioms. The controls detected 62 isolated changes to the Lean proofs
and 16 to the calculation. These are mathematical operations, not a
new verification rule or a claim about a particular machine library.

To repeat from the repository root:

```sh
set -e
(
  cd proof-core
  mkdir -p .lake/build/lib/lean
  for m in OneAnswer AnswerLimits CommonSteps SpareState SpareWalk SpareQuestions PairException; do
    lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" \
      "../paper/EXPERIMENTS/$m.lean"
  done
)
python3 -B paper/EXPERIMENTS/spare_state.py
```
