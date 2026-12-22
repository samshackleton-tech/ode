# A stronger promise is enough

The proof for start guarantees a result below 511. The proof for feed
covers every state below 512. Can Bob prove his caller from these two
promises?

**Yes.** The first promise gives more than the second one needs. The
two bounds need not be equal. Take the [Stamp control](results-wide-proof.md)
where we changed one digit in the start proof. The fixed procedure
reported **no proof found** because it asked for the same divisor
throughout. We proved the agreement without changing a byte of that
file or a line of the procedure.

## The two promises

Start a checksum with a byte `x`. Feed another byte `b` into the
stored word `s`. Bob wants to read the XOR of all the bytes at the
end of any nonempty message. He chooses one library for the whole
message.

Let `P(s) = s % j` and `Q(s) = s % k`. These are expressions in the
proof. The following four facts are about the three operations.

    A    read(start(x))         = x
    B    P(start(x))            = start(x)
    C    read(feed(Q(s), b))    = read(Q(s)) XOR b
    D    Q(feed(Q(s), b))       = feed(Q(s), b)

A and B say that start gives the right first reading and leaves a
state below `j`. C and D say that from a state below `k`, feed updates
the reading correctly and stays below `k`. If `j ≤ k`, every starting
state lies in the range where the feed proof applies. Induction on
the message gives the result.

The [transfer theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/TwoMaps.lean) needs less. It works for any two
maps for which every state kept by the first is kept by the second.
Here, kept means that the state itself is the only possible result.
The maps may even be relations. The operations can be partial but must
be deterministic. A supplies the first reading; C then supplies each
needed feed and reading. Equality between two missing results would
not suffice.

## The original files

The [fixed procedure](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideReceipt.lean) requires **one common divisor**
in all the relevant entry checks. We left that procedure alone. A
[separate proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BoundEntries.lean) takes just the verified operations
in the same placement. It reads A and B at entry to start, C and D at
entry to feed. The operations still owe their contracts throughout
the declared ranges. In particular, feed and readout must accept all
65,536 stored words. From their verified results the proof derives the
two promises about actual calls.

We applied the [new argument](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BoundReceipt.lean) to the same objects
as before, on x86-64 and AArch64. Each row below describes two files,
one for each target. The ordinary application was **shown** in every
case. The last column asks what follows for the running agreement and
Bob's caller by comparing the bounds after checking the four facts.

| Library | Start | Feed | Fixed test | Inclusion argument |
|:--|--:|--:|:--|:--|
| Low | 256 | 256 | shown | shown |
| Stamp | 512 | 512 | shown | shown |
| Low | 257 | 256 | no proof found | 257 exceeds 256 |
| Stamp | 511 | 512 | no proof found | shown |

In the other four files, with no extra facts, neither argument applies.
The last row discharges the premise of [Bob's proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideFreeze.lean)
without using the formulas for Stamp, a sample reply or the success of
the three-byte computation. The third row makes **no negative claim**
about Low. Its actual starts all fit. The bound 257 alone would allow
one that did not.

## Exactly what triples add

Consider **all** total deterministic libraries with `n` storage values,
numbered from zero, and any `j` and `k` from 256 through `n`. The
[sharp bounds](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/TwoBounds.lean) distinguish two questions:

* The four facts alone force correct replies exactly when `j ≤ k`.
* Add correct replies on all triples. That suffices exactly when
  `j ≤ k` or `n ≤ k + 1`. Triples ending in zero give the same boundary.

Why one extra state? Suppose just one state lies outside the range
covered by C and D. Starting there, feed `b` and then zero. If the
first feed enters the range, the zero preserves its reading. If the
first feed stays outside, it must be back at the start. We know
that feeding zero from that start preserves its reading. Either it
stays there, or it enters the range and the triple `x, 0, 0` tells
us the reading. Thus `x, b, 0` tells us the right reading after `x, b`
in either case. This accounts for every possible transition from an
exceptional start.

With **two** states outside and `j > k`, start zero at state `k`,
where it reads as zero. Feed zero there and enter state `k + 1`. Let
this state read as one but feed as if its reading were zero. All other
starts and feeds can use ordinary byte states. The pair `0, 0` gives
one. Every triple gives the right answer. The second extra state need
not be a possible start.

## The price of observing replies

If `j = n = k + 1`, the four facts leave room for an error, and the
[exact worst case](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BoundQuestions.lean) is 65,536 questions. Each
question starts afresh and reveals only the final reply. Take all
ordered pairs of bytes and append zero to each. The argument above
proves sufficiency.

To see the lower bound, pick any pair `a, b`. Start at `k` on `a`,
reading as `a`. Feed `b` there and return an ordinary state representing
the **wrong** checksum. All other feeds return ordinary states with
the right update. No question beginning differently can detect this
choice. Even a procedure that picks each message after seeing every
earlier reply must cover every pair as a prefix on the path where all
replies are right.

## A finite cross-check

We [enumerated](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/two_bounds.py) total operations for one-bit inputs and
replies. There are 16,829,960 tables in all for two, three and four
storage values. A failed immediate reading rules out every choice of
feed for that start and readout. For the remaining tables we followed
all reachable pairs of stored value and checksum. A separate count
worked backwards, removing states with wrong updates or transitions
into states already removed.

Both counts agreed for all 14 combinations of storage size and bounds.
Here are the four with `j > k`. The last three columns count libraries
among those meeting the four facts. A triple test counts a library if
every triple in that test gives the right reply.

| n | j | k | Four facts | Triples ending in zero | All triples | All messages |
|--:|--:|--:|--:|--:|--:|--:|
| 3 | 3 | 2 | 72 | 44 | 44 | 44 |
| 4 | 3 | 2 | 4,096 | 2,512 | 2,392 | 2,348 |
| 4 | 4 | 2 | 7,168 | 3,056 | 2,804 | 2,712 |
| 4 | 4 | 3 | 5,376 | 3,600 | 3,600 | 3,600 |

The second row illustrates the distinction: 44 incorrect libraries
pass every triple. The two triple tests have the same boundary for a
**guarantee**, but need not admit the same individual libraries.

As a further finite comparison, we tried all 256 subsets of the eight
triples. In each row with one state outside, 36 subsets suffice. For
each first bit `x`, include `x, 1, 0` and at least one of `x, 0, 0` and
`x, 0, 1`. This describes the sufficient subsets exactly in these bit
trials.

## Evidence and limits

Each host reproduced the twelve original application files byte for
byte. We used both ordinary verifiers and the fixed reader on the
originals with the proof cache off. At each engine, including the
additional experiment, we compared the complete statement, embedded
proof records and instruction table. Within each receipt they agreed.

In each file with different bounds we removed A, B, C or D, changed the
start divisor again or changed the argument binding in C. In all 24
cases the ordinary application still passed. The fixed reader still
gave **no proof found** for the running agreement. The additional
experiment now stopped at the missing or different obligations. The
original results returned when we restored the files.

The 28 new axiom reports used only standard axioms. All 87 isolated
changes to the final formal arguments and 22 changes to the finite
calculation broke the intended checks. Fresh builds on Linux x86-64
and Apple silicon reproduced the results without the theorem about
Stamp's particular definitions. No library code ran.

Carol relies on the readers and decoders to connect object bytes to
the jobs in the proofs. The ordinary verdict has two implementations.
The additional arguments have Lean proofs, not a second implementation.
This experiment changes neither the receipt procedure nor any contract.
The examples at the sharp bounds are mathematical tables. Whether the
ordinary proof records can carry a failing example with the same bounds
as Low's control is a [separate question](prereg-two-bounds.md).

## Reproduction

Start with the [frozen wider callers](results-wide-receipt.md#reproduction)
in `wide-callers` and the two
[ordinary verifiers](results-answer-receipt.md#reproduction). From the
repository root, run the finite calculation, build the proofs and repeat
the [object comparison](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/bounds.py). Only the experiment rebuilds
the suppliers. Each recipient gets one object, the target and Carol's
contract ID. All proof records come from that object's `.ode.proof`.

```sh
set -e
export ODE_PROOF_CACHE=0
python3 -B paper/EXPERIMENTS/two_bounds.py
(
  cd proof-core
  x=../paper/EXPERIMENTS
  lake -d "$x/wide" build
  for m in AnswerLimits CommonSteps SpareState SpareWalk SpareQuestions \
           TwoMaps TwoBounds BoundQuestions BoundEntries BoundReceipt; do
    lake -d "$x/wide" env lean -R "$x" \
      -o "$x/wide/.lake/build/lib/lean/$m.olean" "$x/$m.lean"
  done
)
python3 -IB paper/EXPERIMENTS/wide/bounds.py wide-callers
```
