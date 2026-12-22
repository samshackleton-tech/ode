# Can the proof choose which states matter?

Base `229d6cc`. The [two entry laws](results-entry-laws.md) give a
meaning to every storage value. But a [spare state](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawReading.lean)
that Bob never reaches can break those laws while every message still
gives the right answer. Can we ask for exactly the original agreement
without giving Bob a representation to maintain?

## The question

Start consumes the first byte. Feed consumes another. Readout returns
the XOR so far. The operations need only work within one session.
Keep the [relations on bytes](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean) and allow an arbitrary
storage type. All operations are deterministic where defined. They may
lack results. There is no premise about messages of any length.

Let the proof supply a mathematical operation `P` from storage to
storage. It too can be partial but must be deterministic. Bob never
calls it. Try these four equations on **all** their arguments:

    A    read(start(x))            = x
    B    P(start(x))               = start(x)
    C    read(feed(P(s), b))       = read(P(s)) XOR b
    D    P(feed(P(s), b))          = feed(P(s), b)

Here equality compares sets of results, as in an Ode assertion. Two
missing results agree. An operation applied to a missing argument has
no result. This is mathematics, not proposed syntax.

## Predictions to test in Lean

1. Such a `P` exists exactly when one [interpretation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean)
   works for start, feed and readout. Try to recover it from the fixed
   points of `P` that have readouts. Account for the existence of each
   result used; in particular, a missing result on both sides of C does
   not justify a feed.
2. This is equivalent to giving the right answer on every nonempty
   message. A total, idempotent `P` should always suffice, fixing
   exactly the reachable states. No witness can omit any of those
   states. Ask whether fixing just one state per checksum, by taking
   `P(s) = start(read(s))`, works as well.
3. With 257 storage values, expect every equation to be needed even
   when all four operations are total and `P` is idempotent. For each
   omission seek an example meeting the other three with a concrete
   wrong reply. Compare the situation at 256 values. Distinguish
   checking a supplied `P` from prescribing the identity operation.

## Independent calculation

For one-bit checksums with two and three storage values, enumerate all
deterministic partial tables. Compare existence of a witness with
exploration of reachable pairs. Count successful partial and total
witnesses, test the smallest fixed set and compare the identity and
start-after-read choices. For total tables and total idempotent witnesses,
classify all subsets of the four equations by whether they suffice.
Count cases excluded by a failed first equation without expanding the
other choices where that result already determines the answer.

Repeat on both hosts, check standard axioms and reverse the arguments
and calculations in isolation. No machine examples, native runs,
changes to Ode or Accord, production acceptance, payment or live model
calls. One question for later: can a supplier deliver this evidence as
ordinary entry facts, passing no new information to the client program?
