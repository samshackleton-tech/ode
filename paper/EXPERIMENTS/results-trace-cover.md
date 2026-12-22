# When do proofs by cases cover the trace?

Suppose Bob proves a program correct at zero and again for every positive
input. He also proves that within each case the instruction and address
trace is always the same. Can Carol conclude that the trace never depends
on whether the input is zero?

No. A program could take one path at zero and another at every positive
input. Both proofs would pass. They never compare the two paths.

Now put **one** in both cases. The first proof compares zero with one.
The second compares one with every positive input. Take a trace of an
actual run at one. Both comparisons use that trace, so they give the
missing comparison by equality. This argument needs neither a branch in
the program nor a rule that picks a particular run.

## An exact test

Call the part of a start that the trace may depend on its *view*. For
example, two starts might differ in the input length but agree on the
placement of the code and stack. We need to compare only starts with the
same view.

Draw a dot for each legal start. Within each case, join every pair of dots
with the same view. Include a link from each dot in the case to itself.
The local proofs suffice for arbitrary observations **if and only if**:

1. Every dot belongs to a case.
2. Any two dots with the same view are connected by a chain of links.

Each local proof must establish the claim about each start, the existence
of a run there, and equality for **every** choice of runs at the two ends
of each link. A start can have many possible runs. For each intermediate
dot choose any one run and use it in both adjacent comparisons.
[The proof of sufficiency](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/TraceCover.lean) uses no axioms.

For necessity, a missing start could be the only one where a claim about
individual starts fails. If two dots of the same view lie in different
components, let the observation be a single bit: can we reach this dot
from the first one? The bit agrees on every link and differs at the two
dots. So even checking the inference for all Boolean observations suffices
to characterize it. This is a limit on what follows from the local claims
alone, not a claim that a particular program produces different traces.

## Two ways an overlap can fail

With two cases, the test simplifies. Cover every start. Then, for each
view that occurs on both sides, find a start of that view in both cases.
The following two examples each use cases covering lengths 0 and 1, and
lengths 1 and 2.

* **Wrong placement.** Suppose the only common start is at length 1 with
  the stack at a different address from the starts at 0 and 2. Neither
  local proof need compare its endpoint with the common start. The traces
  at 0 and 2 could differ even though those two starts agree on placement.
* **No run.** Give all three starts the same view but remove every run at
  1. Every comparison with a run at 1 now holds vacuously. The observations
  at 0 and 2 can still be opposite bits. The theorem `emptyMiddle` gives
  this example explicitly.

## Independent finite test

[The trial](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/trace_cover.py) enumerates one to four legal starts, all ways
to group them by view, and one to three labelled cases. Every case can be
any subset, including the empty set. At each start it tries both truth
values of the individual claim and all four sets of possible Boolean
observations, including no observation. It stores the truth table of each
local claim as bits, intersects the tables, and tests whether any row
passes locally but fails globally. It compares this implication with a
separate graph walk.

Of 68,622 families, 29,355 justified the inference. The tests agreed in
every case, including all 4,196 families with two cases where we also
checked the simpler overlap test. Both hosts produced the same counts.
Four controls exhibit a missing start, disjoint cases, wrong placement
and a missing run. Fourteen separate changes to the Lean argument or its
claims each stopped the proof. Restoring the source restored all four
axiom reports.

To repeat the checks, run these commands from the repository root with
the pinned Lean toolchain and Python 3:

    (cd proof-core && lake env lean ../paper/EXPERIMENTS/TraceCover.lean)
    python3 -B paper/EXPERIMENTS/trace_cover.py

This settles the first question in the [study](prereg-trace-cover.md).
For the [delay caller](results-delay-semantics.md), we still have to show
that a legal start at length one exists for every required comparison,
and that a local proof can cover each proposed case. This result alone
gives no verdict for either caller.
