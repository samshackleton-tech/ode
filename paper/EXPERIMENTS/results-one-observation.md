# One more answer decides the whole byte agreement

Bob's [caller](results-session-caller.md) takes three bytes and
computes their bitwise XOR. He wants to use the same library for a
message of **any** positive length. What else does Carol need to know?

Suppose she already knows that these four calls finish and give the
right answer for every triple:

    s = start(a)
    t = feed(s, b)
    u = feed(t, c)
    readout(u) = a XOR b XOR c

If the library carries just one byte from call to call, she needs
one more answer:

    k = readout(feed(start(0), 0))

**Zero means every length works. Any other value means every even
length gives the wrong answer**, by exactly that XOR difference.
Every odd length works either way. This result concerns deterministic
mathematical operations. They may start out as partial functions: where
an answer exists it is unique, but we have to prove it exists.

## Why this works

For each byte `x`, start a fresh session with zero and feed `x`. Call the
resulting state `E(x)`. Feed a zero and read. The guarantee requires
the answer `x`. Different inputs `x` therefore lead to different states
`E(x)`. There are only 256 states. **We just visited all of them.**

Starting from `E(x)`, feeding any byte `b` and reading must give `x XOR b`.
In particular, `start(0)` must itself be some `E(j)`. So feeding `x` to
`start(0)` and reading gives `j XOR x`. That is precisely the readout of
`E(x)`. Taking `x = 0` shows that `j` is the extra answer `k` above.

We now know both how to read every state and how each feed changes
that reading:

    readout(E(x))       = k XOR x
    readout(feed(s, b)) = k XOR readout(s) XOR b

Two feeds of zero cancel the two copies of `k`. The triple `(a, 0, 0)`
therefore tells us `readout(start(a)) = a`. The two operations are
inverses. We have proved totality, learned the effect of every call
and derived the result for every length. No state encoding was given.

[OneAnswer.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean) proves this argument. Its theorem
`qualify` says that a single relation between storage and checksums
satisfies all three [session laws](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionMeaning.lean) if and only if
`k = 0`. When it exists, that relation has to be exactly
`readout(s) = x`. The theorem `allLengths` also covers nonzero `k`.
[Every possible value](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/AnswerLimits.lean) of `k` is consistent with the
triples alone.

## One spare state changes the answer

Allow **257** states. Pick any byte `f`. Use ordinary bytes for storage
with one exception: `start(f)` writes the extra state. A feed treats
that state as `f` and writes the ordinary checksum. A readout treats it
as `f XOR 1`.

Only the one-byte message `f` fails. All longer messages work, including
the extra observation. [AnswerLimits.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/AnswerLimits.lean) proves
this for every choice of `f` with total operations. No collection of
answers on messages of length two or more can rule out that error.

## An independent calculation

The [table program](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/one_observation.py) uses **bits** for inputs and
answers. It enumerates every deterministic table, allowing a missing
entry in every position. Each row counts tables, then those that pass
all eight triples, those that also return zero on the extra question,
and finally those that work at every length.

| Storage states | Tables | Triples | Also zero | Every length |
|---:|---:|---:|---:|---:|
| 2 | 6,561 | 4 | 2 | 2 |
| 3 | 1,769,472 | 792 | 396 | 360 |

All four successes at two states have total operations. At three
states, 24 total tables and 12 tables with missing entries give false
positives. Every one of those 36 fails on a one-bit message.

The program distinguishes a missing result from a wrong bit. It checks
both classifications for every table by propagating the required replies
through two transitions. It also explores all reachable pairs of state
and checksum. For each table that passes the triples, a separate search
for a shortest failing message confirms the result. With `n` states it
suffices to try lengths through `2n + 1`: a shorter prefix can replace
a longer one that reached the same pair.

The x86-64 and AArch64 runs gave identical results and 19 matching
axiom reports, using only standard axioms. The controls detected 22
isolated changes to the Lean arguments and 13 to the calculation.
To repeat from the repository root with the pinned Lean toolchain:

```sh
set -e
cd proof-core
mkdir -p .lake/build/lib/lean
for m in OneAnswer AnswerLimits; do
  lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" \
    "../paper/EXPERIMENTS/$m.lean"
done
python3 -B ../paper/EXPERIMENTS/one_observation.py
```

The remaining [registered question](prereg-one-observation.md) is how
Carol can derive the premise about all triples from the actual library
and evaluate the extra expression from its definitions. Deciding that a
collection works does not establish that Bob selected this collection
or that he may switch to another in the middle of a message.
