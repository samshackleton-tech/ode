# What arithmetic can say about a library

Feeding a zero byte to a running XOR checksum should leave its reading
alone. Suppose a library breaks that rule at state 256. Bob's program
never gets there, but it does get to state 512. No proof that the
rule holds below a bound can cover 512 and skip 256.

Can one arithmetic expression in the proof pick out just the states
that can occur? **Yes, for any finite set of numbered states.**
The expression can even have no value at all on the other states. Bob
never evaluates it in his checksum program. Whether a supplier can
prove the required facts about the expression with ordinary deductions
is a separate question.

## How to leave a gap

First consider a table with just four positions. Keep 0 and 2.
Leave 1 and 3 blank.
Here is the arithmetic. The slash means integer division.

    I0(s) = (s + 4) / 4 − (s + 3) / 4
    I2(s) = (s + 2) / 4 − (s + 1) / 4
    T(s)  = I0(s) + 3 * I2(s) − 1

The two quotients in `I2` differ exactly at 2. There they give one
and zero. Elsewhere both are zero or both are one. The columns show
what happens before and after the final subtraction.

| Input | I0 | I2 | Sum | Result |
|--:|--:|--:|--:|:--|
| 0 | 1 | 0 | 1 | 0 |
| 1 | 0 | 0 | 0 | none |
| 2 | 0 | 1 | 3 | 2 |
| 3 | 0 | 0 | 0 | none |

Zero is a result. In Ode's [arithmetic](../../proof-core/Contract.lean),
zero minus one has no result. This distinction lets the proof describe
any partial table. For a table with `n` positions, give row `i` a one at
that position and a zero elsewhere by using the two offsets `n − i` and
`n − 1 − i` and dividing by `n`. The offsets are constants. Multiply by
the desired result plus one, or by zero for a blank. Add the products
and subtract one.

The [Lean proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateTerm.lean) gives an ordinary decoded expression.
For every input in range, its possible values are **exactly** the ones
in the table. No new definition or operator is needed.

## What the four facts buy

Bob chooses one complete library for a session. Start takes the first
byte. Feed adds a byte to the message. Readout must give the XOR of
all bytes so far. Each operation must return a result in range on
every legal input. The checksum law need only cover states that
can occur. Bob need not know how the words encode the checksums.

For these deterministic operations, [the result](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateFacts.lean)
goes both ways. The checksum is right for every nonempty message
**if and only if** some arithmetic expression makes the following
four assertions true.

Use `initial`, `absorb` and `answer` for the mathematical results of the
three operations. The supplier uses the [same four facts](prereg-state-expression.md)
as in the [bound experiment](results-wide-proof.md). Here `x` and `b`
are bytes, `s` is a stored word and `^` is XOR. Read `T(z)` as a copy
of the expression with `z` in place of every `s`. It is not a call.

    A    answer(initial(x))          == x
    B    T(initial(x))               == initial(x)
    C    answer(absorb(T(s), b))     == answer(T(s)) ^ b
    D    T(absorb(T(s), b))          == absorb(T(s), b)

An equality can hold because neither side has a value. Could that
excuse a missing answer? No. Start returns a word. A gives its reading
and B says that `T` fixes it: applying `T` gives back the same word.
Now take any such word `s`. The right side of C gives its reading
XOR the new byte `b`. Feed returns an actual successor. C gives the
successor's reading and D says `T` fixes it. The argument can continue
as long as the message does.

The forward proof makes **no assumption** about what `T` does on the
rest of its inputs. It need not even return a state in range there.
The agreement itself mentions no such expression.

Conversely, if every nonempty message gets the right answer, associate
each [reachable state](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LiveReach.lean) with the checksum of the message
that reaches it. The reading is unique. Feed updates it correctly and
stays within this set. Keep these states. On the others either return
the starting word for zero or leave a blank. Both tables give true
assertions.

Why do blanks work in D? If `T(s)` has no result, the call to `absorb`
has none. Could the outer `T` ignore this missing argument? A constant
could. But this particular expression already has no result at `s`.
If it gave a result with a missing argument, it would give the same
result with that argument supplied. The [substitution proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateTerm.lean)
covers even this case.

In fact **every** interpretation satisfying the [three operation laws](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean)
has both kinds of expression. The interpretation obtained by reading
the states the expression fixes is exactly the one we started with.
This is a statement about truth. It supplies neither a cheap way to
write the expression nor a proof search procedure.

## The cost of writing out a table

Count one node for a name, a literal or a binary operator. The full
construction keeps all rows, even those multiplied by zero. Each
quotient has five nodes. Each row needs two quotients, a subtraction,
a coefficient, a multiplication and an addition. With the starting
zero and final subtraction of one, that makes `14n + 3` nodes. At
65,536 states this is 917,507 nodes and 131,072 occurrences of `s`.
In D the outer copy would repeat the entire feed expression that many
times. This counts a written tree. It is not a memory measurement or
a lower bound. We did not build such a file.

## One occurrence is enough

After seeing that cost, we asked a further question. How often must
`s` occur in an expression that makes the four assertions true?
**Once is necessary and sufficient.** Two kinds of operation suffice
for any total map: add a constant and take a remainder by a positive
constant.

Here is the trick. Send the highest input `t` to any lower answer `r`
while leaving every smaller input alone. Write `b = t − r`. The
percent sign means remainder.

    (((x + b) % (t + b)) + r) % t

Only `t` wraps to zero at the first remainder. Adding `r` then gives
`r` there and `x + t` everywhere else. The last remainder gives `r` or
`x` as required. All operands on the right are literals in the proof.

To do this for a whole table, first put the inputs above the answers
by adding `n + 1`. Work from the highest input down. Each step leaves
alone both the remaining inputs and the answers already given. Here
is the four-position example again, before the final subtraction.
The columns follow the same four inputs through each step.

    input           0   1   2   3
    add 5           5   6   7   8
    send 8 to 0     5   6   7   0
    send 7 to 3     5   6   3   0
    send 6 to 0     5   0   3   0
    send 5 to 1     1   0   3   0

This [second construction](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateChain.lean) takes `4n + 1` operations,
with literals at most `4n`. For a partial map add the final subtraction.
For the running checksum a total map always suffices. In D the outer
expression now needs only one copy of the feed. The result grows
linearly in nodes, though it can still be large and deeply nested.

**Why at least once?** If the expression ignored its argument, it
could not fix two different words. Starting at zero and at one must
give different words because the immediate readings differ.

Both operations matter in this construction. A chain of additions
can never lower the number. A chain of remainders can never raise
it. To fix any word with either kind alone, each step has to leave
it where it is. Then every smaller word is fixed too. Neither chain
can keep a reachable word while skipping a broken one below it.

## Work in the verifier

The [symbolic evaluation proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateEval.lean) follows the Lean
verifier's actual arithmetic rules. Once it has a number for `s`, it
can evaluate any such chain **without consuming a deduction**. If
we put an expression in place of `s`, reading the chain as a number
leaves exactly the records left after reading that argument as a
number.

The verifier still has work to do. One remainder by two on a free
number can add two variables, one for the quotient and one for the
remainder. And getting a symbolic value is different from proving
an assertion about it. The result covers this evaluation step, not
proofs of A through D. It gives no resource bound for processing a
large written expression.

## What we can check in a delivery

The [test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateEntries.lean) takes candidate expressions only from C
at entry to feed. For each it checks that the only name allowed is `s`
and the other parts are natural number literals and binary `+ - * / %`.
It requires A and B at entry to start and D at entry to feed. Each
check must use the original arguments. One and the same expression
must occur in every indicated place. The test allows extra facts.

The [proof for the placed programs](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateReceipt.lean) starts from
a successful application audit and the checks of the [fixed reader](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/accept.py).
It extracts the proof of the three operations alone. Neither the
three-byte result nor any sample reply serves as a premise of the
running agreement. The agreement in turn supplies the premise of
[Bob's caller proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideProof.lean). The fixed reader still asks for
a common remainder. Any evidence it recognizes for the running
checksum also passes the expression test.

On the sixteen original objects for x86-64 and AArch64 **both tests
agreed**: four **shown**, twelve **no proof found**. Each library
listed in a row has two files, one per target. The last column concerns
only the running agreement. The ordinary application result was
**shown** in every case.

| Library | Evidence | Both tests |
|:--|:--|:--|
| Low and Stamp | No entry laws | no proof found |
| Low | One divisor, 256 | shown |
| Stamp | One divisor, 512 | shown |
| Low and Toggle | 257 at start, 256 at feed | no proof found |
| Stamp | 511 at start, 512 at feed | no proof found |
| Toggle | Range proofs only | no proof found |

Here **no proof found** means the requested facts are absent. We already
know [why Stamp works](results-two-bounds.md) even with two divisors.
The pair of zeros [proves that Toggle fails](results-toggle.md). The
expression test draws neither conclusion from the absence of evidence.

## Checks and limits

The [finite calculation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/state_term.py) used Ode's Python evaluator
on all 126,125 partial tables from one through six states, including
50,069 total ones. Every one of the 747,486 entries matched, including
107,877 without a result. A control counting the inputs mapped to zero
instead of those mapped to themselves preserved the counts. Each input
has one way to meet either condition. We therefore tested each map
applied twice as well. A map gives the same results on a second
application exactly when each of its results is a fixed point. The
change now broke the test.

The [chain calculation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/state_chain.py) checked the same entries first
as numbers from zero through `n` and then with zero denoting absence.
It also checked the one name, the operation count and the largest
literal. Both constructions gave the requested tables.

The [object comparison](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/expressions.py) first requires the exact
original files. For each of the four files that carried a common
expression we tried nine changes from the [earlier trial](results-wide-proof.md).
Removing each of A through D in turn, changing A, changing a binding
or moving D to or beyond the return lost the additional proof. Adding
another true B before the requested B preserved it. That makes 32
losses and four successes. The application still passed throughout.
Restoring the originals restored the results.

Each producer received the order, its own work and tools. Assembly
used only objects. Each recipient got one object, the architecture
and Carol's chosen contract ID. We required both ordinary verifiers
with the cache off and took evidence only from the same object's
`.ode.proof` section. The statement, proof records and instruction
table matched byte for byte at both ordinary engines, the fixed
reader and the additional argument. No library code ran.

On Linux x86-64 and Apple silicon we repeated both calculations and
the object comparison. A fresh build from 130 inputs on each host
reproduced the results without any theorem about a particular supplier's
formulas. All 31 axiom reports agreed and used only standard axioms.
On Linux we made 118 isolated changes to the formal arguments and 34
to the finite calculations. Each change broke the intended step.
Restoring the originals restored the results.

Carol relies on the readers, tables and decoders for the correspondence
between object bytes and the decoded jobs. The additional test has a
Lean proof, not a second implementation. These results concern the
machine models, not a general linker or a processor. The experiment
changes no verification rule, contract or installed procedure.

These files establish a baseline. The next test is a library with a
real gap. Can a supplier give a short expression and **ordinary
deductions** where every single remainder would fail?

## Reproduction

Use the [frozen wider callers](results-wide-receipt.md#reproduction)
in `wide-callers` and both
[ordinary verifiers](results-answer-receipt.md#reproduction).
From the repository root:

```sh
set -e
export ODE_PROOF_CACHE=0
python3 -IB paper/EXPERIMENTS/state_term.py
python3 -IB paper/EXPERIMENTS/state_chain.py
(
  cd proof-core
  x=../paper/EXPERIMENTS
  lake -d "$x/wide" build
  for m in StateTerm StateFacts StateChain StateEval StateEntries StateReceipt; do
    lake -d "$x/wide" env lean -R "$x" \
      -o "$x/wide/.lake/build/lib/lean/$m.olean" "$x/$m.lean"
  done
)
python3 -IB paper/EXPERIMENTS/wide/expressions.py wide-callers
```
