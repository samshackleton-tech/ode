# Two ways to store zero

Start a checksum with a zero byte. A library called Stamp returns the word
`0`. Feed it a second zero. Now it returns `256`. Both states read
as zero. A third state, `512`, reads as one. Feeding it zero changes
the reading to zero, which breaks the checksum law.

Can Bob use this library? **Yes.** The first two states can occur in
his program. The third cannot. The supplier used an ordinary object
proof to show that Bob stays below 512. Bob did not have to know how the
library stores a checksum or change his instructions.

## What Bob asked for

Bob proved his caller [before seeing either library](results-wide-receipt.md),
assuming contracts for the operations but no particular definitions.
It calls start once, feed twice and readout once. Carol chose a contract
that requires the application to return the XOR of three input bytes
as a full word. It allows 32 bytes of stack and no input-dependent
address trace.

Bob also wants a running checksum: after **any nonempty message**,
readout gives the XOR of all the bytes so far. A program that happens
to be right after two feeds need not be right after one.

The [order](prereg-wide-proof.md) allows 65,536 storage values. The
operations must meet their own contracts on that whole range. The
checksum law need only cover the states that can arise. Bob chooses
one complete library per session. The agreement does not grant a
right to exchange stored words between libraries.

Here is how the libraries compute their results. The letters
`x` and `b` stand for bytes, `s` for a stored word. The operators `%`, `/`
and `^` mean remainder, integer quotient and bitwise XOR.

    operation       Low                  Stamp
    start(x)        x                    x
    feed(s, b)      (s % 256) ^ b        ((s % 256) ^ b) + 256
    readout(s)      s % 256              (s % 256) ^ (s / 512)

[Low](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/low.ode) keeps a byte. [Stamp](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/stamp.ode) sets bit
eight on the first feed and keeps it set. Its readout ignores that bit
but folds in the bits above it.

## One interpretation, many maps

For every checksum `x`, Stamp reaches `x` on the message consisting of
`x` alone. It reaches `x + 256` on the message `0, x`. These two forms
suffice. Feed reads the low byte, updates it and returns the second
form. Readout gives the right byte in either case.

Could any other state also represent a checksum? Read it now. Then
consider feeding zero and reading again. The second answer must be
the same as the first, since XOR with zero changes nothing. But the
second answer is just the low byte. The first is that byte XOR the
quotient by 512. They agree **exactly below 512**.

The [Lean proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Stamp.lean) shows that the states required by the
past and those allowed by the future coincide. All 512 must have the
meanings just given. None of the other 65,024 can have one.

The supplier uses a mathematical map `P` in [four facts](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideOrder.lean).
Bob's caller never evaluates `P`. The first two facts concern start,
the last two feed. The definitions `initial`, `absorb` and `answer`
describe the three operations.

    A    answer(initial(x))          == x
    B    P(initial(x))               == initial(x)
    C    answer(absorb(P(s), b))     == answer(P(s)) ^ b
    D    P(absorb(P(s), b))          == absorb(P(s), b)

A and C give the readings. B and D make the map keep each state
that start or feed can return in a session. For Stamp a single-valued
map works if and only if it fixes every state below 512 and every
result of the map is below 512. Even a partial map works under those
conditions. A total one may send each of the other states to any
of the 512.

Keeping every state fails at 512. Reading and restarting fails at 256:
it takes that state to zero. For this trial the supplier writes `z % k`
for `P(z)`, with a positive divisor at most 65,536. **Only `k = 512`
works for Stamp.** Low uses 256.

The [general proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideFacts.lean) explains why a remainder does
not work for every library: it cannot omit a bad state below a needed
one. The mathematical characterization does not say that every map
can be written or proved with ordinary records.

## One digit changes the evidence

We first checked each application without these facts. On both
targets the reader said **shown** for the application and **no proof
found** for the running checksum. Adding the four facts with one common
divisor gave **shown** for both questions.

Here is B in Stamp's actual records. At entry, expand the definition of
`initial`. The argument is a byte, so its remainder by 512 is the
argument itself.

    check 0
    fact (bin == (bin % (call initial (name x)) (num 512)) (call initial (name x)))
    t open

We changed `512` to `511` here alone. Each assertion was still true.
Both ordinary verifiers still established the application. But the
[fixed test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideReceipt.lean) for the running agreement requires the
same divisor throughout. It gave **no proof found**. Restoring that
one byte restored **shown**. In Low, changing just the start divisor
from 256 to 257 had the same effect.

The distinction is between a missing proof of the prescribed form and
a wrong result. The separate proof about Stamp uses the three specific
definitions and the verified [machine calls](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawCalls.lean). We applied
it to the original file without the four facts, the file with them and
the one with the changed digit, on both targets. It gives exactly the
same running agreement in all six cases. The fixed test has no special
case for Stamp.

## What the proof costs

Each [producer](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/supply.py) had its own source, the order and the
tools, but no caller code or proof. We assembled only from objects,
using the two frozen callers. Each recipient got one object, an
architecture and Carol's contract ID. All evidence came from that
object's `.ode.proof` section. We required both ordinary verifiers
with the proof cache off. No library code ran.

Each row compares one application before and after adding the facts.
The instruction count and code size exclude alignment gaps. The last
two columns give byte counts, first for the proof section and then
for the whole object.

| Library | Target | Instructions | Code bytes | Proof section | Object |
|:--|:--|--:|--:|--:|--:|
| Low | x86-64 | 24 | 88 | 938 → 1,432 | 2,328 → 2,824 |
| Low | AArch64 | 22 | 88 | 938 → 1,432 | 2,328 → 2,824 |
| Stamp | x86-64 | 27 | 101 | 956 → 1,450 | 2,376 → 2,872 |
| Stamp | AArch64 | 25 | 100 | 956 → 1,450 | 2,376 → 2,872 |

The files grew by 496 bytes each: 441 to state the obligations and
where they hold, 53 to direct seven expansions and two for alignment.
Start contributed 180 bytes of evidence and feed 314. The records
alone grew from 185 to 679 bytes. Adding the facts changed no
instruction, relocation, contract or definition. The proof records
with the facts are identical across targets. Between Low and Stamp
they differ only in the six occurrences of the divisor.

## What the controls distinguish

On both Linux x86-64 and Apple silicon, the [trial](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/trial.py)
reproduced all four complete deliveries. On each host:

* Removing **one deduction** stopped both ordinary verifiers in all
  28 attempts. This does not prove that no shorter proof exists.
* Removing **one whole obligation** preserved the application result
  but gave **no proof found** for the running checksum. Moving a check
  to the return or beyond it also lost that result.
* Adding a different, true B **before** the requested B preserved
  **shown**. The reader looks for a common choice, not the first
  literal it sees.
* Tightening the declared result bound of start to 512 preserved the
  application verdict. It still stopped receipt: Bob had frozen a
  different declaration.

In 96 changes to the four deliveries, both ordinary verifiers stopped
52 cases. The signature or declaration comparison stopped eight more.
The running test gave **no proof found** in 32 and **shown** in four.
These were 92 distinct files: deleting either of two adjacent identical
lines gives the same file. We tested the different start divisors
separately. The wrong contract ID and the other target each stopped
receipt. The original files gave the original results.

Across 120 receipts per host, we compared the complete statement, raw
proof records and instruction table at each engine that ran. They
agreed byte for byte within each receipt. Fresh builds reproduced the
decision engines and all four deliveries. All ten new axiom reports for
Stamp used only standard axioms. All 23 isolated changes to the formal
arguments broke the intended proofs. The originals passed again.

Carol relies on the readers, tables, decoders and comparisons for the
correspondence between the object and the decoded jobs. The additional
question has a [soundness proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideSound.lean), not a second
implementation. These results concern the machine models, not hardware
or a general linker. We used explicit deductions throughout. The trial
required neither proof search at receipt nor a new verification rule.

## Reproduction

Start with the [wide caller objects](results-wide-receipt.md#reproduction)
in `wide-callers` and the two
[ordinary verifiers](results-answer-receipt.md#reproduction).
From the repository root, with `positive` a fresh directory name:

```sh
set -e
export ODE_PROOF_CACHE=0
(
  cd proof-core
  x=../paper/EXPERIMENTS
  lake -d "$x/wide" build
  for m in AnswerLimits CommonSteps SpareState LiveChoices Stamp; do
    lake -d "$x/wide" env lean -R "$x" \
      -o "$x/wide/.lake/build/lib/lean/$m.olean" "$x/$m.lean"
  done
)
python3 -IB paper/EXPERIMENTS/wide/trial.py wide-callers positive
```

The [recipient](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/accept.py) needs no supplier source, trial driver
or extra modules for Stamp. For example, to check one delivery:

```sh
set -e
export ODE_PROOF_CACHE=0
cid=ejzvjlh4x5fsyg63eghg42yezyy3brnxoun2nopcdvpt7uzqwroq
python3 -IB paper/EXPERIMENTS/wide/accept.py arm64 "$cid" positive/arm64/stamp.o
```
