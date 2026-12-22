# A correct checksum with a gap in its states

Bob feeds two zero bytes to a checksum library. The word he gets
back is **512**. A proof of the running checksum has to account for
that word. But consider **256**. Read the checksum at that word and
it gives one. Feed a zero and now it gives zero. In an XOR checksum,
zero should change nothing.

Bob never gets to 256. Why worry about it? A proof that covers all
words below some bound has to include 256 to cover 512. **The library
works. That form of proof cannot.**

We [asked](prereg-state-expression.md) whether a supplier could
prove the checksum by choosing which words to keep, with the ordinary
deductions and without changing an instruction. The supplier gave two
proofs. One covers the fewest possible states, the other the most.
The one covering more states took **112 fewer bytes** to write.

## What the library does

After each byte, Bob wants to read the XOR of all the bytes so far.
He chooses one library for the session. He keeps a word between
calls. Its possible values are 0 through 65,535. Feed and readout
must work as specified on every such word, even one Bob never sees.

Here is the [program](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/gap.ode) in equations. Start takes the
first byte `x`. Feed takes a stored word `s` and the next byte `b`.
Readout gives a byte. The operators `/`, `%` and `^` mean integer
quotient, remainder and XOR.

    start(x)    = x
    feed(s, b)  = (s % 256 ^ b) + 512
    readout(s)  = s % 256 ^ ((s / 256) % 2)

Start returns a word in **0 through 255**. Feed returns a word in
**512 through 767**. Both ranges have bit 8 clear, counting from bit
zero. Readout therefore returns the low byte in either range. Start
puts the first byte there and each feed combines it with the next
byte by XOR. That proves the running checksum.

Every word in those two ranges occurs. Start at any byte to get that
byte. Start at zero and feed any byte to get that byte plus 512.
These **512 words** are the smallest possible set for a proof to keep.

## How much more could a proof keep?

Take any word at all. Feeding zero puts its low byte plus 512 in the
next word. The reading then gives the original low byte. If bit 8 of
the original word was set, the immediate reading differs. No meaning
for that word can make both answers right.

If bit 8 was clear, the reading is already the low byte. Whatever byte
comes next, feed gives the right update and puts the result in the
second required range. So **every word with bit 8 clear** can stay.
These are 32,768 words. The word 1,024, for instance, can stay even
though no message reaches it.

The [Lean proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateGap.lean) characterizes **all** the choices. Keep
the two required ranges. Of the remaining 32,256 words with bit 8 clear,
keep any subset. A feed always returns to the required set, so the
choices are independent. That makes `2^32256` possible sets.
The [arithmetic construction](results-state-expression.md) can
describe each one. This says nothing about how many admit short proofs.

## Two expressions, seven directions

An expression `T` keeps a word `s` when `T(s) == s`. For positive `k`,
`s % k` keeps exactly the words below `k`. It cannot keep 512 and
skip 256. The [supplier](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/gap.py) used these expressions instead:

    P(s) = s % 256 + 512 * (s / 512)
    Q(s) = s % 256 + 512 * ((s / 512) % 2)

`P` clears bit 8. `Q` keeps only the low byte and bit 9. Both keep
512, both send 256 to zero, but `P` keeps 1,024 and `Q` sends it to
zero. The files call the larger set **future** (`P`) and the smaller
one **reached** (`Q`).

The supplier writes four facts in the proof. Here `initial`, `absorb`
and `answer` are the mathematical definitions of start, feed and
readout in the delivery. Replace `T(z)` by a copy of one expression
with `z` substituted for **every** `s`. The supplier gives A and B at
entry to start and C and D at entry to feed. There is no call to `T`.

    A    answer(initial(x))          == x
    B    T(initial(x))               == initial(x)
    C    answer(absorb(T(s), b))     == answer(T(s)) ^ b
    D    T(absorb(T(s), b))          == absorb(T(s), b)

A and B say start gives the right reading and a word the expression
keeps. On any word it keeps, C and D say feed gives the right next
reading and another such word. Beyond these four facts, the
[general proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateFacts.lean) needs no assumption about what the
expression does on the other words.

Here are all the extra directions to the verifier. Each `t open` asks
it to expand one use of a definition. For instance, in A, expand
`initial(x)` to get a number, then `answer` on that number, now at
index 1. The byte columns include the positions, facts and directions.

| Fact | Directions in order | Bytes for P | Bytes for Q |
|:--|:--|--:|--:|
| A | `t open`, `t open 1` | 85 | 85 |
| B | `t open` | 163 | 179 |
| C | `t open`, `t open`, `t open 2` | 273 | 305 |
| D | `t open` | 400 | 464 |

Only 53 bytes give directions. The rest of the 921 or 1,033 extra
bytes state the obligations and where to check them. The extra `% 2`
in `Q` takes 16 bytes in the records. It occurs once in B, twice in C
and four times in D. The difference is seven copies, not seven more
deductions. These are measured sizes, not lower bounds.

## What Carol can conclude

Bob's [earlier caller](results-wide-receipt.md) feeds twice. Carol's
contract asks for the XOR of three bytes. The two ordinary verifiers
established that contract for all six deliveries below. The
[fixed reader](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/accept.py) also asks about the running checksum
using a common remainder. It gave **no proof found** in all six.

The separate [expression test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateReceipt.lean) gave **shown** for
both complete proofs on both targets. It gave **no proof found** for
the two files without the four facts. It starts with the proofs of
the three operations, not the three-byte result. The agreement it
recovers supplies the premise of [Bob's caller proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideProof.lean).

That test looks only for supplied facts. How can we say a remainder
proof is **impossible**? The [argument about the deliveries](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/GapReceipt.lean)
recovers the results of the [actual calls](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawCalls.lean) at their
places in the decoded application. The instructions and placements
match across all three versions for each target. The operations give
exactly the results in the equations above, including at word 256.
So we know the running checksum is right even in the versions without
the four facts. That conclusion uses the particular program.
Any positive remainder decision for those programs would give a
[law on an initial segment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/WideFacts.lean) for those same calls.
The gap rules it out, even with different proof records or definitions.

We tried changing the definition of the start result from `x` to
`x + 0`. The definitions in the decoded jobs really differed. The
programs still matched. The four facts still established the agreement,
and the impossibility argument still applied.

Each row counts the complete application, including the caller and
exported jump. Code bytes exclude alignment gaps. Records are the
proof steps and assertions with their function headers. The section
also includes declarations and the order of verification. All sizes
are in bytes.

| Target | Extra facts | Instructions | Code | Records | `.ode.proof` | File |
|:--|:--|--:|--:|--:|--:|--:|
| x86-64 | none | 26 | 95 | 185 | 960 | 2,352 |
| x86-64 | P | 26 | 95 | 1,106 | 1,881 | 3,272 |
| x86-64 | Q | 26 | 95 | 1,218 | 1,993 | 3,384 |
| AArch64 | none | 27 | 108 | 185 | 960 | 2,384 |
| AArch64 | P | 27 | 108 | 1,106 | 1,881 | 3,304 |
| AArch64 | Q | 27 | 108 | 1,218 | 1,993 | 3,416 |

One byte of padding disappeared in each larger file. Adding the facts
to the original, or removing them from the larger file, reproduced the
other object byte for byte. The instructions never changed.

## What if the supplier mixes the expressions?

This was a further question. At each of the seven places choose `P`
or `Q` independently. Why four choices in D? The outer expression
uses its argument twice, so it contains two copies of the inner
expression. The right side has a third. For example, keep `P` on the
outside but use `Q` in just the second copy:

    u = absorb(P(s), b)
    v = absorb(Q(s), b)
    u % 256 + 512 * (v / 512) == u

The equation is true. `P(s)` and `Q(s)` have the same low byte,
so `u` and `v` are equal. But the proof now has two different
uses of `absorb` to expand. A second `t open` sufficed here.

There are 128 choices per target. In 32 the three inner uses of `T`
in D agree. The seven directions sufficed. In the other 96 both
ordinary verifiers stopped at feed. Keeping the claims, we added
one direction to D: `t open` in the 64 cases where the first two
inner uses differ, `t open 1` in the 32 where only the last differs.
Both verifiers then established the application in all 128 cases.

Only **two** choices passed the [expression test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/StateEntries.lean):
all `P` and all `Q`. The other 126 supplied true facts, but not the
four facts for **one expression**. A missing deduction and a missing
common expression are different problems.

What if the file contains both complete explanations? We put in A
once and both versions of B, C and D. The test found a common
expression and the separate identification step found both. Removing
just A lost both. Reordering the four facts for `Q` within their two
entries preserved the proof.

## Checks and limits

The [experiment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/bridge.py) used only the order, tools and the
supplier's own work in the author directory. Assembly took five objects,
including the frozen caller. Each recipient got one object, the target
and Carol's chosen contract ID. Evidence came only from that object's
`.ode.proof` section. Both ordinary verifiers were required, with the
cache off. We compared the statement, records and instruction table
byte for byte at the engines, the fixed reader and the additional
argument. No library instructions ran.

For each of the four files carrying one explanation we tried 38
changes, one at a time. Both ordinary engines stopped 92 of the 152
trials, including all 28 omissions of individual extra directions.
Another 16 stopped on the contract ID, target, signature or result
range. In 32 the application still passed but the expression test lost
its proof. Adding another true fact in each of the remaining 12
preserved both results. Restoring the originals restored the answers.

On Linux x86-64 and Apple silicon we substituted a different complete
object at one place in each of 20 comparisons. Each comparison caught
the substitution. The results followed the contents, not the file names.

We rebuilt the experiment on each host from 124 inputs, including the
two installed verifier executables, then supplied the frozen callers.
Both builds reproduced the same 600 distinct objects, including the
six originals and the controls. Both gave the same answers on both
targets. The 19 axiom reports for the two new Lean files matched and
used only standard axioms. On Linux each of 55 isolated changes to the
formal arguments broke a proof step. Restoring the original arguments
reproduced the reports.

Carol relies on the readers, decoders and tables for the correspondence
between object bytes and decoded jobs. The additional arguments have
Lean proofs, not independent second implementations. The results concern
the machine models, not a general linker or a physical processor. The
experiment kept Carol's contract ID, both ordinary verifiers and the
installed reader fixed.

## Reproduction

Use the [frozen wider callers](results-wide-receipt.md#reproduction)
in `wide-callers` and the
[ordinary verifiers](results-answer-receipt.md#reproduction).
From the repository root:

```sh
set -e
export ODE_PROOF_CACHE=0
(
  cd proof-core
  x=../paper/EXPERIMENTS
  lake -d "$x/wide" build
  for m in StateTerm StateFacts StateEntries StateReceipt StateGap GapReceipt; do
    lake -d "$x/wide" env lean -R "$x" \
      -o "$x/wide/.lake/build/lib/lean/$m.olean" "$x/$m.lean"
  done
)
python3 -IB paper/EXPERIMENTS/wide/bridge.py wide-callers
```
