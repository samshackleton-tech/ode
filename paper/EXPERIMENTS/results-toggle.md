# Four true facts and a wrong answer

Ask two libraries for the checksum of two zero bytes. Low gives zero.
Toggle gives one. Both libraries prove the
[same four promises](results-two-bounds.md) with the same bounds,
and both answer **every three-byte message** correctly. Bob's caller
feeds twice. What if he wants to ask after just one feed?

Here is the difference. For the running checksum, start promises a
state below 257. Feed promises the right update and another state below
256 **if it starts below 256**. The two promises leave out just one
possible starting value, 256. Toggle uses it.

## The computation

[Low](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/low.ode) starts by returning its argument. It keeps the
checksum in the low byte of the word passed between calls. Here is
[Toggle](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/toggle.ode), using integer quotient `/`, remainder `%`,
bitwise AND `&` and XOR `^`:

    start(x)    = x + ((256 - x) & 256)
    feed(s, b)  = ((s % 256) ^ b ^ (s / 256)) + 256 * (s / 256)
    read(s)     = s % 256

Start sets bit eight exactly when the first byte is zero. Feed keeps
the high byte and combines it with the running checksum and the new
byte. Here are all the stored words and readings as we extend a
message of zeros.

| Message | Low stores | Low reads | Toggle stores | Toggle reads |
|:--|--:|--:|--:|--:|
| `0` | 0 | 0 | 256 | 0 |
| `0, 0` | 0 | 0 | 257 | 1 |
| `0, 0, 0` | 0 | 0 | 256 | 0 |

Every feed after a leading zero flips the low bit in addition to
updating the checksum. Two feeds cancel those flips. The
[Lean proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Toggle.lean) gives the exact answer for **every nonempty
message**. It is the XOR of the bytes except when the first byte is
zero and the length is even. Then it is that XOR with bit zero flipped.

## What was shown

The [order](prereg-wide-proof.md) uses byte inputs and readings, and
65,536 possible stored words. The operations owe their declared
services on that whole domain. Write `P(s) = s % 257` and `Q(s) = s % 256`.
Both libraries proved these assertions at the original entries:

    A    read(start(x))         = x
    B    P(start(x))            = start(x)
    C    read(feed(Q(s), b))    = read(Q(s)) XOR b
    D    Q(feed(Q(s), b))       = feed(Q(s), b)

The expressions in the assertions are identical. The local definitions
of the operations differ. For any `s`, the high byte of `Q(s)` is zero.
So C and D really do hold for Toggle. They say nothing about feeding
state 256.

The [fixed reader](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/accept.py) gave **shown** for the commissioned
application and **no proof found** for the running checksum for both
libraries on each target. The application returns the right full word
on all 16,777,216 triples. The additional test calls for a common
divisor. The [inclusion argument](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BoundReceipt.lean) also stops: 257
exceeds 256. Neither stop proves a wrong answer.

We then asked a different question about the actual verified calls.
For Low we had a second file with a common divisor of 256. The proof
compared all the placed programs and transferred the running agreement
to the very same code with the two different bounds. For Toggle we
checked the exact three definitions against the decoded job and used
the verified services to establish the reply formula. The placed
programs are also identical before and after adding the four facts.

The result for Toggle's running checksum is **refused with a proof**.
The pair of zeros gives one and cannot give zero. No choice of
interpretation can make this a running XOR.
No different proof or definitions can give the fixed reader a positive
result for those same programs in the same positions, with the same
roles, target and storage range.

Bob may rely on either complete application for the three-byte result.
That contract does not give him the running checksum after the first
feed. To rely on that stronger agreement he needs evidence for it.

## What the supplier had to add

We [asked](prereg-two-bounds.md) whether Low's very same proof records
would work. **They did not.** We tried its 679 bytes of records for
257 and 256, including all four claims. Both ordinary verifiers stopped
at start. We kept the claims and supplied the missing deductions.

Our first calculation of the starting state was `((x + 255) % 256) + 1`.
It gives exactly the required word, but reading the byte back involves
another remainder. Proving the operation alone did not settle the
arithmetic in the export. We instead wrote the high bit explicitly,
as in the formula above, and joined disjoint fields with OR. The two
feeds can then cancel the same high byte in the proof of the export.
Its original deductions work. This is a choice made by the author,
not a transformation by the compiler.

The [supplier](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/toggle.py) gives four arithmetic proofs. Two bound
the result words of start and feed. The other two establish equality
in B, one inequality in each direction. For example, the verifier has
the following two divisions, with nonnegative remainders `r` and `z`:

    256 - x   = 256*q + r
    x + 256*q = 257*p + z

The first gives `x + 256*q ≤ 256`. The starting word is also at least
zero, so `p = 0` and `z` equals the starting word. The proof includes
one extra `t carry 0` to use the value of the expanded definition.

Each row gives the counts for the complete Toggle application. The two
extra columns give the bytes added to the original 679 for the range
proofs and for B respectively. File size includes the rest of the
evidence and the ELF structure.

| Target | Instructions | Code bytes | Extra for ranges | Extra for B | All records | File bytes |
|:--|--:|--:|--:|--:|--:|--:|
| x86-64 | 31 | 118 | 312 | 699 | 1,690 | 3,912 |
| AArch64 | 30 | 120 | 458 | 1,037 | 2,174 | 4,400 |

The arithmetic groups include the same number of premises and steps
on the two targets: 18 rows and 14 steps. The rows name variables by
position. The first division variable is at index 17 on x86-64 and 33
on AArch64. More leading zeros make the same argument longer to write.
These are measured costs, not lower bounds.

## Checks and limits

The [comparison](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/wide/contrast.py) used the frozen callers. Each
producer received just its own source, tools and order. The assembler
used objects only. Each recipient got one object, an architecture and
Carol's contract ID. We required both installed verifiers on the
application with caches off. All proof records came from the same
object's `.ode.proof` section. No library instructions ran.

On both hosts we compared the statement, proof records and instruction
table byte for byte at the two ordinary engines, the fixed reader and
the separate experiment on the eight accepted files. The eight new
axiom reports used only standard axioms. All 21 isolated changes to the
formal arguments broke their proofs. Twelve exchanges of files and ten
changes of obligation or formula stopped the comparison. Restoring the
originals restored the results.

We changed each arithmetic premise and each combining step in turn,
and removed each group in turn. Both ordinary verifiers stopped all 72
changes. A separate control omitted each of two equality transfers on
each target. This reproduced the
[earlier difference](results-two-bits.md#evidence-and-limits): Rust
inferred a transfer where Lean required the explicit step. The
combined audit stopped all four omissions. Both accepted the complete
Toggle evidence. We did not change either verifier.

Carol relies on the readers, decoders, tables and comparisons to
connect the object bytes with the decoded jobs. The additional answer
has a Lean proof, not a second implementation. These results concern
the machine models, not a physical linker or processor. Neither ordinary
verifier is asked to infer a running law from the application.

## Reproduction

Use the [wider callers](results-wide-receipt.md#reproduction) in
`wide-callers` and the
[ordinary verifiers](results-answer-receipt.md#reproduction).
These commands rebuild the examples, repeat the comparison and the
arithmetic controls, and apply the proof. Start at the repository root.

```sh
set -e
export ODE_PROOF_CACHE=0
(
  cd proof-core
  x=../paper/EXPERIMENTS
  lake -d "$x/wide" build
  for m in TwoMaps TwoBounds BoundEntries BoundReceipt Toggle; do
    lake -d "$x/wide" env lean -R "$x" \
      -o "$x/wide/.lake/build/lib/lean/$m.olean" "$x/$m.lean"
  done
)
python3 -IB paper/EXPERIMENTS/wide/contrast.py wide-callers
```
