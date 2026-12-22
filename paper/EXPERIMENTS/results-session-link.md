# One caller, two libraries, one contract

Can Bob finish a machine-code caller before a supplier chooses how to
store a value? Can Carol later check the whole composition with just
one library and the contract she chose?

**Yes for this session.** Bob finished the caller on x86-64 and AArch64
before either implementation existed. Both implementations work on
both machines. All four deliveries pass both ordinary verifiers. A
separate proof checks a promise about **which operations Bob uses**
that checking the numerical contract alone cannot establish.

## The experiment

Carol asks for the XOR of three bytes. Bob promises to choose one
library for this computation:

    x = start(a)
    y = feed(x, b)
    z = feed(y, c)
    return readout(z)

All the calls happen on Bob's machine. The suppliers provide code. They
need not see any inputs or running state. The contract is the unit of
substitution. The library is what gets substituted.

The [registration](prereg-session-caller.md) fixed the external contract,
calling convention, stack and trace requirements, and the session laws.
The [caller freeze](results-session-caller.md) published the instructions,
proof and digests before work on the suppliers. The local contract
of Bob's routine asks for exactly

    answer(absorb(absorb(initial(a), b), c))

Bob's proof works for arbitrary expression bodies in those three
positions. To derive Carol's result he requires one relation that
explains the storage byte throughout the session.

[Direct](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_direct.ode) stores the running checksum. [Flip](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_flip.ode)
stores its bitwise complement. Both can feed the next byte by XOR:

    (x XOR 255) XOR b = (x XOR b) XOR 255

The two feeds use different instructions. They take the operands in
opposite order. Both preserve either interpretation. That fact does
not make them the same selection.

## What crossed each boundary

Each [supplier build](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_supply.py) had the [order and interfaces](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_order.py),
the tools and its own source. Neither build directory held Bob's code
or proof, or the other implementation. This was file and process
separation in one experiment, not a claim about separate authors.

Each supplier made three operations and a fourth routine, the exported
entry. That routine is **one direct jump to Bob's code**, five bytes on
x86-64 and four on AArch64. Its proof establishes that Bob's local
expression gives Carol's answer. It needs only the declaration of his
routine. It makes no new stack frame.

The [assembler](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/compose_session.py) received five objects, the target
and the contract ID. It placed the jump first in memory. Verification
puts it last: first the three operations, then Bob's routine, then the
jump. There is no circular assumption.

The [experiment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_link.py) compares all the instruction bytes,
symbols, relocations, padding, declarations and proof records. The
assembler builds one new envelope with the verification order. Within
it, the two blocks of definitions and contracts and all five sections
of proof records are copied byte for byte. The final object contains
both `.ode.ocl` and `.ode.proof`.

Carol's ordinary audit receives one object. The installation contains
[15 Python files, two tables and two verifiers](../make_facts.py). It
has no producing compiler, prover, assembler script or evidence cache.
For example, from an installation with the normal `ode` command:

```sh
ode audit choices/arm64/direct.o --verifier both \
  --expect-contract ejzvjlh4x5fsyg63eghg42yezyy3brnxoun2nopcdvpt7uzqwroq
```

## What the extra proof buys

Suppose Bob selected Direct. Substitute Flip's feed, but keep Direct's
start, readout and entry. The ordinary audit still says `shown`. That
is correct. This combination computes XOR. It can be justified as a new
whole library. It is not the particular one Bob selected.

We tried all choices of the three operations and the object carrying
the entry and mathematical definitions, on both targets. For this
table the selected code is the full offer corresponding to that last
choice. The four rows partition the 32 assemblies.

| Meets Carol's contract | Both verifiers accept the evidence | Matches selected code | Count |
|---|---|---|---:|
| Yes | Yes | Yes | 4 |
| Yes | Yes | No | 4 |
| Yes | No | No | 8 |
| No | No | No | 16 |

The [proof of the offers](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionOffer.lean), [composition theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionLink.lean)
and [replay of every assembly](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionImage.lean) give three exact tests:

1. **Behavior.** The start and readout must agree on the encoding. If
   they differ, we derive a complete model execution returning 255 on
   three zero inputs. This conclusion does not come from rejection of
   a certificate.
2. **Evidence.** Both endpoints must also match the definitions supplied
   with the entry. Otherwise the evidence can fail even when the
   instructions are correct.
3. **Selection.** All three operations must have the chosen instructions.
   We check their actual bindings in one program world. This says nothing
   about authorship. It does not grant a right to switch libraries in
   mid-session.

Two applications of [cut](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Substitution.lean) give the combined verdict
from the component proofs. [Equality at the one name the jump uses](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FuturePieces.lean)
lets us keep its proof when the other three names are also present. We
check the verdict directly with both ordinary verifiers too. The Lean
argument checks the interpretation, choice and actual call sequence,
including which reply feeds the next call. It is specific to this study,
not an extra rule in `ode audit`. The one-object replay also distinguishes
the chosen library from both the other complete one and a hybrid that
passes the ordinary audit.

## What was delivered

Each row describes one complete library. The last four columns count
bytes. Code counts only instructions. Text also includes alignment
padding. The proof section includes the mathematical definitions and
local contracts.

| Target | Choice | Instructions | Code | Text | Proof section | Object |
|---|---|---:|---:|---:|---:|---:|
| x86-64 | Direct | 22 | 76 | 120 | 918 | 2,304 |
| x86-64 | Flip | 24 | 88 | 120 | 930 | 2,320 |
| AArch64 | Direct | 18 | 72 | 116 | 918 | 2,304 |
| AArch64 | Flip | 22 | 88 | 116 | 930 | 2,320 |

All four have **identical proof records**: 185 bytes, five headers and
nine deductions. Each operation opens its definition. The jump opens
three inner calls, then the readout and Carol's formula, then uses the
resulting equality. This works because the verifier already knows how
to cancel and rearrange XOR terms. A digest of just those records would
identify neither the program nor the interpretation.

The [native test](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_run.py) pins the whole objects. Here are their
BLAKE3 digests in the same order as the table:

```text
4uuysno5c2ktiukcive74whrvg7llspoz35egm263kpalxnkyfaa
hbhdcn75cvpp4z2nljctikpm5tynp6ojwifvl54ifdhxluzptufq
lykvzjyncgeyh4r2pyl52y6yeteg4gzn5zdszmatov2kxvlu5soa
wm44sg3lwbukp6bpb5e3jd54hdmuhojiby54c4g7g2fbwbkxpzeq
```

## Checks and limits

Both hosts reproduced all 32 assemblies and the same decisions. Each
also tried a different contract ID, a damaged deduction and a redirected
call on every complete choice. All stopped at the expected stage. The
caller and supplier studies together checked 125 isolated changes to
the Lean arguments. The 51 axiom reports on the new theorems use only
standard axioms.

We sent the two AArch64 objects from the x86-64 host and the two x86-64
objects in the opposite direction. Each recipient repeated the ordinary
audit with both verifiers and checked its particular selection. The
native test compared the loaded instruction bytes and padding and read
back the four call destinations and the jump. The comparison detected all
3,776 single-bit changes to data copies. Only the four matching choices
ran on processors. Each returned the right answer for all 16,777,216
triples: **67,108,864 successful calls** in total.

These are tests of the loaded code, not proofs about a linker, loader or
processor. The Lean theorems start from decoded jobs. To apply them to
the bytes Carol also relies on the readers, instruction tables, decoders
and comparisons. The trace result covers instruction and memory
addresses in the model, not timing. The same implementation has one
trace for the whole family of test entries. Two implementations need
not have identical traces.

The abstract agreement does not require Bob to know the representation
when he proves the caller. It does **not** conceal the representation in
the finished library. The verifier reads the actual equations there.
The experiment neither defines general Accord syntax nor provides a
production mechanism for enforcing a session policy.

## Reproduction

Run the [caller instructions](results-session-caller.md#reproduction)
first, leaving `callers` in place. Then from the repository root, with
fresh output directories:

```sh
set -e
export ODE_PROOF_CACHE=0
(
  cd proof-core
  for m in FuturePieces SessionOffer SessionLink
  do
    lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/$m.olean \
      ../paper/EXPERIMENTS/$m.lean
  done
)
x=paper/EXPERIMENTS
python3 "$x/session_supply.py" offers
python3 "$x/session_link.py" callers offers choices
```

To test the two complete choices on Linux x86-64, use the following.
For Apple silicon use `arch=arm64`. The test needs the installed
experiment modules and test driver. The ordinary audit does not.

```sh
arch=x86_64
for variant in direct flip
do
  python3 paper/EXPERIMENTS/session_run.py \
    "choices/$arch/$variant.o" "$arch" "$variant"
done
```
