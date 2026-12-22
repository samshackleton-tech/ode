# Five deductions, no new instructions

A supplier can prove more about a library without changing a single
instruction. We added **216 bytes** to each of six complete objects.
The same bytes worked for three ways to store a running XOR, on x86-64
and AArch64. They tell Carol how to verify the agreement for every
nonempty message. They add nothing to the code or loaded data.

Bob had [proved his caller](results-session-caller.md) before any of
the suppliers wrote code. We [fixed the new question](prereg-entry-laws.md)
and published [Carol's reader and its proof](results-law-receipt.md)
before asking the suppliers for more evidence. Each got its own original
object files, the commission and tools. None got Bob's routine or its
proof. No compiler or prover was needed to add the evidence.

## What a supplier sends

Start takes the first byte. Feed takes the storage value and the next
byte. Readout returns the running checksum. These are the equations
Carol wants, using the supplier's mathematical definitions:

    at start(x):    answer(initial(x)) == x
    at feed(s, b):  answer(absorb(s, b)) == answer(s) ^ b

Here is the entire addition to start, in the existing proof notation:

    check 0
    fact (bin == (call answer (call initial (name x))) (name x))
    t open
    t open 1

The first two lines place the equation before instruction zero. The
last two are directions to the verifier. Expand the inner call to
`initial` to get a number. Now the calls on the list are `initial(x)`
and `answer` on that number. Expand the second call, index 1.

For feed, first expand `absorb(s, b)` and `answer(s)` where numbers are
needed. Then expand the remaining call to `answer`, at index 2. The
verifier uses the XOR identities it already knows. These are the
[actual records](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/entry/supply.py). No supplier choice appears in them.

Of the 216 bytes, 177 state the two obligations and their positions.
Only 39 give the five directions. Start gains 85 proof bytes, feed 131.
The separate start object gains three padding bytes and the feed object
loses three. In the complete library the padding does not change.
The only other changes are to the proof section's size and the file
offset of the section table.

## What Carol found

Direct stores the checksum itself. Flip stores its complement. Mask
and Drift both XOR with 90 on start and readout, but differ at feed.
The first verdict below is for the original application: XOR of three
bytes. The second is for the attempted addition. Sizes are whole files
in bytes, the same on both targets. The last row is a failed attempt,
not a delivery.

| Library | Original application | With the two obligations | Before | After |
|---|---|---|---:|---:|
| Direct | shown | shown | 2,304 | 2,520 |
| Flip | shown | shown | 2,320 | 2,536 |
| Mask | shown | shown | 2,320 | 2,536 |
| Drift | shown | no proof found at feed | 2,320 | 2,536 |

Every attempt has the **same 401 bytes of proof records**: the original
185 plus the two blocks. What they prove depends on the instructions
and the mathematical definitions in that object. The caller, jump,
relocations, definitions and contract all stayed as they were for
each library. Only the two proof blocks were added. The contract ID
still names the three-byte promise. Carol asks for the running law
separately.

For Direct, Flip and Mask, the [substitution theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawLibrary.lean)
now lets Bob choose any one library for a whole session. He need not
know the encoding. The proof supplies no right to switch libraries in
the middle or to copy raw storage between them.

## Why a longer proof cannot help Drift

[Drift](results-two-bits.md) introduces an extra XOR with one on every
feed. The application feeds twice. On two zero bytes there is only
one feed, so the answer is one rather than zero.

Both ordinary verifiers stopped at the new feed obligation. That
failure alone tells us nothing about whether another proof might work.
Instead we took the **original** object with its successful application
audit. The [earlier procedure](results-answer-receipt.md) gave
**refused with a proof** for the running agreement, with answer one.

Could a different mathematical description of the same machine programs
explain away the one? Could a different bound on storage help?

Keep the same programs, positions, calling convention and roles. Suppose
they meet both descriptions. Start with the smaller storage range.
Every call made there is still legal in the larger one. Use exactly the
same executions. The smaller range gives at least one reply to each
message. In the larger range that reply is unique. So the two accounts
must agree on every reply. The [proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/LawRange.lean) rules out even
the weaker agreement on reachable states for Drift at any such word
bound. It does not assume the failure of the new evidence.

## What keeps the question precise

The most revealing control put Drift's equation **past the return**, with
no deductions for that equation. The ordinary audit still established
the application: no execution reached that check. Carol's entry test
gave **no proof found**. The earlier mathematical question still gave
**refused with a proof**.
Looking only for a line with the right text would have been wrong.

We also gave the name `b` to the register holding `s`. The equation now
uses the same value for both arguments. Even where that statement was
true, it was not the statement Carol ordered. Conversely, adding a harmless
extra fact alongside the requested one preserved the positive decision.

The [trial](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/entry/trial.py) ran on Linux x86-64 and Apple silicon. In
102 controls per host, both ordinary verifiers stopped 50 cases. These
included all 30 attempts to omit one of the five new deductions. The
signature check stopped six more. In 40 cases the application passed
but a required fact was absent, misplaced or different. The six cases
with an extra fact gave **shown**. The 102 controls used 96 distinct
files: deleting either of two consecutive identical lines gives the
same bytes.

We checked every input and output byte. Each recipient process had one
object and only its receipt tools. Both ordinary verifiers had to agree
on the application, with caches off. Within each receipt we compared
the full statement, proof records and instruction table at every engine
that ran. They matched. We kept [both procedures](results-law-receipt.md)
fixed. They use only embedded evidence. Neither runs the library.
The proofs start at the decoded jobs, not the ELF bytes or the hardware.
The five new axiom reports for the storage comparison use only standard
axioms; sixteen isolated changes broke the intended proofs.

## Reproduction

Start with the pinned toolchain, the
[original caller objects](results-session-caller.md#reproduction) in
`callers` and the [earlier recipient](results-answer-receipt.md#reproduction).
From the repository root, build the entry reader, check its soundness
proof and check the comparison theorem:

```sh
(
  set -e
  cd proof-core
  x=../paper/EXPERIMENTS
  lake -d "$x/entry" build
  for m in ExtraAnswer AnswerLimits CommonSteps SpareState SpareWalk LawRange; do
    lake -d "$x/entry" env lean -R "$x" \
      -o "$x/entry/.lake/build/lib/lean/$m.olean" "$x/$m.lean"
  done
)
```

Use the original units for all four libraries in `offers`. If you need
to reproduce those inputs from source, build the ordinary `odeprove`
producer tool too. With a fresh directory name, use:

```sh
set -e
export ODE_PROOF_CACHE=0
(
  cd paper/EXPERIMENTS
  python3 -B - <<'PY'
from pathlib import Path
from session_supply import build
p = Path('../../offers')
p.mkdir()
build(p, ('direct', 'flip', 'mask', 'drift'))
PY
)
```

We used the original units in the trial. A separate build reproduced
all 32 byte for byte. The trial checks their digests before starting.
Use a fresh output directory for the six positive deliveries:

```sh
set -e
export ODE_PROOF_CACHE=0
python3 -IB paper/EXPERIMENTS/entry/trial.py callers offers positive
```
