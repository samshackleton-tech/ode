# Can Carol verify a library she has never seen?

Bob has [proved his caller](results-session-caller.md) without knowing
how its three operations store a running checksum. Carol orders the XOR
of three bytes. She wants to know two things about one delivered object:

1. Does this application meet her contract?
2. Could Bob also use the three operations to compute a running XOR for
   messages of **any positive length**?

The first question has an ordinary Ode audit. For the second, Carol can
now use that audit and **one evaluation** of an expression from the
library's mathematics. She need not recognize the supplier's code, name
its encoding or find a proof.

    answer(absorb(initial(0), 0))

These are specification calls, not calls to machine code. Start consumes
the first byte. A feed consumes the next. Readout returns the checksum.
The only state passed on is one byte, held as a full word.

## How the machine proof supplies the premise

The [one-answer theorem](results-one-observation.md) starts from a
strong assumption. For *every* triple of bytes the following steps must
exist and end with the specified result:

    x = initial(a)
    y = absorb(x, b)
    z = absorb(y, c)
    answer(z) = a XOR b XOR c

A correct return value by itself would not establish that these steps
took place. Code could compute the XOR without making any calls.
Here is how Carol gets the stronger fact.

* The [ordinary verdict and placement](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/AnswerImage.lean) supply the
  services of the three operations and the exported routine in **one**
  world of programs. For the export we can erase the inner definitions:
  Carol gets her own contract, including the trace guarantee.
* Every triple has a legal entry and a complete execution in the model.
  Follow the export's direct jump to the exact caller. Its
  [argument record](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionProtocol.lean) gives the two calls of feed
  in order, between start and readout. Both go to the same program.
* At each visit [use the callee's postcondition](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/AnswerVisits.lean).
  The returned word is below 256 and equals the value of the specified
  expression. We use exactly those words for `x`, `y` and `z` above.
  This argument does not assume the existence of a common interpretation.

The proof fixes the [interfaces, caller, jump and question](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionFrame.lean).
It quantifies over all three mathematical bodies, operation instructions
and supplier evidence meeting the premises. The previous
[comparison of two offers](results-session-link.md) could answer the
second question only for a specified family.

## What the extra answer proves

In Lean the [decision procedure](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/AnswerReceipt.lean) pairs its report
with a proof of which checks were satisfied. Compilation erases that
proof. The [soundness theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/AnswerSound.lean) shows what each
report means for the decoded job:

* **`shown`**: the value is zero. There is exactly one interpretation of
  the storage that satisfies all three laws. It relates a state to the
  checksum returned by reading that state.
* **`refused with a proof`**: the value is a nonzero byte `k`. Every pair
  of inputs gives the wrong mathematical answer. More generally, every
  even length differs by XOR with `k`. This does **not** contradict the
  application verdict: feeding twice cancels `k`.
* **`no proof found`**: no value at this depth. [A value exists](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ExtraAnswer.lean)
  at some greater depth. There is no inference here that the value is
  nonzero. The experiment uses depth 64 for the single evaluation; the
  proof does not assume that 64 always suffices.

The three operations are internal. A different caller still needs a
proof about its own calls. A different library can also satisfy the laws.
That does not make it the library Bob chose or give Bob permission to
switch libraries during a session.

## Which bytes are checked?

The [recipient](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/receipt/receive.py) takes a target, the ID Carol chose
and **one object**. It requires both ordinary verifiers and uses the
proof in that object's `.ode.proof` section. It supplies the additional
engine with a private reader job from the same snapshot. In each of the
four trials we compared the statement, raw proof records and instruction
table at the inputs of all three engines. They agreed byte for byte.

This experiment keeps the layout of the first delivery: five routines,
no data, an entry at offset 0, three slots of 16 bytes each and the
caller at offset 64. The recipient checks the exact caller bytes, its
proof record, all symbols, the padding, the jump and all five relocations.
It checks the local contracts and the types and order of the mathematical
parameters. For example, a change from `nat` to `u64` there can pass
the ordinary audit because the decoded statement omits those types. The
recipient stops that change. The engine checks the decoded contracts,
the verification order, the full verdict and the placement of every
instruction.
A mismatch with this setup stops the experiment; it does not prove an
incorrect algorithm.

The theorem begins at the decoded job. Carol still relies on the readers,
tables, decoders and comparisons for its correspondence to the bytes,
and on her own installed tools to carry out the checks and report them.
The two ordinary verifiers check the application independently. The
additional question has a Lean proof, not a second implementation.
This is not a general linker, a hardware proof or a change to Ode's rules.

## What ran

On both hosts, the two original choices on both targets gave zero.
Each process had one object and 22 local files, including its verifier
executables. It had neither producing toolchain. No library instructions
ran in this study.

For each object we also selected the other offer's feed. All four of
those combinations qualified. None matched the original selection. We
checked the identities of these combinations against the earlier study.
The recipient itself has **no list of qualifying suppliers**.

The controls stopped 76 changes per host, including changes to
assumptions, definitions, records, targets and bindings. A correct
separate proof beside an object lacking its section did not help.
Giving the engine depth three instead of 64 postponed all four decisions.
Restoring the original gave the original reports. The new proof steps
from argument records through receipt have 18 axiom reports, all using
only standard axioms. Seventy isolated changes broke their intended proofs.

One import matters. Carol can build and check the soundness proof
separately, without linking the proof-writing machinery into the program
that reads an object. The table gives executable sizes in bytes. The
control adds a single import of the proof module `ExtraAnswer` to the
same engine. All four reports stay the same.

| Host | With that import | Separate proof |
|---|---:|---:|
| Linux x86-64 | 125,499,064 | 8,791,448 |
| Apple silicon | 107,029,008 | 6,234,784 |

The build from a fresh directory reproduced the smaller executable
byte for byte on each host. Size is not a proof of soundness.

## Reproduction

From the repository root, build the recipient's tools with the pinned
Lean toolchain and Cargo. The last command checks the theorem as well
as building the extra engine.

```sh
set -e
(
  cd proof-core
  lake build odeverify
  (cd verify2-rs && cargo build --release --locked)
  lake -d ../paper/EXPERIMENTS/receipt build
)
```

Here is the entire receipt command for one of the
[original choices](results-session-link.md#reproduction). Use `arm64`
instead of `x86_64` for AArch64.

```sh
id=ejzvjlh4x5fsyg63eghg42yezyy3brnxoun2nopcdvpt7uzqwroq
ODE_PROOF_CACHE=0 python3 -IB paper/EXPERIMENTS/receipt/receive.py \
  x86_64 "$id" choices/x86_64/direct.o
```

This fixes the procedure before the [next trial](prereg-one-observation.md)
with new suppliers. So far the nonzero case is a theorem, not an
observation of a new library.
