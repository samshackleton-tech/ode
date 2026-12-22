# Four calls before a library exists

Carol orders the bitwise XOR of three bytes. Bob wants to use one
library for the following session:

    x = start(a)
    y = feed(x, b)
    z = feed(y, c)
    return readout(z)

**Bob can finish both his machine code and its proof before the supplier
chooses how to represent a checksum.** He can even prove that the client
makes exactly the calls above. The two conclusions differ: swapping
`b` and `c` makes no difference to XOR. A test of every answer would miss
that breach of the agreement.

This is the caller stage of the [registered experiment](prereg-session-caller.md).
No implementation, mathematical body or proof of any operation went
into it. It makes a conditional claim, not a claim that a library
already exists.

## What Bob proved

The [interfaces](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_order.py) give the operations local names.
They describe a byte as a full word below 256. At a call, Bob can rely
on the C register convention and a stack allowance of zero bytes below
the callee's entry pointer. The arguments must stay out of the
instruction and address trace.

Let `initial`, `absorb` and `answer` stand for the mathematical results of
the three operations. Bob's inner contract asks for

    answer(absorb(absorb(initial(a), b), c))

1. [SessionOrder.parametric](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionOrder.lean) proves that the ordinary
   verifier accepts the decoded caller given the three declarations,
   **for every choice of the three expression bodies**. Their names,
   parameters and positions are fixed. Each call gives the verifier a
   result it can recognize when it reads the expression at return. It
   needs no deductions after the header `for client`. The proof in Lean
   stops the calculation after the first call and proves that either
   value of a trace mark lets the rest pass. The verifier itself does not
   change.
2. [SessionMeaning.commission](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionMeaning.lean) requires the three
   services and one relation between the storage byte and the checksum.
   The supplier must show that starting relates the reply to `a`, feeding
   advances the checksum by XOR, and reading returns it. The theorem
   gives Bob's routine Carol's contract. The three definitions no longer
   appear in the conclusion. This includes the permissions, stack,
   register preservation, termination and trace guarantees.
3. [CallDiary.actual](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CallDiary.lean) relates the verifier's register
   expressions to the arguments and replies in an execution. Forget the
   record and one gets exactly the existing machine executions. No new
   event goes into the trace. [SessionProtocol.protocol](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionProtocol.lean)
   shows that each reply is passed on as agreed. The same relation works
   at all three intermediate states. With the chosen library linked in
   the model, every visit to a role uses the program with its selected
   instructions. The proof concerns the client's own calls, not calls
   made inside the library.

For each of the 16,777,216 triples, `legal` exhibits an entry state in
the lab placement. Given service, `allInputs` gives a complete execution
for each and one common trace for all these executions. The theorem
compares runs of the same program, not different libraries.

## The freeze

The [source](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_client.ode) states Carol's external result. The
[driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_caller.py) compiles the client, packs the inner
contracts and the complete caller records into `.ode.proof`, and decodes
that object. The lab applies [SessionCaller.freeze](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionCaller.lean)
only after matching the decoded function, including every effect, operand
binding, next address, feature requirement, contract and proof item,
and checking the declarations and Carol's separately decoded order.

Each row gives the client's size and the byte offsets of its four calls
in instruction order. On x86-64 the relocation starts one byte after
the opcode. On AArch64 it starts at the instruction.

| Target | Instructions | Code bytes | Call offsets | Relocation offsets |
|---|---:|---:|---|---|
| x86-64 | 14 | 56 | 13, 25, 38, 46 | 14, 26, 39, 47 |
| AArch64 | 13 | 52 | 16, 24, 32, 36 | 16, 24, 32, 36 |

Each object occupies 1,480 bytes. The 532-byte proof section is
identical, including the 11-byte record with its final LF. Here are
the SHA-256 digests. The statements are private verifier inputs, not
extra files for a recipient.

```text
source       9018bb868be8c0d670dc7ae1ef235dfcd553e28d17ee3626e445376e6ec0ec23
interfaces   e55cded81bc9ae6b5aa51cf360d70457c0314a19539e223b4852999fbb88ddc1
.ode.proof   f2861a7baadf7367d648a7b4a4a0af076d00aa0e91b1d2e4863ce64e9811ec50
records      99a7f9e011053ceb3785064fe81988cd323297ea84fb23a1344b05d4edd57887
x86 object   667a0552a88c69d22500c23460e0cc623629780bfe90ffcc1bf7617ea2f2b869
x86 .text    c8a9fc4b24823aa029e0b1cbbb583d02d9e8af94396527f05a353f88db1fdd45
x86 input    e9838fe62440ab8c87d17f9f61e5dcecc5487d109134b287d4d709a2648a2ddf
Arm object   5d1b0109f72749729fab629de9f7c9d624f1e5f6d8d31583e902408429a90516
Arm .text    7ce863c4dd0517771ce4b8e60a2a087b03a3c238d7424c3b7f785f41db68b672
Arm input    7b7f827a6ca483376c188066ad1bcf13ff1db31ad70b351659c5fff8ba8e8f8b
```

## Tests that distinguish the claims

Two bytes suffice to exchange the source registers of the two stores.
The calls, relocations and certificate stay the same. The reader matches
the resulting instructions to a second calculation. `separates` proves
that, for distinct `b` and `c`, no complete execution of those changed
instructions with the promised services can have Bob's agreed record.
We do not infer a wrong numerical answer or run the changed code.

The binding test stopped 16 changes per target: that exchange, five
pairs of call targets, three missing declarations, a different order
of declarations, a larger stack allowance, a different expression and
four changes to evidence. These are mismatches with the freeze, not
necessarily failures of the operations. CRLF gives the same records
but a different object. Both hosts produced identical objects and
reports. All 85 isolated changes to the five Lean modules broke their
intended proofs. The original 26 axiom reports use only standard axioms.

Neither object is a standalone release. Even given Carol's order, the
auditor stops at the three external references. Both whole-program
verifiers stop at the first missing section. The universal conditional
proof is in Lean. Applying it to these files relies on the reader,
decoders, tables and comparison with the decoded functions.
Only a complete library can answer the next question:
can a recipient verify the actual composition with both ordinary
verifiers? Neither a general linker nor the correspondence of the
instruction tables and decoders with hardware is proved here.

## Reproduction

From the repository root, with a fresh output directory:

```sh
set -e
export ODE_PROOF_CACHE=0
(
  cd proof-core
  lake build odeverify odeprove odespec Reader SoundTop
  (cd verify2-rs && cargo build --release --locked)
  for m in CallRuns DelayCode Selected ContractFirst Substitution ReductionMeaning \
           HelperDelivery SessionFrame SessionOrder SessionMeaning CallDiary SessionProtocol
  do
    lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/$m.olean \
      ../paper/EXPERIMENTS/$m.lean
  done
)
python3 paper/EXPERIMENTS/session_caller.py callers
```
