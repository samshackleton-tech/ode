# Can a proof of the agreement cost no extra instructions?

Base `b68ff42`. A [final-reply test](results-spare-state.md) can get
expensive with even a little spare storage. Carol is a verifier, not a
black-box tester. Try to let her ask for the equations themselves.
Keep the [four existing libraries](results-two-bits.md), caller, external
order and application audit. Change only evidence supplied by producers.

## Proposed experiment, not new rules

Start consumes one byte. Each feed takes another. A readout gives a
byte. The new question is about a precise, stronger agreement: **every
in-range storage value has a meaning in this library**, not merely the
values reached by starting and feeding. This need not entitle Bob to
switch to a different library during a session.

Require these facts of the supplier, in addition to verifying all the
ordinary role contracts. The names are the [existing local names](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_order.py).

    at the entry of start(x):
        answer(initial(x)) == x

    at the entry of feed(s, b):
        answer(absorb(s, b)) == answer(s) ^ b

Use ordinary `check 0` blocks with these exact assertions, no bindings
that could shadow the contract parameters. Carol selects the obligations;
she must check their presence, position and meaning. No law follows
from the mere existence of a block, an equality between two absent
values, or an assertion at a point an execution may never reach.

## Proof before examples

1. Try to prove in Lean, directly from the present verifier, that a
   successful verdict establishes such an assertion at **every legal
   entry**. Account for the actual environment, entry conditions, all
   checks, any leading trace steps, the instruction lookup and proof
   cursor. Do not change the kernel or assume the assertion's meaning.
2. Derive operation results from the verified role programs in one world.
   Use the two facts to obtain a single interpretation satisfying the
   [laws](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean). Require actual values, byte bounds, and a
   legal entry for every argument. Try the theorem for arbitrary storage
   bounds within a machine word. Use neither a premise about triples nor
   a test of a particular answer. Distinguish this total interpretation
   from the weaker guarantee about reachable states with a counterexample.
3. Freeze the proof and recognition test before producing these augmented
   proofs. Require the ordinary whole-object audit and both verifiers
   with caches off. Take proofs only from the object's `.ode.proof`.
   Prove what a positive decision entails. No need to recognize suppliers,
   enumerate histories or run the library.

## Measurements and controls

After the freeze, let each supplier work from its own units and the
commission without the caller. Use the original objects for Direct, Flip,
Mask and Drift on both targets. Try adding just proof records to the two
roles; account for every byte added. Assemble from objects only and keep
the original client, operation code, relocation targets, definitions and
external promise. Try to get the direct-law decision for the first three.
For Drift, separate a failed replay from a proof that the law cannot hold.
Test absent and misplaced obligations, different assumptions and changed
evidence; compare whole reader inputs and repeat on both hosts. Use
isolated reversals for the new arguments.

Do not revise either verifier or the [earlier procedure](results-answer-receipt.md)
to get agreement. Record a failure of the ordinary rules separately from
a mathematical failure. No new language, file format, production acceptance
rule, machine or trace semantics, live model, timing or native execution
of the supplied code.
