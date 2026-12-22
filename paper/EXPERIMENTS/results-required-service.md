# The missing function that never runs

Bob has a proof that asks for two promises. Carol has a program that
supplies only one of them. Can she justify running it?

Here is a case where the answer is **yes, but not with that proof**.
The program in the machine model has a caller and one other instruction:
a return. There is no function named `large`.

    branch(n), given 0 ≤ n < 64:
        if n < 64 then go to small else go to large

    small:
        return

A transfer here is a tail call. The destination returns directly to the
original caller. The contract asks for termination, respect for memory
permissions, preservation of registers and the trace guarantee. It does
not ask for a particular numerical result.

## Two proofs, one world

The [first proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ImportTrials.lean) tells the verifier to follow both
paths. It passes with both declarations. But no selection of those
declarations can both keep that proof working and have an implementation
for each retained name in this world. The proof needs `large`. The world
does not have it.

The other proof adds the entry bound `63 − n ≥ 0` to the condition
`n − 64 ≥ 0` on the second path. That path would require `−1 ≥ 0`. Now the
verifier can stop following it. Only `small` needs a promise and an
implementation. Changing the proof changes no instruction.

[FewerServices.separation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FewerServices.lean) puts both conclusions
in one theorem. The first proof cannot be justified by restricting its
list of imports to services present in this world. Yet the caller it
describes really does meet its contract in this world. We obtain the
latter conclusion from the second proof and the verified return.

This is more than an implication that might have no legal starting
state. For a fixed placement and initial stack, a start exists for
each number from 0 through 63. The kernel checks the following ordered
trace of a complete execution at each of those 64 starts:

    (4096, 0)  (4100, 0)  (4107, 0)  (4128, 0)  (2040, 8)

The first four pairs identify instructions: compare, branch, tail call,
return. The last pair is the read of the eight-byte return address. The
program returns to 3072 with its stack pointer at 2048. This is a model
of instructions, not an object file. Nothing here tells a physical
linker how to handle a missing symbol.

## Which promises must Carol establish?

Fix an ordered list of clients and their proofs. Start with declarations
under which verification succeeds. For each name, service means that
the first contract found under that name holds for the corresponding
program, including its trace obligations. A restriction keeps all
occurrences of a name or removes them all.

[RequiredService.criterionService](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/RequiredService.lean) proves that
these two statements are equivalent:

* There is a restriction under which the proofs still pass and all
  retained names have service.
* Every name in the [least set for these proofs](results-least-imports.md)
  has service.

For the forward direction, every successful restriction keeps all the
required names, with the same first answers. For the reverse direction,
take just the least set. Once the clients match the code in the world,
either statement suffices to justify each client, even for a recipient
who uses a different vocabulary and proves the [reading](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Selected.lean).

**Carol need not find the least set.** A producer can supply one suitable
restriction. Carol checks the proofs on that restriction and establishes
service for its names. The theorem justifies the conclusion without
asking her to discover proofs or minimize anything.

## Three different failures

* Remove `small` instead. At input 63 the third instruction needs that
  destination. We prove the caller no longer meets its contract by
  deriving a necessary condition on the first three steps of every
  successful run and showing that it fails. This is not an inference
  from a rejected proof.
* Keep the return, but put a promise allowing it eight stack bytes
  first under `small`. The return satisfies that promise too. The
  caller offers zero bytes, so the verifier refuses the call. The
  program still works under the original, tighter promise.
* Keep only `small` in the world. The second proof still passes with
  its import and the import still has service. But there is no longer
  any program under the caller's name. The link premise matters.

Both hosts repeated the [registered study](prereg-required-service.md).
Twenty-one isolated changes to the statements or arguments stopped the
corresponding proofs. The original sources restored the same reports.
To repeat, build the modules of the [least-set study](results-least-imports.md),
including `ImportTrials`. Then compile `RequiredService` and `FewerServices`
in that order with the same Lean project. No new verifier rule or
external contract is involved.
