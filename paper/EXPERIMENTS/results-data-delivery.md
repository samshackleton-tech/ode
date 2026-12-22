# The proof stayed put. Two reads moved.

Bob proved his caller before there was a supplier. It calls double twice. Dave can now bring a table Bob never saw, and Carol can verify the composition. **Neither Bob’s code nor his proof had to change.** Carol does have to account for the table.

The surprise was how much else we could reuse. The entire proof file for the [earlier addition program](results-delivery.md) works for each new program on the same architecture. This includes the supplier’s deductions, Bob’s deductions and the contract that connects them. The instructions differ. So can the memory they need.

## A constant in two places

The commission says to return `x + x` for `0 ≤ x < 2^63`, with a zero-byte stack frame. Dave computes `x + k × x`. With `k = 1`, this is addition again.

For x86-64 and AArch64 the [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/data_delivery.py) compiles an Ode function with the constant in an instruction. For x86-64 it also uses the instruction-table encoder to make a small object with two 64-bit words, `[1, 2]`. Here are the five instructions of that supplier, with the table named for clarity.

```text
lea  r11, [rip + table]
mov  rax, qword ptr [r11]
imul rax, rdi
add  rax, rdi
ret
```

We made this example directly at the object level. It adds no source declaration. Ode’s AArch64 instruction table has no corresponding row for taking the address of file data.

The [verifier](../../proof-core/Core.lean) follows the address into the selected piece of read-only data. It gets the value 1 from the actual bytes. `symMul64Known` returns the other operand when one factor is 1. The addition then needs the same two arithmetic deductions as before: `2 × x` is nonnegative and below `2^64`. The earlier shift uses neither deduction. Its 61-byte proof consists of the function header alone.

We noticed the byte equality after trying proof search on the new **suppliers**. In the repeat, we copied the earlier proofs directly. A separate observation of the build saw the two immediate compilations, three table encodings and nine invocations of the [pair assembler](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/compose_pair.py), with no prover calls. A control that asked for a fresh proof of the earlier sum did register the calls. We never repeated proof search for Bob’s caller.

## What moved

The caller starts at 4,096. On x86-64 it calls the supplier at 4,128 twice. The load is at 4,135. Put the table at 8,192, then at 12,288. Count fetches and memory accesses together from one. In the ordered model trace **only events 6 and 17 change**: each is an eight-byte read at the new address. All 19 fetches and all five stack accesses stay put.

We checked both call relocations and the data relocation in the object. The latter is `R_X86_64_PC32` at offset 35 in the combined text, with addend −4. The four-byte field ends at 4,135, so the displacements are 4,057 and 8,153. Both fit, both tables meet the 64-byte alignment, and neither overlaps code or stack. The relocatable object stays the same; the displacement to install does not.

[DataDelivery.moved](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DataDelivery.lean) lifts this comparison from the two runs on zero to **any** two legal runs at those placements. Even their inputs and scratch registers may differ. A second table `[1, 3]` gives the same result and trace at each placement. Only one byte of the object changes. But a memory at the same address cannot satisfy both loading obligations: `second` derives equality of the second words if both are loaded in one state.

As an extra control, `[1, 1]` with the address advanced by eight bytes also passes. Its reads move from 8,200 to 12,296. Selecting its first word instead still passes both verifiers with the very same proof. Presenting that choice as a read of the second word fails the study’s separate address test. A correct answer is not evidence of a particular access.

## The right answer without the right to read

Use input 1. Keep the code, the address and the correct `[1, 2]` bytes. Remove the data list from the conditions Carol checks. The same initial state still qualifies. A model execution allowed to touch any byte returns **4**.

Nevertheless the program cannot meet the contract with the old permissions. `required` follows the actual machine transitions into the callee. If the prefix reaches this load, a safe execution must have permission to read all eight bytes. A call can pass on only rights its caller has. `denied` shows that with the empty data list no `RunsPlain` derivation is possible from this entry, **for any postcondition**.

The empty list also admits a state with zeros where the table should be. Here are three counterexamples on input 1. The last column is the result of a returning execution in the model with access to all bytes. The promise requires 4.

| Change | First address read from the table | Result after two calls |
|---|---:|---:|
| Drop the data requirement; supply zeros | 8,192 | 1 |
| Change the selected word from 1 to 0 | 8,192 | 1 |
| Keep `[1, 2]`; change the addend from −4 to 4 | 8,200 | 9 |

The first row changes the claim, not the file. In the other two rows every instruction byte and proof record in the relocatable files stays the same. Both verifiers reject the supplier and the composition. The stronger conclusion comes from [Prepared.wrong](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Prepared.lean): the legal entry and contrary return disprove `Meets`. None of these cases went to a processor.

## What Carol checked

First, Carol audited each positive supplier and each complete composition with both verifiers and the expected contract ID. Each isolated command ran with the [audit files](../make_facts.py), not the producer tools. In one pass per host, 18 pairs passed, 18 commands lacked a proof, 18 gave the wrong contract ID and 31 reached both verifiers with evidence they rejected. These last controls include crossing the shift and addition proofs in both directions. The engines agreed on every decision.

Second, the Lean study used the [original six caller files](results-contract-first.md) and the [proof published before the supplier](results-prepared.md). It compared the complete decoded functions, including contracts, instruction bindings and proof items, and the actual data lists. `deliver` uses the supplier verdict and the caller’s conditional proof, **not** a verdict on the combined job. It gives `Meets` and `TraceOk` in one linked world with the delivered data. At the stated placements an entry exists exactly for `0 ≤ x < 2^62`. Every such entry has a returning execution. Every return gives `4 × x`, PC 3,072, stack pointer 2,048 and one fixed trace for that program and placement.

These are sizes of the complete deliveries. Text includes alignment padding. The last two columns count events in a single model execution. The three table choices have the same sizes.

| Target and method | Instructions | Text B | Data B | Object B | Proof B | Fetches | Memory accesses |
|---|---:|---:|---:|---:|---:|---:|---:|
| x86-64 shift | 12 | 39 | 0 | 1,024 | 1,027 | 15 | 5 |
| x86-64 sum | 12 | 39 | 0 | 1,024 | 1,176 | 15 | 5 |
| x86-64 immediate | 13 | 47 | 0 | 1,032 | 1,176 | 17 | 5 |
| x86-64 table | 14 | 50 | 16 | 1,184 | 1,176 | 19 | 7 |
| AArch64 shift | 13 | 56 | 0 | 1,040 | 1,397 | 15 | 2 |
| AArch64 sum | 13 | 56 | 0 | 1,040 | 1,490 | 15 | 2 |
| AArch64 immediate | 15 | 64 | 0 | 1,048 | 1,490 | 19 | 2 |

Linux and Apple silicon agreed byte for byte on the 36 object and proof files and the replay report. The nine positive compositions each passed 184 native inputs including both endpoints, 1,656 calls in all. These were tests on matching processors, not measurements of their traces or speed. The proofs concern decoded jobs and model executions. File interpretation, physical linking and execution on a processor remain separate links in the argument.

## Replay

Use the saved `callers` and `pairs` from the [first delivery](results-delivery.md). With `SoundTop`, `odeverify` and the release `ode-verify2` built, run from the repository root. Run the build once. Then choose the native command for the current processor.

```sh
set -e
export ODE_PROOF_CACHE=0
(
    cd proof-core
    for m in Selected ContractFirst Substitution ReductionMeaning HelperDelivery FuturePieces PieceLayout Prepared; do
        lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" "../paper/EXPERIMENTS/$m.lean"
    done
)
python3 paper/EXPERIMENTS/data_delivery.py build callers pairs tables
```

Linux x86-64:

```sh
python3 paper/EXPERIMENTS/data_delivery.py native callers tables x86_64
```

Apple silicon:

```sh
python3 paper/EXPERIMENTS/data_delivery.py native callers tables arm64
```

The five axiom reports used only standard axioms. All 21 separate proof changes broke their intended steps. Of 42 changes to the decoded inputs and proofs, 37 stopped replay and five CRLF copies preserved the report. The [registration](prereg-future-pieces.md) gives the predictions. The sum comparison, proof reuse and equal-word control were additional tests. No contract, verification rule or source language changed.
