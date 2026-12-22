# One doubling contract, four deliveries

Bob calls a doubling service twice. On input 1 the answer should be 4. Change the first call’s target in the object’s relocation table to the supplier’s addition helper and the answer is **2**. Redirect the second call instead and it is **3**. The instruction bytes in the object and the proof records stay exactly the same.

Bob needs the doubling contract, not the addition contract. **Carol must still verify the helper and where each call goes.** This is the second part of the [registered experiment](prereg-helper-boundary.md). The [original caller](results-contract-first.md) predates all the suppliers. We used its two objects, two statements and two proofs as delivered.

## Why the target matters

The supplier’s `plus(a, b)` returns `together(a, b)`, defined as `a + b`. Here is the AArch64 part of [the doubling entry](../examples/delegate.ode):

```ode
for arm64 asm {
    mov x1, x0
    place {
        fact together(x, x) == x + x
    }
    b plus
}
```

The move supplies the helper’s second argument. The jump uses the caller’s return address, so doubling needs no stack space. On x86-64 the two instructions are `mov rsi, rdi` and `jmp plus`.

Take a legal initial state with zero in the second argument register. Skipping the first move gives `(1 + 0) × 2 = 2`. Skipping the second gives `(1 + 1) + 1 = 3`: the helper left the first copy of 1 in that register. Both ordinary verifiers stopped at the caller’s arithmetic proof.

A failed proof alone would not show that the promise was false. [HelperDelivery.wrong](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/HelperDelivery.lean) proves that the program breaks the contract by exhibiting a legal input and an execution in the machine model. We obtained both counterexamples for every delegating build. Only the correct objects went to processors.

## What the proof needs at the jump

Writing just `return plus(x, x)` gave **`no proof found`** on both targets. The helper promises `together(x, x)`. The prover still needs a fact connecting that value to the arithmetic expression `x + x`.

The `place` above does this without adding an instruction. Its proof opens the definition (`t open 0`) and carries the equality forward. At the jump, [assumeCallRet](../../proof-core/Core.lean) finds the known value of the call and supplies both inequalities of the equality. A `check` at the same position proves the same fact but does not carry it forward. The arithmetic proof then stops again. The plain version, the `check` and the `place` produced **identical object files** for each target. Both verifiers accepted the proof with the `place` against each copy.

The portable version states the argument this way:

```ode
let y = x
join invariant together(x, x) == x + x
return plus(x, y)
```

In these builds the copy goes through a local register, costing one more move at each invocation. The invariant itself emits no instruction.

## What can change behind the contract

The [earlier composition rule](results-delivery.md) requires the supplier’s whole ordered list of contracts to match the caller’s premises. The new supplier has two entries. Bob has one premise. `HelperDelivery.extra` proves that the lists cannot match.

[Selected.close](results-selected.md) instead uses the supplier’s separate verdict and Bob’s conditional verdict. It discharges just the doubling premise. The doubling contract uses addition directly. The theorem `independent` proves that its meaning stays the same for **any** list of supplier definitions, including Bob’s empty list. Bob needs neither the helper’s name nor its mathematical definition. Both sides still share the same program world and the same list of read-only data pieces, empty here.

We then changed `together` to `b + a`. Both deliveries worked. Exactly one line changed in each certificate’s helper block. The objects and the raw proof steps matched byte for byte. Changing the definition on just one side of the comparison between supplier and assembly stopped the match. **A valid replacement and an exact copy of a delivery are different claims.**

## What Carol can establish

The [assembler](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/compose_pair.py) takes two object/proof pairs, the target and two independently chosen contract IDs. It preserves the supplied proof sections. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/helper_delivery.py) checks the code, padding, symbol extents, transfer targets and relocations. It compares each decoded function, including its contract, bindings and proof, with the corresponding part of the assembly. The helper comes first in verification order; the caller comes first in memory.

`HelperDelivery.assembled` establishes the caller’s execution and trace guarantees in that placement. It does **not** assume a verdict for the combined job. Separately, Carol’s ordinary `ode audit` checks the entire delivery with both verifiers. The isolated audit runs without either producer’s source, compiler or prover. The additional Lean experiment uses the original caller statement and the decoded jobs. Its theorem does not cover ELF decoding, physical linking, loading or hardware.

With code starting at 4,096, `domain` exhibits a family of legal entries for exactly `0 ≤ x < 2^62`. For each such input a model execution exists. Every execution from that entry returns `4 × x`, with return PC 3,072 and stack pointer 2,048. For each build, `shared` identifies the ordered trace of a run at zero as the trace for the whole family. Different implementations need not have the same trace.

These are costs of the complete assembly. Instructions count the function bodies once. Fetches count both calls. Code bytes include padding; proof bytes include the helper block. The two orders of addition have the same counts.

| Target | Supplier | Instructions | Fetches | Code bytes | Object bytes | Proof bytes |
|---|---|---:|---:|---:|---:|---:|
| x86-64 | Shift | 12 | 15 | 39 | 1,024 | 1,027 |
| x86-64 | Addition, either order | 14 | 19 | 56 | 1,088 | 1,783 |
| x86-64 | Portable | 15 | 21 | 59 | 1,096 | 1,828 |
| AArch64 | Shift | 13 | 15 | 56 | 1,040 | 1,397 |
| AArch64 | Addition, either order | 15 | 19 | 72 | 1,104 | 2,186 |
| AArch64 | Portable | 16 | 21 | 76 | 1,112 | 2,231 |

In addition to fetches, every x86-64 trace has five stack accesses and every AArch64 trace has two. The driver predicted each event in order from the instruction offsets, symbols and call sites. These counts are not timings.

## Controls and reproduction

The two hosts agreed on all 32 object and proof files and the complete Lean report. In one audit pass on each host, 16 of 98 CLI cases were `shown`. Omitting `--proof` stopped 16 at argument parsing. A different ID or export name stopped 16 before verification. Both engines stopped the other 50 at the expected obligation, including changes to the helper promise, definition, proof step, carried equality and call targets.

Of 30 separate changes to the Lean replay’s input files, 24 stopped the replay. The six that passed changed LF to CRLF or exchanged the private definition consistently, including the comparison cases for the two redirected calls. Fourteen separate theorem edits broke the intended proofs. The ten axiom reports used only standard axioms.

On Linux x86-64 and Apple silicon, each of the four deliveries passed 184 distinct native inputs, including 0 and `2^62 − 1`: **1,472 calls** across the two processors. These are tests, not proofs of physical execution.

From the repository root, build the tools and the four imported Lean modules:

```sh
set -e
export ODE_PROOF_CACHE=0
(
    cd proof-core
    lake build odeverify odeprove odespec SoundTop
    cargo build --release --locked --manifest-path verify2-rs/Cargo.toml
    for m in Selected ContractFirst Substitution ReductionMeaning; do
        lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" "../paper/EXPERIMENTS/$m.lean"
    done
)
```

Use the saved `callers` and `pairs` directories from the [first delivery](results-delivery.md#reproduction), or reproduce those first. Give the build a fresh output directory. For the native test choose the line matching the host.

```sh
python3 paper/EXPERIMENTS/helper_delivery.py build callers pairs delegated
python3 paper/EXPERIMENTS/helper_delivery.py native callers delegated x86_64
python3 paper/EXPERIMENTS/helper_delivery.py native callers delegated arm64
```
