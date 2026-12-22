# The caller is right. No Ode proof file can show it.

Bob has a counter that promises the number of BLAKE3 chunks in a message. He wants to use it to find out how many more bytes he must feed before he can [switch hash implementations](results-blake-handover.md). Can he prove his caller without seeing the counter?

**Yes, in Lean. No, with the current Ode verifier.** Both conclusions concern the same decoded instructions, the same two contracts and the same call. We proved them together for System V AMD64 and AAPCS64. We did not supply a counter implementation.

This is a failure of completeness, not soundness. The verifier misses a valid argument. It has not certified a false one.

## One theorem, two conclusions

Here is [the separation theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayGap.lean) in full. `arm` selects the target. `dep` is the symbol at the call. The expressions `wait arm` and `count arm` denote the [two chosen contracts](prereg-delay.md), not the programs.

```lean
theorem separation (arm : Bool) (dep : String) :
    Serves (code arm dep) (wait arm) dep (count arm) ∧
    ¬ Provable (code arm dep) (wait arm) dep (count arm) := by
  constructor
  · intro w p shape supply
    exact DelayService.service (parts shape) supply
  · rintro ⟨f, done, ds, rest, shape, goal, binding, ok⟩
    exact excludes (two shape) rfl goal binding ds rest ok
```

`Serves` considers every placement of the caller in every program world, meaning a collection of programs with names and addresses. If the counter is available at the named entry and meets its promise in that world, the caller meets its own functional and trace obligations. The trace records instruction addresses and the addresses and widths of memory accesses. This is a **conditional proof**. It does not assert that any particular binary supplies the entry.

`Provable` asks whether *some* choice of evidence lets the Lean verifier accept these instructions against this contract. The author can supply assertions, loop invariants, joins and proof steps. Even the surrounding functions and definitions may vary. Lookup at the call must still give the named promise. There are no read-only data pieces.

The second conclusion says that no such evidence exists. It also rules out an ordinary whole-program proof under the same conditions. Both conclusions are theorems about the [machine model](../../proof-core/Machine.lean) and the [Lean verifier](../../proof-core/Core.lean), not about the file readers, physical loading or the Rust verifier.

## Where the proofs meet

The count is one at zero bytes. Otherwise it is `(n + 1023) / 1024`, with a mathematical addition. At the call, the verifier wants to decide `n == 0` before it can record the promised answer. The [two-path argument](results-delay-caller.md) shows why no proof can do that: any proof that gets that far must still account for inputs 0 and 2 in the same symbolic state. Neither a single ordering nor the shortcut for a bit will do.

The direct proof can use the full conditional promise. It has no need to choose one branch for every input. It must instead show that the actual call is legal, that the code handles every reply the contract permits and that the two runs have the same trace when the contract requires it.

**We used the same proof of the instructions leading to the call in both arguments.** It gives the register contents, memory and trace for every admitted start. Specializing that result to 0 and 2 establishes the obstruction. Keeping it general lets the proof continue through the call.

## Sixteen bytes down

Let `S` be the caller's stack pointer on entry. The caller has 32 bytes below `S`. Here is what occupies the top half of that space while the counter runs. Each cell is eight bytes.

| Address | AMD64 | AArch64 |
|:---|:---|:---|
| `S − 8` | Previous `rbx` | Previous `x19` |
| `S − 16` | Address after the call | Caller’s original link register |

On AMD64 a push saves `rbx` and the call pushes the return address. On AArch64 the caller reserves both cells and stores both registers. The call puts its return address in `x30`.

In both cases **the counter enters at `S − 16`**. It may write all the bytes from `S − 32` through `S − 17`. The [stack proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayStack.lean) and [call proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayVisit.lean) show why neither saved cell is in that region. The caller puts the length in `rbx` or `x19` before the call. The calling convention requires the counter to preserve that register. The caller can recover both the length for its calculation and the old register value for its own caller.

With the guaranteed count `q`, the [register instructions](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayMiddle.lean) compute the number of pending bytes `n − (q − 1) × 1024`. If that number is at most 64, Bob can switch now. Otherwise the wait is 1,025 minus that number. [The full proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayService.lean) covers the permitted choices of flags, the final registers, memory, stack and return address. `recovery` connects the returned word to the earliest guaranteed restoration, even when the message length limit prevents Bob from waiting that long.

## A reply is not a trace

Suppose the counter returns one. A state with one in the result register might satisfy the numerical promise and contain a trace the counter could never produce. Its trace guarantee says nothing about such a state.

[CallRuns.actual](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CallRuns.lean) lets us carry an actual execution into the proof of the continuation. For each complete run we get a state `r` reached by the counter. The caller continues from **that same `r`**.

Now compare two starts that the delay contract requires us to compare. The instructions before the call put the counter in states that its own contract requires it to compare. Its two actual executions therefore leave equal traces. The remaining caller instructions append the same fetches and stack addresses. This covers a zero argument paired with a nonzero one. Proving equality only within each case would miss that pair.

Fix the supplier and place every function at address 4,096 or above, clear of the example stack. For those starts, `available` gives a complete execution at every length from zero through `2^64 − 1` and one common trace. Another supplier may have a different trace. No timing claim follows.

## What this cost

The two callers contain 17 and 20 instructions. The seven Lean files introduced for this [study](prereg-delay-semantics.md) total 1,426 lines, including comments, common lemmas, instruction descriptions and the link to the earlier exclusion proof. That is not a proposed way to distribute short functions. It tells us what an improvement to the proof language must accomplish without asking the programmer to add an instruction.

We still have **no Ode certificate to deliver**. Neither a proof of a different program nor a new name for the counter would answer the question we asked.

## Replay

Set `INPUT` to the output directory of the [source experiment](results-delay-caller.md) and `REF` to the [selected BLAKE3 specification](prereg-blake-stream.md). From the repository root:

```sh
export ODE_PROOF_CACHE=0
(cd proof-core && lake build SoundTop Reader)
python3 -B paper/EXPERIMENTS/delay_semantics.py "$REF" "$INPUT"
```

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delay_semantics.py) selects seven files by digest: the source, two declarations, two objects and two statements. It decodes both objects again and compares the complete statements. The Lean application compares every [instruction field](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/DelayCode.lean) with the subject of the theorem. It reads no proof file and performs no proof discovery.

Both hosts reproduced the two conclusions. In the model, changing the immediate 1,025 to 1,024 after the call kept the earlier two-path witness but broke the full instruction match. Tested separately with the promised reply at 65 bytes, the changed calculation gave 959 instead of 960. The failed match and the wrong answer are distinct observations. We ran no study program on hardware.
