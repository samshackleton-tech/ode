# One count, one trace, 1,024 possible arguments

Bob counts the BLAKE3 chunks in a message of 1,026 bytes. His program calls a helper that takes a byte index and divides it by 1,024. The helper returns one. Bob adds one and gets two chunks.

**Which index did he pass?** For the [delivered instructions](results-count-delivery.md), exactly 1,025. Now suppose Carol knows the binary and the result, but not the length. Give her the entire model trace too: the address of each instruction and the address and size of each memory access, in order. **Every index from 1,024 through 2,047 is still possible.**

For example, index 1,500 is not a byte of the 1,026-byte message. It really does reach the helper on a message of 1,501 bytes, with the same answer and the same trace. The helper takes a number, not a buffer. It reads no message byte.

## From an instruction to an argument

We kept the four [callers](results-count-client.md) and both [suppliers](results-count-index.md) for each. The callers count either blocks of 64 bytes or chunks of 1,024 bytes. Write `d` for that size, `n` for the length and `M = 2^64`. All lengths from zero through `M − 1` are legal.

Here is the calculation in all eight compositions. The middle line describes the argument register **after control transfers** to the helper.

```text
safe    = if n == 0 then 1 else n
index   = safe − 1
answer  = floor(index / d) + 1
```

BLAKE3 needs one data block and one chunk even at zero. At the other end, the largest length passes `M − 2`. Every smaller index `i` occurs too: take length `i + 1`. Thus the actual calls use the entire commissioned range and **never** the spare word `M − 1`.

We used the [same entry states](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/HelperDelivery.lean) as in the delivery study, with the caller at 4,096. Each cell below gives the instruction address and stack pointer in the model, in that order.

| Point in the execution | x86-64 | AArch64 |
|---|---:|---:|
| At the call instruction | 4,125 / 2,032 | 4,128 / 2,032 |
| At the helper's entry | 4,160 / 2,024 | 4,160 / 2,032 |
| Back in the caller | 4,130 / 2,032 | 4,132 / 2,032 |
| After the caller returns | 3,072 / 2,048 | 3,072 / 2,048 |

On x86-64 the call puts the return address on the stack. AArch64 uses the link register. The call leaves the index intact in `rdi` or `x0`, respectively. The reply comes back in `rax` or `x0`.

[FirstCall.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FirstCall.lean) separates two questions. `Forces` accounts for **every** choice of the values an instruction leaves free. `Steps` records one particular path. The proof splits a complete execution into the path to the first call, the helper's execution and the caller's continuation. The continuation starts in the very state in which the helper returned. Conversely, putting those parts together gives a complete execution.

[CountEntry.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountEntry.lean) follows seven ordinary instructions on x86-64 or eight on AArch64 before the call. The proof of the argument needs neither supplier. The proof of the reply uses the supplier's promise, after establishing its entry conditions at the actual transfer. We did not add a register observation to the trace or an argument promise to the count contract.

## What the answer and trace determine

Fix one delivery and its placement. Let `E₀` be its trace at length zero. [CountVisit.possible](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountVisit.lean) gives an exact test. Some legal execution has argument `i`, final count `c` and trace `E` **if and only if**

```text
E = E₀     and     0 ≤ i < M − 1     and     floor(i / d) + 1 = c.
```

The reverse direction matters. Every candidate has a complete execution, not just the right quotient. The [numerical choices](results-count-choices.md) for a given count are exactly the arguments the actual code can pass when the length varies and that count and trace stay fixed. There are `d` candidates for each attainable count except the largest, which has `d − 1`.

At a **fixed** length the code chooses the last byte, with zero by convention. Choosing the first byte of the last unit would give the same count. The two choices coincide exactly at zero and at lengths with remainder one on division by `d`. A replacement that promises only the count need not make this call at all.

## Three changes of one byte each

We changed one immediate operand at a time in copies of each object. Neither verifier accepted the saved proof for any of the 24 copies. That tells us about the evidence. Separate model executions tell us what went wrong.

* **Use zero instead of one for the empty message.** Subtracting one now passes `M − 1`. The direct shift returns `M/d − 1`, so the counter gives `M/d`. The other supplier returns the largest word and the caller's increment wraps to zero. Neither supplier owes Bob an answer at this index.
* **Subtract two instead of one.** At length 1,026 the chunk counter now passes 1,024 and still returns two. At length 1,025 it passes 1,023 and returns one instead of two.
* **Add two instead of one after the call.** The whole prefix through the call still matches. At length 1,026 the chunk counter passes the right index but returns three.

All 32 control runs kept the trace of their respective originals. No changed code ran on hardware.

## Check the result

Use the saved directories and the same `REF` as in the [assembly study](results-count-delivery.md). From the repository root:

```sh
ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_entry.py "$REF" callers suppliers pairs
```

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/count_entry.py) checks the original files, runs both ordinary verifiers and compares the 68 files in the reconstructed study with their recorded digest. It seeks no proofs. The Lean replay checks complete functions and placements. It compares each instruction through the call with the description in the proof, including operands, effects, feature requirements and next offsets.

That last comparison asks for identity, not just agreement on answers. In a separate test we wrote `0x01` instead of `0x1` in copies of the decoded statements. Both verifiers accepted the same raw proofs. The instruction comparison detected the change in spelling.

The two hosts agreed on the report. Each ran 13,124 visits in the model on the original programs, including all lengths that give the first, second and last counts, plus the 32 controls.

The Lean kernel checks the general theorems. File reading, ELF decoding, digest comparisons and the execution of the replay on particular files take place outside that kernel. The proofs concern the decoded programs and the stated entry family. This [study](prereg-count-entry.md) covers the counters, not the whole hash or hardware timing.
