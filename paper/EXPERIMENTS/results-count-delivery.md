# A contract with no room to move

Can Bob ask for less? Can both suppliers promise more? For the BLAKE3 counters the two questions have the same numerical boundary. Bob needs every index **except the largest word**. Alice and Dave can agree on the exact answer at every index **except the largest word**.

We bound each of Bob's [four saved callers](results-count-client.md) to each of the [two implementations](results-count-index.md) of its index operation. All eight deliveries received `shown` from both ordinary verifiers. Neither the caller's instructions nor its proof records changed. The largest word is a legal input to every **counter**.

## Derive the agreement

Write `M = 2^64`. Pick a unit size `d` of 64 or 1,024 bytes. Consider proposals of this form: accept the indices `0 ≤ i < m` and return the exact value of expression `e` at `i`. Keep the word interface, zero stack below entry, no buffers or extra definitions, and an input kept out of the trace.

[CountDelivery.agreement](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountDelivery.lean) puts two results together.

* The [numerical plan](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeCount.lean) asks about `max(n, 1) − 1` and adds one to the reply. If `m < M − 1`, the legal length `m + 1` needs the very first index the proposal omits.
* The [two index programs](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountIndex.lean) return different words at `M − 1` in the machine model. If `m > M − 1`, the same expression at the same argument would need to give two different results.

Thus both suppliers meet the proposal and the proposal suffices for Bob's plan **if and only if** `m = M − 1` and `e(i) = floor(i/d)` throughout that range. Sufficiency matters: an equivalent expression works too. The result fixes the domain and values, not a spelling, a representation or a proof strategy. It says nothing about proposals that permit several replies at one index.

## What Carol checks

For a binary delivery Carol selects the count contract, target and ABI. She receives one object and one proof file. She does not have to reproduce the assembly experiment. For example, for the AArch64 chunk counter with Dave's implementation:

```sh
p=pairs/arm64/1024/end/count
python3 -I -B lang/ode_tool.py audit "$p.o" --proof "$p.proof" --verifier both \
    --expect-contract kevlcaqifccouqank7jshn44jgfddrdmaozpvpgem6rvlp7nhlhq
```

The result must say `arm64`, `AAPCS64`, two functions, 23 instructions, 100 of 100 code bytes and `shown` from both verifiers. As in the [auditor guide](../../docs/ACCORD-FOR-AUDITORS.md), both engines share the object reader and contract translation. Lean's soundness proof applies to the Lean verifier on the decoded job, not to the Rust implementation or a system linker.

The [laboratory comparison](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/count_delivery.py) asks a second question. Does this delivery close the **particular** argument Bob saved before either implementation existed? The [assembler](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/compose_pair.py) places the caller first and the supplier at byte 64. The [comparison](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/bit_delivery.py) checks every byte, the local and exported symbols, the relocation field and destination, the local contract and the complete original proof sections. The declaration of the imported signature acquires instructions. The caller's decoded section stays the same.

Verification uses the opposite order. [CountDelivery.bind](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountDelivery.lean) takes a verdict for the supplier alone, the saved conditional caller verdict, agreement of the decoded functions and the placement checks. It derives both the complete verdict and the service of the actual composition. It does **not** assume a successful combined verification.

This distinction shows up when we change only the local promise in copies of the proof files:

* Narrow the domain by one. Both verifiers stop in the caller in all eight cases.
* Widen it to every word. The four direct shifts still pass the ordinary entry audit. The other four stop in the supplier. The model executions at the spare word explain why those four cannot supply the wider quotient promise.

Even the four successful variants are different evidence. The entry audit checks the local contract in the supplied proof, not whether it is the one Bob originally chose. The separate comparison detects the change in all eight widened variants.

## What varies in the trace?

Fix the layout in the model: caller at 4,096 and index operation at 4,160. The table counts the instructions fetched and the events in order, including the stack accesses. Code bytes include 15 padding bytes on x86-64 or eight on AArch64. The two proof sizes correspond to blocks and chunks.

| Target | Supplier | Code bytes | Fetches | Events | Proof bytes |
|---|---|---:|---:|---:|---:|
| x86-64 | Direct | 72 | 16 | 19 | 1,826 / 1,850 |
| x86-64 | Through the end | 113 | 26 | 29 | 3,083 / 3,145 |
| AArch64 | Direct | 72 | 16 | 18 | 2,726 / 2,750 |
| AArch64 | Through the end | 100 | 23 | 25 | 4,673 / 4,735 |

For each delivery, Lean proves that every 64-bit length admits an execution in the [chosen entry family](results-count-client.md). Each execution returns to 3,072 with stack pointer 2,048, gives the required count and has the same trace as the run at zero. [CountDelivery.exchange](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountDelivery.lean) proves that the two suppliers give equal counts but different traces for every length.

The eight reference traces form four classes. The target and supplier distinguish them. Changing the unit size does not. At these placements the two divisors change immediate operands but not the instruction and memory addresses. This is not a timing measurement.

## Reproduce the assembly

Use the saved `callers` and `suppliers` directories from the two studies, the same `REF` and a fresh directory name for `pairs`. The build replays the proofs without searching for new ones. The last command is for a Linux x86-64 host. On an Apple AArch64 host use `arm64` instead.

```sh
export ODE_PROOF_CACHE=0
python3 paper/EXPERIMENTS/count_delivery.py build "$REF" callers suppliers pairs
python3 paper/EXPERIMENTS/count_delivery.py native suppliers pairs x86_64
```

The two hosts agreed on all 16 delivery files, 33,268 bytes, and on the complete trace report. Each assembly process received only the two pairs, target, expected IDs, assembly script and audit installation. Each ordinary receipt ran in a fresh interpreter. The larger study also runs the Lean arguments and comparisons. The separate directories are not an operating-system sandbox.

Each processor passed 10,000 counter calls and 9,996 separate index calls. The inputs include every length where word rounding would overflow, both sides of unit boundaries and powers of two. The oracle counts whole units and tests the remainder. Only the original pairs went to hardware, within their contracts. These tests exercise the count operations, not the hash.
