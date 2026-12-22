# Two calls, nine proofs, no suppliers yet

Bob wants to send a bit and get it back. He can choose among four contracts for sending it and four for reading the reply. Can he tell which pairs will work, compile the caller and prove its actual instructions before either supplier writes any code?

Here is the caller. The two omitted `use` lines bind `send` and `take` to the full digests of the chosen contracts.

```ode
extern "C" fn echo(x: u64<0..2>) -> u64
    ensures result == x
    stack(16)
{
    let m: u64 = send.entry(x)
    let y: u64 = take.entry(m)
    return y
}
```

**Yes, for nine pairs on each architecture.** The proofs are conditional. Both calls must eventually reach programs that meet their respective contracts. Each of the other seven pairs has at least one mathematical counterexample. No supplier implementation, stand-in body or observation of supplier behavior entered this work.

## Which pairs work?

Read the intermediate number `m` as two bits. The first is the input. The second is a tag. A sender chooses which inputs to tag. A receiver always reads a clear tag correctly. For a set tag, it gives the right answer for its own set of inputs and the opposite answer for the rest.

For example, sender 1 adds one. On input 0 it sends `01`; on input 1 it sends `10`. Receiver 1 understands the set tag on 0, so both answers are right. Switch to receiver 2 and the first answer becomes 1. The intermediate value is still a perfectly legal argument.

Rows say when the sender sets the tag. Columns say when the receiver understands a set tag. **Yes** means Bob proved the caller under these two contracts on both targets. Other cells give **all the inputs that must go wrong** if the first answer is passed to the second operation and both give the promised results.

| Sender ↓ / receiver → | 0: Neither | 1: Only 0 | 2: Only 1 | 3: Both |
|---|:---:|:---:|:---:|:---:|
| 0: Neither | Yes | Yes | Yes | Yes |
| 1: Only 0 | 0 | Yes | 0 | Yes |
| 2: Only 1 | 1 | 1 | Yes | Yes |
| 3: Both | 0 and 1 | 1 | 0 | Yes |

In short, the sender’s set must be a subset of the receiver’s. The [earlier theorem](results-partners.md) concerned agreements that allowed several answers. The reference sender always clears the tag, and the reference receiver ignores it. Here each [commission](prereg-bit-link.md) specifies one exact expression. [BitClient.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BitClient.lean) connects the two: at each argument the reference answer and the commissioned one together give precisely the choices in the corresponding agreement. Its theorem `contrary` uses the **decoded postconditions** to prove both the range of the intermediate value and the exact pattern of wrong answers. That conclusion does not come from failed proof searches.

## Split the proof, not the program

The automatic prover found seven of the nine proofs on each target. Both remaining pairs used receiver 1, which returns `floor(3 × m / 4) mod 2`. The missing deduction at the return was that the result is at most `x`.

Bob already knows that `x` is 0 or 1. He can tell the prover to consider those two cases **at the return**, after proving `m < 4` once. For sender 1, for instance:

```text
x = 0:  m = 1,  floor(3 × 1 / 4) = 0,  0 mod 2 = 0
x = 1:  m = 2,  floor(3 × 2 / 4) = 1,  1 mod 2 = 1
```

The existing `t split` proof step asks whether `−x ≥ 0`. The local arithmetic routine then proves both inequalities of the return equality in each case. No instruction tests the bit.

The caller’s instructions are identical across **all sixteen** choices on a given target. Only the two import names can differ between the object files. The call offsets below identify instructions. Sizes are in bytes.

| Target and calling convention | Instructions | Code | Object | Calls | Nine proofs together |
|---|---:|---:|---:|---|---:|
| x86-64, SysV AMD64 | 9 | 31 | 1,072 | 4, 15 | 16,526 |
| AArch64, AAPCS64 | 11 | 44 | 1,088 | 8, 20 | 27,612 |

## What can Bob reuse?

**Across receivers:** one range proof per sender suffices. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/bit_client.py) finds four such proofs and reuses them at the second call. It asks for 22 more arithmetic deductions at the returns. The nine certificates per target contain 31 arithmetic groups and two splits. Counting a split with its row as one block gives 33 blocks, 25 of them distinct.

**Across processors:** all the arithmetic decisions carry over, but the proof files do not. The proof rows refer to numbered quantities. On x86-64 the input and two results occupy columns 7, 17 and 33. On AArch64 they occupy 0, 33 and 65. Two quotient and remainder pairs move from 49–52 to 97–100. Relabeling these seven columns in the premise and split rows reproduced the independently found AArch64 proofs byte for byte. All 161 arithmetic combination steps stayed the same. In a separate control we copied each proof to the other target without relabeling. All 18 copies failed at arithmetic.

**Across pairs:** we tried every complete proof against every choice of contracts on its target. Of 288 comparisons, only the 18 original matches passed. All 270 other trials stopped at arithmetic. In particular, using the same sender with receiver 3 gives a good proof for every row, but borrowing that proof never justified a failing pair. This is a result about these certificates, not a general rule that proofs must be unique to a program.

## What remains for Carol?

The [laboratory import mapping](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/contract_first.py) supplies the ordinary lowering passes with two scalar signatures. Each decoded import has a name and contract but no instructions or proof. The only implementation submitted to Lean’s `verdictFrom` is Bob’s. Every ordinary whole-program audit stops at the two external symbols, before either verifier runs.

For each **yes** cell, `BitClient.conditional` applies the existing [soundness result](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Selected.lean). If the caller’s name selects this code and the two imports meet their promises in the same linked model, the caller meets its contract, including the trace requirement. The caller reserves 16 bytes. Neither supplier may use stack space below its own entry pointer. With code at or above 4096, stack top 2048 and return address 3072, our model setup admits precisely 0 and 1. Given those premises, both return the original bit and have the same ordered instruction and address trace at a fixed placement. This does not equate traces across implementations.

Carol still needs the actual programs, the evidence for each and the bindings in the delivery. No complete run, physical link or proof of the file readers follows from the conditional result. This experiment adds no production import path or verifier rule.

<details>
<summary>Frozen files, controls and reproduction</summary>

Two builds on each of two hosts agreed byte for byte. We froze nine canonical contracts, sixteen caller sources, 32 objects, 32 decoded statements and 18 proofs, totaling 109,575 bytes. Only the objects, statements and proofs are needed at receipt. No proof file is attributed to a failing pair.

The caller contract ID is `sfauxklriozjpylx7bpyepyrqqfmtc72sujjmtl4v4zjsf3lju3q`. All nine IDs in [the driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/bit_client.py) are BLAKE3 hashes of canonical text. The following SHA-256 digests instead identify exact files. Each hashes a compact JSON map from relative paths in sorted order to the SHA-256 digests of the file bytes.

```text
x86-64   41 files  666c95a0b40866c39283d7918738c41e0b32a91892998063de34f3fdbe143805
AArch64  41 files  33766422b1e72db5a092a9b67c79fe9aeb8979daa69af2928cd3b06f1ca9c556
All     107 files  75462dd3121897dcd11de6f9273c32dbbf81e7a14cb34a56d7555eb3361e677a
```

The driver checks both relocation fields: `PLT32` at 5 and 16 with addend −4 on x86-64, `CALL26` at 8 and 20 with addend zero on AArch64. All 46 file changes broke the file digests. Six changed object bindings, 36 failed during decoded replay and four CRLF copies gave the same decoded result. Another 26 changes made individual formal arguments fail. All 15 axiom reports used at most the standard axioms. The [earlier one-import caller](results-contract-first.md) still matched its frozen files.

From the repository root, with a fresh `callers` path:

```sh
set -e
(
    cd proof-core
    lake build odeverify odeprove odespec SoundTop
    cargo build --release --locked --manifest-path verify2-rs/Cargo.toml
    for m in Selected ContractFirst Substitution ReductionMeaning HelperDelivery Partners; do
        lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" "../paper/EXPERIMENTS/$m.lean"
    done
)
ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/bit_client.py callers
```

This command reproduces the frozen set. The delivery experiment will use the saved files, not a new build.

</details>
