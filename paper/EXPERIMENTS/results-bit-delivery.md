# What a refused proof tells Carol

Bob sends a bit to one supplier, passes the reply to a second and returns the answer. Carol wants the answer to be the original bit. Bob [proved his caller before either supplier existed](results-bit-client.md), on condition that each supplier would meet its contract. Now Carol has all three pieces of machine code and their proofs. She needs neither compiler nor prover.

**Nine pairs work on both architectures.** Both verifiers accepted them with Bob’s original proof sections. In each of the other seven pairs, two individually correct suppliers give at least one wrong answer together. We can rule out **every** replacement proof for the same programs and claim in the model below.

A refusal by itself tells Carol much less. Change one call target in a working pair so that both calls go to the receiver. Both verifiers refuse the old proof. In some of these cases the model still returns both bits correctly.

## A failure on both inputs

The sender sends two bits: the input and a tag. The receiver knows how to read every reply with a clear tag. The [commissions](prereg-bit-link.md) let us choose when the sender sets the tag and when the receiver understands a set tag.

Take sender 3, which always sets the tag, and receiver 0, which always gets a tagged bit wrong. Both meet their own contracts. In binary, the calls give:

```text
input    sender 3    receiver 0
  0         01           1
  1         11           0
```

Both intermediate numbers are legal: the receiver accepts 0 through 3. Replacing either supplier alone with its [reference partner](results-partners.md) fixes both answers. Sender 0 clears the tag. Receiver 3 ignores it.

Here are the actual model returns on **0, then 1**, for every pair. Rows say which inputs the sender tags. Columns say for which inputs the receiver understands a set tag. Bold cells are the pairs for which Carol’s audit reported `shown`. The two targets agree throughout.

| Sender ↓ / receiver → | 0: Neither | 1: Only 0 | 2: Only 1 | 3: Both |
|---|:---:|:---:|:---:|:---:|
| 0: Neither | **0, 1** | **0, 1** | **0, 1** | **0, 1** |
| 1: Only 0 | 1, 1 | **0, 1** | 1, 1 | **0, 1** |
| 2: Only 1 | 0, 0 | 0, 0 | **0, 1** | **0, 1** |
| 3: Both | 1, 0 | 0, 0 | 1, 1 | **0, 1** |

## What makes the proof go through?

Let `S` be the sender’s set and `T` the receiver’s. [BitDelivery.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BitDelivery.lean) establishes three results for these deliveries.

1. **If `S ⊆ T`, the caller works.** `bind` takes a separate verdict for each supplier. It compares the complete decoded functions, including the two call targets, contracts and proof items, and checks which code each name selects. The two suppliers now discharge the premises of [Bob’s conditional proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BitClient.lean) in the same linked program. This establishes `Meets` and `TraceOk` without assuming a verdict on either the two suppliers together or the whole delivery.
2. **If `S ⊈ T`, no proof can rescue this claim.** On each input in `S` but not `T`, the actual instructions in the model return the opposite bit. `excludes` uses one such legal entry and return to disprove `Meets`. Suppose *any* list of functions linked to this same code passed the Lean verifier and included this entry name with exactly Carol’s echo contract. By [verifier soundness](../../proof-core/SoundTop.lean), the selected entry would meet the contract. That contradicts the return. This argument, `possible_meets`, fixes the linked programs and the empty lists of definitions and read-only data. It allows different proof steps, annotations and even a different choice or order of helpers among those programs.
3. **The supplied evidence passes exactly when `S ⊆ T`.** For this separate result, `evidence` also requires the verdict on the two suppliers together, in verification order. The [cut theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Substitution.lean) leaves precisely Bob’s original question. No proof was claimed for a failing pair. As a control we supplied the proof for the same sender with receiver 3. Both engines stopped at the caller’s arithmetic.

The first conclusion is stronger than observing two correct results. `Meets` covers every admitted entry, including permissions, preservation and return. `TraceOk` compares executions as specified by the contract. For the [chosen register and memory setup](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/HelperDelivery.lean), `serves` also establishes that exactly 0 and 1 are legal inputs. Both have executions. Every return gives the original bit, return address 3,072 and stack pointer 2,048. At each fixed placement, the ordered instruction and address trace at zero applies to either input. We do not equate traces across implementations.

## What the refused proof leaves open

We made two copies of each working pair. In one we directed both calls to the receiver. In the other we directed both to the sender. Each change affected just one relocation index. The instruction bytes and proof file stayed the same. Both verifiers refused all 36 changes across the two targets.

Receiver 0 maps 0 to 0 and 1 to 1. So does receiver 2. Calling either twice returned both inputs correctly in the model. That accounts for six of the changed bindings. These observations alone establish neither the full contract nor the existence of a proof. The other 30 bindings each gave a wrong return. A second call to a sender can even exceed its argument bound, so we used the actual instructions, not its promise, to predict those returns.

Only the nine original positive compositions went to each matching processor. All **36 native calls** passed. These were tests of results, not measurements of traces or speed. The proofs concern decoded programs. The two verifiers share a file front end. Its interpretation of the bytes, physical linking and correspondence with a processor remain separate obligations.

<details>
<summary>What Carol received, controls and replay</summary>

Each supplier build used just its own commission, implementation and the ordinary tools. Of eight supplier proofs per target, five need just the 61-byte function header. Omitting that header fails. The [assembler](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/compose_pair.py) takes the target, independently chosen contract IDs and three object/proof pairs. It puts the caller first in memory and last in verification order. After the local contracts, the proof records are exactly the sender’s, the receiver’s and the caller’s, in that order.

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/bit_delivery.py) compares every body and padding byte, symbol and call relocation. It checks that each displacement fits and would reach the expected address. The following ranges cover the nine positive deliveries on each target. Text includes padding. Offsets are in bytes from the caller. Each instruction in the three bodies executes once.

| Target | Sender, receiver offsets | Instructions | Text B | Object B | Proof B |
|---|---:|---:|---:|---:|---:|
| x86-64 | 32, 48 | 15–18 | 55–66 | 1,096–1,112 | 1,767–4,004 |
| AArch64 | 48, 64 | 15–19 | 72–88 | 1,112–1,128 | 2,585–6,076 |

With code starting at 4,096, x86-64 has four eight-byte stack accesses at 2,024 and one at 2,040. AArch64 has two at 2,032. For all 136 model executions, including controls, we compared the ordered events with a separate prediction and checked the exact fetch count. One fewer step never sufficed.

The [isolated audit](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delivery.py) used 15 Python files, two instruction tables and both verifier binaries. In one pass per target, 17 commands gave `shown`, 17 omitted the required proof argument, 26 failed at contract or name binding and 69 reached both engines with evidence they refused.

We recorded which processes the driver started. After 16 supplier builds and 32 assemblies, the receiving step started only 258 audit commands and one Lean replay. We saw no new proof search for Bob’s caller and none at receipt. A control that asked for a fresh supplier proof did register the search. The wider laboratory replay also reads the original caller statements. The separate working directories are not an operating system sandbox.

All seven axiom reports used only the standard axioms. We checked 23 changes to the formal arguments and 58 changes to the objects and proof bundles. All stopped at the intended comparisons. Of 54 further changes to the decoded inputs and proofs, 48 stopped replay and six CRLF copies preserved the report.

Two builds on each host produced identical files. The 96 object and proof files total 138,296 bytes. Using the [caller study’s digest convention](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/bit_client.py), their SHA-256 manifest is `b1bc72328fd75c14945e8364c078422f1d4a2c7fd5b45c243c45313864e68f2d`. The replay log has SHA-256 `6a26972f8bf36bea6ec76b76c0ae64c10f4804f71a9a50ac587c05e7f9cc0535`. These identify the experiment, not the agreement. Carol’s contract ID is `sfauxklriozjpylx7bpyepyrqqfmtc72sujjmtl4v4zjsf3lju3q`.

From the repository root, use the saved `callers` directory from the [first phase](results-bit-client.md) and a fresh `deliveries` path:

```sh
set -e
export ODE_PROOF_CACHE=0
(
    cd proof-core
    lake build odeverify odeprove odespec SoundTop
    cargo build --release --locked --manifest-path verify2-rs/Cargo.toml
    for m in Selected ContractFirst Substitution ReductionMeaning HelperDelivery Partners BitClient; do
        lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" "../paper/EXPERIMENTS/$m.lean"
    done
)
python3 paper/EXPERIMENTS/bit_delivery.py build callers deliveries
```

Then choose the native test for the host, in the same shell. Linux x86-64:

```sh
python3 paper/EXPERIMENTS/bit_delivery.py native callers deliveries x86_64
```

Apple silicon:

```sh
python3 paper/EXPERIMENTS/bit_delivery.py native callers deliveries arm64
```

</details>
