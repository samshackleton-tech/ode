# One deduction, four machine programs

Can a cOder supply a mathematical argument once and use it in different implementations? For a linear bound from the X25519 limb computation, yes. Can a proof of the bound stand in for an implementation, or an arbitrary machine proof stand in for a pure theorem? No. These are the [registered tests](prereg-contract-evidence.md) on the Ode tools at `0f77fdf`. They use no new Ode syntax or proof rules.

## Inspect the proof before the code

Let `B = 2^51`. The inputs are natural numbers `x < B` and `c < 8`. The result must equal `x + c*19` and be strictly less than `B + 133`. Here is the entire argument for the bound. The left column numbers the rows of the certificate, starting from zero.

```text
0   B - 1 - x ≥ 0                   first premise
1   7 - c ≥ 0                       second premise
2   x + 19c - (B + 133) ≥ 0         deny the conclusion
3   B + 132 - x - 19c ≥ 0           0 + 19 × 1
4   -1 ≥ 0                          2 + 3, a contradiction
```

The bound is tight: take `x = B - 1` and `c = 7`. The two deductions are `s 0 1 1 19 1` and `s 2 1 3 1 1` in an ordinary `.proof`. [The Lean experiment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ContractEvidence.lean) proves the mathematical result with `Arithmetic.refutes_sound`, proves the exact expression has that bounded value, and emits the same rows and steps it used. It does this before any object exists.

[The driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/contract_evidence.py) places the two columns at the C ABI argument positions: `rdi, rsi` on x86-64 and `x0, x1` on AArch64. It writes the arithmetic evidence needed by the instructions separately, from the cOder's list of intermediate linear expressions. It does not copy any part of the automatic proof. It then presents each complete certificate to both existing verifiers against this expected contract:

```ode
contract (a0: u64<0..2251799813685248>, a1: u64<0..8>) -> u64<0..2251799813685381> {
    ensures result == a0 + a1 * 19
    stack(0)
}
```

All four objects carry `yrfskvjaji22inzy6dno7pppw46xwgwyjjmyhn67buhidgzoqfsq`. Each row compares the code and the arithmetic steps in a complete certificate. In each row, two different hand derivations and the automatic control gave `shown` in both verifiers. All three had the same step count and byte length for that row. The object bytes were identical across proof choices; the two bodies had different instruction bytes on each target.

| Target | Return expression | Instructions | Code bytes | Arithmetic steps | Proof bytes |
| --- | --- | ---: | ---: | ---: | ---: |
| x86-64 | `x + c * 19` | 9 | 26 | 10 | 646 |
| x86-64 | `x + c + (c << 1) + (c << 4)` | 9 | 26 | 14 | 808 |
| AArch64 | `x + c * 19` | 6 | 24 | 10 | 458 |
| AArch64 | `x + c + (c << 1) + (c << 4)` | 6 | 24 | 14 | 556 |

Why four extra steps? In the first body, the first two additions bound `18*c` and `19*c` using one input. In the second they bound `x+c` and `x+3*c` using both inputs. This costs one more combination for each lower and upper bound. Both bodies finally compute `x+19*c`. Proof steps are not prover queries, processor cycles or elapsed time. This small case shows no size advantage over automation.

## Try to misuse the evidence

- **Wrong computation.** Replacing the last shift by three produces `x+11*c`. The right certificate failed. Even after supplying correct instruction and range evidence for the wrong code, the remaining equality needed `-8*c ≥ 0`, false at `c = 1`.
- **Wrong premises.** Admitting `c = 8` left the instructions the same but invalidated the bound. Both verifiers rejected the old piece. They also rejected an invented stronger premise, a circular proof starting from its own conclusion, a changed multiplier, a missing piece and the mathematical piece alone.
- **Wrong use.** Calling a `spec fn` as executable code failed on both targets. Changing only `stack(0)` to `stack(16)` preserved the deduction but changed the contract ID to `pb5filryw2b4cn3raxkznvq7njhprfgkuuamkzxfmmc65shim27q`. Auditing against the old ID failed. Thus today's complete contract ID is not an identifier for the arithmetic alone.
- **Wrong direction.** In Lean, `project` obtains the scalar result and its bound from `Meets` at a loaded, admissible entry. To conclude this for every mathematical input needs an entry for every such input. `vacuity` exhibits a stack requirement that leaves no room for the return slot. In that model even an impossible scalar promise satisfies `Meets`. This is not an acceptance claim about a particular object.
- **Wrong value or effect.** `useScalar` requires proof that the value in hand equals the specified expression. Existence of one suitable result does not choose between multiple possible results. `separation` gives a true scalar fact, no executable code, and a state with the right return value but an illicit memory change. A cycle of implications does not supply an initial proof.

## Limits and reproduction

The reusable part is a **derivation**, not a new theorem-import mechanism. Each verifier checks every use. The exercise covers exact scalar results and linear bounds. It does not export an effectful contract as a theorem, prove the text reader correct, or measure model productivity. The arithmetic columns and instruction obligations were supplied manually. Bob still checks their membership in his own facts and verifies the decoded instructions.

With both verifiers built, run the following from the repository root. The argument names a new directory. The driver saves the sources, objects and proofs there, including negative controls.

```sh
python3 paper/EXPERIMENTS/contract_evidence.py evidence-run
```

A separate packaging test found that the Python `pack_verified` API ignored `existing_bundle_proof` for a single function and built a fresh proof instead. The comparisons above use `audit_binary` on the supplied file directly; neither verifier accepted the incomplete proof.

*Ode stands for Obvious Deductions Engine.*
