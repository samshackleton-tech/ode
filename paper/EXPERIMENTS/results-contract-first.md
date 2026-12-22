# A finished caller with no supplier yet

Bob has a contract for doubling. Can he finish his part of the work before a supplier writes a single instruction? Here is his whole program, apart from the `use` line that binds `d` to the [first commission](prereg-contract-first.md) by its full digest.

```ode
extern "C" fn quadruple(x: u64<0..4611686018427387904>) -> u64
    ensures result == 4 * x
    stack(16)
{
    let y: u64 = d.entry(x)
    let z: u64 = d.entry(y)
    return z
}
```

**Yes, conditionally.** Bob has compiled these calls and proved what his actual instructions do given the first contract. There is no implementation of that contract in this experiment, not even a stand-in. Bob cannot yet deliver a verified program to Carol.

## What the proof uses

At the largest permissible `x`, the first call returns `2^63 − 2`. That is still a legal argument to the second call. Its result is `2^64 − 4`. The prover needed three arithmetic deductions on each target: bound the second argument, then show both inequalities of the return equality. Four requests including the final reply sufficed. Each file has one `for` header, nine premise rows, six arithmetic steps and three `q` ends, all for the caller.

The sizes below are in bytes. The last column gives the two instruction offsets, not the offsets of their relocation fields.

| Target and ABI | Instructions | Code | Object | Statement | Proof | Calls |
|---|---:|---:|---:|---:|---:|---|
| x86-64, SysV AMD64 | 9 | 31 | 1,016 | 697 | 654 | 4, 15 |
| AArch64, AAPCS64 | 11 | 44 | 1,032 | 667 | 1,024 | 8, 20 |

Both relocations name the full symbol of the first contract. The x86-64 fields at 5 and 16 are `PLT32` with addend −4. The AArch64 fields at 8 and 20 are `CALL26` with addend zero. The supplier symbol has no section. The one function in the object exports the full symbol of the second contract.

[The driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/contract_first.py) maps the import to the scalar signature for this experiment. It uses the ordinary parser, lowering passes, instruction tables, decoder and prover. It supplies no register agreement beyond the C ABI. This is not a new import mode of `ode pack`. In the decoded statement `fn` introduces a name and its contract. The first declaration has no instruction or proof; only its name and contract enter the list of premises. The only implementation passed to `verdictFrom` is Bob's.

[ContractFirst.caller](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ContractFirst.lean) applies the existing [soundness theorem](../../proof-core/SoundTop.lean). In any model world where Bob's name selects his code and the other name selects a program that fits and meets the required contract there, Bob's function runs to return from every admitted entry. It uses the original permissions and leaves the original postcondition, with four times the input in `rax` or `x0`. The test matches both complete decoded contracts to independent Lean definitions, including the target, stack limits and trace policies. The theorem concerns the decoded job, not ELF parsing, contract translation, physical linking or execution. It does not supply the missing program or establish a common trace for a future pair.

## What failed, and why

- The ordinary audit refuses each object at the external symbol. With the raw records alone both whole-program verifiers stop at that dependency. Lean reports no instruction at offset zero; Rust reports no proof section. Neither supplies a conditional verdict. A complete delivery will also need a test for a missing proof on a function that requires no arithmetic steps.
- In the conditional test, removing the premise or changing its name leaves a call with no contract. Giving the import one byte of stack exceeds the caller's budget on both targets.
- Extending the domain by one defeats the arithmetic proof. `boundary` also shows why: at `2^62` the second argument would be `2^63` and no final state could return the mathematical `2^64` in a register. Dropping a premise row, changing a row constant and dropping the last deduction each stop verification.
- Writing the import's return as `2 * a0` instead of `a0 + a0` still passes the deduction. So does letting the caller's trace depend on its input. Neither matches the requested contracts. A successful deduction is not an identity test.

## Freeze and reproduction

Base `d9ad2d2`. Before writing either supplier we froze the SHA-256 digests of the two objects, statements and proofs in `FROZEN` in [contract_first.py](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/contract_first.py). These identify files; the two contract IDs remain BLAKE3 hashes of canonical text. With both verifiers, `odeprove` and `SoundTop` built, run from the repository root:

```sh
ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/contract_first.py NEW_DIRECTORY
```

Two fresh directories matched byte for byte, including all six frozen files. The first exploratory compiler assertion compared the canonicalizer's whole result dictionary with the expected text; comparing its `canonical` field corrected that test. A separate relocation test initially missed the decoder's own exception class. After correcting the harness, changing the target, type, addend or position at each call stopped all sixteen trials at decoding or the call comparison. No verification rule changed. No supplier has yet been tested.
