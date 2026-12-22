# A proof can be ready before the memory is

Put the bytes `[4, 5, 6]` at 512 and `[v, 7]` at 514. Can both files be loaded? Exactly when `v = 6`. A loader that just takes the last write would lose one promise.

Bob’s [frozen client](results-contract-first.md) has no such pieces of its own. We replayed its conditional proof on x86-64 and AArch64 **before building the new supplier**. It holds for every future list of pieces by [the verdict theorem](results-future-pieces.md). We can now say exactly when the eventual data allow the client to start, and what follows if the supplier passes.

## What the loader owes

Fix the base address of each read-only piece. [PieceLayout](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/PieceLayout.lean) proves that a memory satisfying `Loaded` exists **if and only if** all three conditions hold:

* Each piece has `base + length < 2^64` and `base % alignment == 0`. The end bound is strict, just as in [the model](../../proof-core/Contract.lean).
* Each requested byte has a value between 0 and 255 inclusive.
* All demands at the same address agree.

`Layout.required` derives every requested byte from any satisfying memory. In the other direction `install` constructs one, keeping every other byte as it was. `fits_iff` proves the finite test equivalent to those conditions. It compares each demand with the first at the same address. `overlap` proves the answer for the opening example for every natural `v`; trying all 256 byte values gave only 6.

## What the caller owes

Bob asks for quadrupling by two calls to double. Fix a program world with code at or above 4,096 and a caller whose instructions fit in the address space. Use the original placement: stack top 2,048, return PC 3,072, empty initial trace. The tables must also miss the caller’s frame and return slot. These are the exact reserved intervals, with the right endpoint excluded.

| Target | Frame | Return slot | Legal positions for one byte among 2,016 through 2,056 |
|---|---|---|---:|
| x86-64 | [2024, 2040) | [2040, 2048) | 17 of 41 |
| AArch64 | [2032, 2048) | Link register | 25 of 41 |

[Prepared.exact_domain](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Prepared.lean) gives an equivalence for arbitrary lists and positions. An entry state exists exactly when the pieces fit, miss those intervals and `0 ≤ x < 2^62`. If two pieces demand different bytes at the same address, a conditional proof could hold for lack of any entry. The placement test would fail. `permission` proves that each table byte can be read but not written. Dropping the data list would remove that read permission.

## What the supplier must establish

`before` uses the original conditional verdict, not a new search. We checked the six frozen file digests. For each target we checked both call relocations, reconstructed the full statement from the original code and contracts, and replayed the three arithmetic deductions. The caller selects no piece. Its sole import still requires doubling below `2^63` with zero stack bytes.

Given a supplier verdict, lookup of that import with the original contract, and binding of both parties in the same world, `close` establishes `Meets` and `TraceOk` with the delivered pieces. Then `service_iff` equates the placement test with all of the following together:

1. An entry exists for `x` if and only if `0 ≤ x < 2^62`.
2. Every such entry has a returning execution. Scratch registers and other memory need only meet the stated conditions.
3. Every execution from those entries returns `4 × x` with return PC 3,072 and stack pointer 2,048. All have one ordered trace for that placement.

`shared` identifies that trace from any run on zero. It does not equate traces across placements or suppliers.

## A limit of the model

Place one zero byte at the caller’s own start, 4,096. `overlap_code` proves there is a legal model entry on input zero and that memory there must contain zero. Yet the first code byte is `48` on x86-64 and `ff` on AArch64, in hexadecimal. **One physical byte cannot be both.** The model fetches decoded instructions from `Program.code` and reads data from `State.mem`. It protects both from writes; it does not require the two images to agree. Checking the physical placement remains a separate obligation.

## Replay

With `SoundTop` and `odeverify` built, compile the imports from the repository root and give the [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/piece_preparation.py) the saved `callers` directory from the first experiment:

```sh
set -e
(
    cd proof-core
    for m in Selected ContractFirst Substitution ReductionMeaning HelperDelivery FuturePieces PieceLayout Prepared; do
        lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" "../paper/EXPERIMENTS/$m.lean"
    done
)
ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/piece_preparation.py callers
```

Both hosts agreed on the compiled modules and replay output. All 22 axiom reports for the two new modules used only standard axioms. Twenty-three separate proof changes broke the intended steps. Of 22 file changes, all broke the digest comparison. For 18 changes to statements or proofs Lean also stopped the replay. Two CRLF copies decoded the same way. Two changes to objects were file controls only. No supplier, physical load or native execution forms part of this stage of the [registered study](prereg-future-pieces.md).
