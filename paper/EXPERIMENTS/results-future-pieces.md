# The caller need not predict the supplier’s table

Bob’s [two calls to double](results-contract-first.md) mention no table. His proof has already passed, subject to the doubling contract. Suppose Dave supplies an implementation that reads a table. Does Bob have to run the prover again?

**No.** [FuturePieces.later](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FuturePieces.lean) proves this for any list of decoded functions that select no read-only data piece. Their verdict is identical for **every** list of pieces. The equality includes the reason for a refusal. It holds with calls, prior contracts, loop invariants and the extra pass for a named result.

## What a function sees

A piece is a list of bytes and an alignment. A function can select one piece by its index. The [verifier](../../proof-core/Core.lean) uses `Ctx.data` to look up those bytes. With no selection the function sees the empty list.

`replay` gives the more general rule: keep the functions, proofs, definitions and imported contracts fixed. If every function sees the same bytes, changing the list of pieces preserves `verdictFrom`. For example, a function that selects the first piece may keep its proof when a second piece arrives. `append` proves this for any number of additional pieces, provided all the old selections were in bounds. Otherwise appending a piece could fill a previously empty lookup.

This is a sufficient condition. A function that reads one word may not care about the next word in its piece. The theorem compares the entire selected piece. It does not change indices in the instructions or decide whether a particular load needs every byte.

## The conclusion uses the delivered data

`close` takes the supplier’s verdict and the caller’s conditional verdict, each with its own list. For every function on either side, the recipient must show that the actual program supplies the same selected bytes. The proof then applies [the selected-import theorem](results-selected.md). The two lists need not match each other. Both sides must still resolve to their actual programs in one model world.

The resulting guarantees use the **delivered** list. In particular, the caller may now invoke a function that reads the table. The [machine contract](../../proof-core/Contract.lean) requires that the bytes be loaded at the promised alignment, keeps them apart from writes and the return slot, and grants permission to read them. A change of alignment can therefore preserve the verdict while changing which entries are legal. The theorem does not establish that any such entry exists.

## How we checked it

We first tried reducing the two verifier expressions directly. At the top level Lean could not establish equality that way. Instead a short metaprogram in [FuturePieces.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/FuturePieces.lean) follows the definitions used by one verification pass. For each operation it unfolds one definition, rewrites its calls using the lemmas already proved, and checks that the rest is equal by definition. The split at a return needs induction on its counter. The proofs for the two passes and the induction over functions are written out separately.

Lean checked 251 generated lemmas. As a control, the same method proved equality for an observation of the length of `Ctx.data`. Replacing that observation with the length of the **list of pieces** broke the proof. Eleven other changes broke the intended steps, including changing the selected index, losing the import premises, and stating the conclusion with no permission for the new data. The generator is not part of the verifier.

After building `SoundTop`, run from `proof-core`:

```sh
set -e
for m in Selected FuturePieces; do
    lake env lean -R ../paper/EXPERIMENTS -o ".lake/build/lib/lean/$m.olean" "../paper/EXPERIMENTS/$m.lean"
done
```

The five axiom reports used only the standard axioms. Linux and Apple silicon produced identical `FuturePieces.olean` files (SHA-256 `fa4676b2872c5f45af61cccf37c67a36d487531da7c042036975c9958b1b2213`). This is the first result of the [registered study](prereg-future-pieces.md), before building a table supplier. It concerns the Lean verdict on decoded jobs. It does not prove a result about the file readers, the Rust implementation, or a physical loader.
