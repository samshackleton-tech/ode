# What crosses a live checksum boundary?

Suppose Alice has processed a million bytes. Bob wants Dave to take over. He can do it in three calls:

1. Ask Alice for the current checksum `x`.
2. Start a fresh session with Dave.
3. Feed Dave the single byte `x`.

Dave is now in a state he could have reached himself. His checksum is `0 XOR x`, namely `x`. The old input log and both storage layouts play no part. [Transfer.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Transfer.lean) proves this for any two correct suppliers in the [deterministic checksum model](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorClient.lean). It also gives a limit: **if Dave learns about the past only through a message, at least 256 distinct messages must be possible.**

To see why, start 256 sessions and enter a different single byte in each. If two send the same message, Dave starts the continuation in the same state and must give the same first answer in both. But the two answers must differ. `distinct` proves the injection; `capacity` counts it. A byte meets this bound. The bound concerns possibilities, not the length of every transmission. It does not apply if Dave can also read Alice’s storage.

## One handover or a link in a chain?

A handover can be proved right in isolation and still require care when combined with another. The key question is which states its proof covers. For a correct supplier, consider these tests of whether state `s` represents checksum `x`:

- **Reached.** Some input history starting at initialization reaches `s` with checksum `x`.
- **Future.** For every further list of bytes, starting at `s` gives the answer expected starting at `x`.
- **Now.** Asking at `s` returns `x`.

Each test implies the next. The empty list is one of the possible futures. By `extremes`, every valid representation relation includes all the reached pairs and includes only pairs that pass the future test. Both extremes are themselves valid relations: the history argument gives the first, and prepending one more input to an arbitrary future gives the second.

The table gives **necessary and sufficient** conditions on a transfer function. In both rows the output must represent the *same* `x` as the input.

| Intended use | Inputs it must handle | Outputs it must produce |
|---|---|---|
| One handover between ordinary calls (`Once`) | Reached | Future |
| Between any two independently correct single handovers (`Between`) | Future | Reached |

`Once` requires the right answer for every input prefix before the move and every suffix after it. Fixing a prefix gives exactly the first row. `once_some` proves that this amounts to preserving **some** pair of valid representation relations. `Once.adaptive` preserves the sequence of replies even if the next input depends on the last reply.

For the second row, the earlier handover may deliver any state that passes the future test. The later one need handle only states reached by ordinary use. So the middle handover works if it takes the former into the latter. `between_all` gives a second reading: it must preserve **every independent choice** of valid relations at its two ends. `Between.chain` shows that two moves meeting the stronger condition also meet it in sequence.

Why is so much necessary? `between_iff` tests the middle move with two kinds of neighbors:

- An earlier move can replace any state answering `x` with a particular state that gives correct future answers from `x`. Leave other states alone. This move works after every ordinary prefix, including the one-byte input `x`.
- A later move can leave every reached state alone but give a wrong answer at a particular state that no ordinary history reaches. Its own single-handover promise places no demand there.

The quantifier here covers arbitrary mathematical transfer functions, including ones whose authors know the layouts. The necessity proof uses classical reasoning about equality of storage states. It is not an algorithm for discovering a conversion. Nor is the stronger condition required for a particular chain proved together. The three calls above meet it directly: `relay_safe` does not use classical choice.

If *both entire state spaces* are exactly one byte, [every state is reachable](results-xor-client.md#the-surprising-consequence-of-a-single-byte). In that special case `bytes` says the same test settles both rows: check that the first query agrees for **every** possible byte at the switch. The size of a declared memory cell alone does not establish this premise.

## Freeze and scope

[The plan](prereg-live-transfer.md) separates the generic proof from concrete tests with earlier suppliers. The proof is mathematical. It assumes exclusive use, total deterministic operations and queries with no effects. It makes no claim about dispatch, memory access, loading or the ability to restore any other service from a query.

Build [the checksum client](results-xor-client.md#freeze) first. Then in `proof-core/`:

```sh
lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/Transfer.olean \
    ../paper/EXPERIMENTS/Transfer.lean
```

Both hosts produced SHA-256 `3a847c89ee933b8a2503ff2406317e2b84de4b4bac5e79f36009d99bafdb7194` for the source and `f6900947b87fa940b1aca3cc213da8151b534e39878bf9fa0ff047e977bf33e6` for the compiled module. All 14 axiom reports use only standard axioms. Ten edits broke the intended proofs, including forgetting the prefix, always feeding zero and raising the lower bound to 257. The first proof of the later-neighbor argument substituted the query expression rather than zero for `x`. Rewriting with the specific equality settled the case without a change to proof budgets.
