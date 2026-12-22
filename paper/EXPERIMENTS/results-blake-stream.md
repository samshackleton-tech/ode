# What a zero-byte query can catch

We deliberately broke a streaming BLAKE3 implementation in a way that passes every test consisting of updates followed by a single final query. We made it give the right answer to a query, then reset the session.

Try this instead:

```text
start
feed one byte, 0
ask for 0 bytes
ask for 32 bytes
```

The first answer is empty either way. The second should be the BLAKE3 hash of one byte. The changed implementation gives the hash of the empty string.

[Bob’s agreement](results-blake-client.md) rules this out. It lets a supplier change what it stores when answering a query, but the **same mathematical input** must still be available for the next call. We proved that two very different implementations satisfy that agreement. One retains every input byte. The other needs at most **2,751 bytes of input and chaining values** between calls, even for the largest legal message.

These are Lean programs and proofs against the [one-shot definition in BLAKE3-Servil](https://github.com/servil-software-factory/BLAKE3/tree/737f768755ac4724b78fdbcc0a3682f2d5576ea5/c2sp/BLAKE3). The byte count excludes the counter, starting parameters, bookkeeping and temporary space. It is not a measurement of an allocation.

## How long should Alice keep a full chunk?

BLAKE3 divides the input into chunks of 1,024 bytes. Below the root of the tree each node contributes a 32-byte chaining value. At the root, BLAKE3 needs the inputs to the last compression. It sets the `ROOT` flag and counts output blocks. Returning the ordinary chaining value instead gave a wrong digest at **every** input length in the test vectors.

Our streaming supplier holds back the last chunk. It may be empty only if the entire input is empty. A full chunk stays pending across any number of queries and empty updates. The arrival of another byte makes it an earlier chunk.

Consider the transition from 8,192 bytes to 8,193. Each bracket below stands for one chaining value. The stack is shown oldest first. Chunk numbers in the diagram start at one.

```text
input       earlier chunks                 pending
8,192       [1–4]  [5–6]  [7]              all of chunk 8
8,193       [1–8]                          one byte of chunk 9
```

A query on the first line starts with chunk 8, joins 7 on the left, then 5–6, then 1–4. It uses this root for the output. It keeps the session as it was. When the next byte arrives, the same grouping can instead supply one chaining value for chunks 1–8. The data retained in the stack and pending chunk drop from 1,120 bytes to 33.

## Why those joins give the right tree

The number of earlier chunks tells us the widths on the stack. Seven is `111` in binary: one subtree each of widths four, two and one. Adding chunk 8 combines equal widths and carries until the count is `1000`. No subtree widths or earlier message bytes need to be stored alongside the chaining values.

For a query, start with the last chunk. Join the newest subtree on the left, then the next newest, and so on. The number of leaves in each left subtree is a power of two and at least as large as the number on the right. The [specified split](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeTree.lean) is the unique one with those properties. If the current right part has at most `2^h` leaves, joining a full left part of that width produces at most `2^(h+1)` leaves. That is small enough for the next join, even when some bits of the count are zero.

`Stores.add` proves the carry rule. `Stores.root` proves equality with the one-shot root **as a node**, not just equality of particular output bytes. No assumption about associativity of compression or absence of hash collisions enters the proof.

[BlakeFeed.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeFeed.lean) connects that tree to the bytes. For input length `L > 0`, the number of earlier chunks is `floor((L − 1) / 1024)`. For `L = 0` it is zero. Each earlier chunk has exactly the bytes and absolute chunk index selected by the one-shot definition. Adding a byte preserves those earlier chunks and either extends the pending chunk or starts the next one. Induction over the bytes of an update handles every partition of the message.

## Why 2,751, not 2,752?

A stack of `k` entries represents at least `2^k − 1` earlier chunks. The legal input limit is `2^64 − 1` bytes, so fewer than `2^54` chunks can precede the pending one. The stack therefore holds at most 54 entries.

With all 54 entries present, the count has to be exactly `2^54 − 1`. Only 1,023 more bytes fit. With fewer entries even a full pending chunk cannot make up the difference.

```text
54 × 32 + 1,023 = 2,751 bytes
53 × 32 + 1,024 = 2,720 bytes
```

`Represents.space` proves that the maximum occurs exactly at the largest legal length. `tight` exhibits a mathematical history that attains it. The proof does not allocate or hash a message of that size. This is an exact bound for this algorithm, not a minimum for every streaming algorithm. [Keeping just the last block](results-blake-block.md) brings the peak down to 1,824 bytes.

## What can Bob tell apart?

The other supplier saves a list of fragments. When asked, it assembles them, uses the one-shot definition and retains the single assembled string instead of the list of fragments. Even a query just after initialization changes its representation from an empty list to a list containing the empty string.

`interchangeable` applies the client theorem published before either supplier. Every legal finite plan gives the same result with either implementation, including plans that choose subsequent inputs from earlier replies. The proof allows a choice **before starting a session**. It does not permit switching implementations under live state.

There is a point in BLAKE3 key derivation where a change of supplier *is* justified. The context phase supplies 32 bytes. The material phase starts a **new** session with those bytes interpreted as eight little-endian words. `phases` proves the composition for any two suppliers satisfying their respective agreements. No private state has to pass between them.

## What the controls distinguish

[BlakeTrials.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeTrials.lean) proves that if the last query is also the first, the reset can never change the answer the caller sees. When the caller can continue, there is an exact criterion. Given a correct supplier, the version that resets after each query satisfies the agreement **if and only if**, at every legal output length, the required answer is independent of the input. The zero-byte query at the start of this article gives the distinguishing plan whenever a message and the empty input have different answers.

Here are actual comparisons with the 32-byte hash at the 35 official input lengths. The last column is the smallest length **in this set** that exposed the change. The numbers are observations, not a claim that different trees must always give different hashes.

| Change | Different answers | First length in bytes |
|---|---:|---:|
| Reset after a zero-byte request | 34 | 1 |
| Close a full chunk and leave an extra empty chunk | 11 | 1,024 |
| Use index zero for the last chunk | 18 | 1,025 |
| Reverse the stack at the query | 11 | 3,073 |
| Return the chaining value instead of the root output | 35 | 0 |

Reversing the stack first mattered at 3,073 bytes because that is the first input with two earlier subtrees on the stack. With 3,072 bytes there are two earlier chunks, but they already form **one** subtree.

<details>
<summary>Known answers, proof controls and replay</summary>

The [registration](prereg-blake-stream.md) identifies the exact one-shot sources and the [official test vectors](../../reference/blake3-servil/test_vectors/test_vectors.json). The one-shot definition matched all 105 answers of 131 bytes across `hash`, `keyed_hash` and `derive_key`. We tested both suppliers for each of the first two modes and all four combinations for the two phases of the third.

For each of these eight choices we ran a single session through all 35 lengths, feeding just the extension of the previous message. We asked for 131 bytes, then zero, fed an empty string and asked for 32. Each shorter request starts again at the first output byte; `prefix_bytes` proves that law for the one-shot function. At each length we also tried a fresh session and Bob’s feedback plan. The feedback plan appends the first reply, asks for 65 bytes and compares with the one-shot answer on the extended message. This gave 280 feedback comparisons per host, including updates ending exactly at and just beyond 64 and 1,024 bytes.

For these two suppliers, both hosts agreed on all four compiled modules, 39 axiom reports and 46 rows of test results. Eight reports used no axioms and the rest used only standard axioms. Across the client and delivery, 102 isolated changes broke proof steps and 15 changes to the executable trials stopped at the intended comparisons.

Run from the repository root, with `ref` pointing to the selected BLAKE3-Servil `c2sp/BLAKE3` directory:

```sh
python3 paper/EXPERIMENTS/blake_stream.py "$ref"
```

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/blake_stream.py) verifies the source digests before building in a fresh directory. Its output also includes the last-block supplier and comparisons of the running states. No cryptographic security property, physical storage bound, timing result or correspondence to compiled machine instructions follows from this study. No production verifier or language rule changed.

</details>
