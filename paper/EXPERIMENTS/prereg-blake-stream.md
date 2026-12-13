# Can I ask for a BLAKE3 result and keep going?

Base `11b2797`. Bob wants to hash a long input in pieces. He may ask for a result in the middle, choose what to feed next from that result, and ask again. Can we give him a complete agreement without prescribing what Alice keeps between calls? Can Alice meet it with bounded retained state, even when a full chunk might be the last one?

This is a study of [Accord](../ACCORD.pdf) in mathematics and Lean, not a change to Ode, a contract format, the machine model or BLAKE3-Servil. No native code, performance, physical memory, timing or cryptographic security claim. Do not assume that compression is injective or that two different histories must have different digests.

## Independent expectation

Use [BLAKE3-Servil’s executable one-shot specification](https://github.com/servil-software-factory/BLAKE3/tree/737f768755ac4724b78fdbcc0a3682f2d5576ea5/c2sp/BLAKE3). Import the selected Lean sources verbatim. Check these SHA-256 digests before use. The last file is already in the [reference material](../../reference/blake3-servil/test_vectors/test_vectors.json) in this repository.

```text
ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65  Blake3.lean
2cd310511a0a1a608c8dabd4ff50ee28ca64d7151e52962a7c076b53e4a36b5b  Theorems.lean
d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b  lean-toolchain
3263a36a59e680d9325e38588c102adae54583235af16854ad2e1ce14a1f0abb  lakefile.toml
b757260a97639430f2aa45a346a6f33f6c733b8b4b5122c5ca8c0d60a5a347d6  lake-manifest.json
dcb91ea8accc77e6d6e632af7cdc1a99a9f3ae78cf648da595c7d064db32f624  test_vectors.json
```

Fix the starting words and mode of one session. The mathematical input starts empty. An update appends a byte string. A query for `n` bytes returns exactly `Blake3.blake3` on the input so far and leaves that mathematical input intact. The concrete state may change. Each cumulative input length and each requested output length must be less than `2^64` bytes. Include length zero. Separate sessions may use different modes. The ordinary hash, keyed hash and both phases of key derivation use the corresponding starting parameters of the selected definition.

## Client first

Before writing any new supplier, publish the agreement and a proof of Bob’s client. Use one relation between a supplier’s state and the mathematical input across initialization, update and query. Alice must exhibit such a relation; Bob must be right for every implementation that supplies one. Aim to prove equivalence with correct observations on all legal finite histories, including queries followed by updates, and substitution for adaptive callers. Exhibit a client that makes a later choice based on an earlier reply. State which lengths are legal without examining the supplier. Do not require the implementation to keep the entire mathematical history or to leave its representation intact after a query.

## Delivery

1. Compare a supplier that keeps the input with one that can discard earlier chunks. For the latter, seek a proof that an online combination of full subtrees gives the exact `Blake3.tree` result. A chaining value for use below the root is not the root output. Use the specification’s own compression, chunk, parent and output definitions. Do not replace the expected tree with the incremental algorithm.
2. Connect byte updates to that tree for arbitrary partitions of the input. Include the empty input and exact multiples of 1,024. Test the prediction that the supplier can keep at most 1,024 pending bytes and 54 earlier chaining values, plus counters and fixed parameters. Distinguish persistent state between calls from auxiliary storage during a call. Prove the bound, and look for a history reaching it. Do not infer a lower bound for all algorithms.
3. Close the client with each supplier. Exercise all 35 official input lengths and all three output fields of 131 bytes. Include empty updates, queries before and after further input, and splits around 64-byte and 1,024-byte boundaries. Compare the actual replies, including after an earlier query, with the independent definition. Check both hosts. Try controls that pass a single final query but fail on continued use, finish a chunk too early, use the wrong chunk index, combine in the wrong order or use a chaining value in place of a root result. Identify which inputs distinguish the changes.

Keep the proof of the specification-level claims, the tests of the executable models and any future machine proof separate. Record any gap rather than change the chosen expectation. No live model trial or new language decision.
