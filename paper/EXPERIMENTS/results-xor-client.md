# The checksum client, before its suppliers

A caller needs the XOR of the bytes entered so far. May its agreement say just that, or must it also say how the stored state represents the answer?

**For this experiment the agreement can say just that.** In [XorClient.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorClient.lean), `Correct` asks that the query after every finite input list return its XOR, starting at zero. There is no mention of an encoding, a representation predicate or even the number of storage states. [The registration](prereg-accord-xor.md) fixes three total, deterministic operations, a query that leaves the state alone, and exclusive use of the state.

## A proof technique need not be part of the agreement

One direction of `history_iff` is induction. Start the checksum and its stored representation together. Each update preserves a relation `R` between them. The query gives the mathematical value stated by `R`.

For the other direction, suppose the history law holds. Relate a storage state `s` to a byte `x` when **some input list** reaches `s` and has XOR `x`. The empty list proves initialization. Appending a byte proves preservation. The history law proves the query. `sandwich` says that every valid representation relation must include these reachable pairs, and that every pair it includes must agree with the query.

Thus the caller can recover local reasoning without receiving the supplier’s invariant. The proof uses one relation for all the operations, not three separate existence claims. It does not compute a representation or search the histories.

## A client that asks questions

`client` asks for the current answer and then feeds another byte chosen from that answer and the remaining step count. `related` proves equality of the entire sequence of answers from any two states representing the same checksum. `substitute` starts two such sessions from scratch. It quantifies over both suppliers, every choice function and every finite step count. The storage sets can differ. This is a proof about this class of clients, not arbitrary programs that inspect storage.

## The surprising consequence of a single byte

Now restrict storage itself to one byte. Let `encode(x)` be the state after entering `x` once. If all singleton answers are correct, querying `encode(x)` gives `x`. Hence the 256 different inputs already reach 256 distinct states. There is no room for another state. Even an arbitrary byte `s` is `encode(query(s))`.

That makes two-byte answers especially powerful. The answer after `x, b` tells us what happens on updating `encode(x)` with `b`. Since every state has this form, the two-byte law covers every possible update. The empty input gives the starting answer. Induction does the rest.

`tight` proves that correctness on the 65,793 lists of lengths zero, one and two is equivalent to correctness on *all* finite lists. This is a theorem about the specified state space, not an inference from samples. `unique` proves a second consequence: every valid relation on these states is exactly the graph of the query. These arguments depend on the absence of any additional state. The next test gives the supplier one spare bit.

## Freeze

The client file has SHA-256 `339ec3b1944ad4cdb518289e9f00aab9937548499cc51f9c54ea36a19c0fb038`. Before implementing any supplier, build it with the repository’s Lean toolchain. From `proof-core/`:

```sh
mkdir -p .lake/build/lib/lean
lake env lean -R ../paper/EXPERIMENTS -o .lake/build/lib/lean/XorClient.olean \
    -c XorClient.c ../paper/EXPERIMENTS/XorClient.lean
lake env leanc -c XorClient.c -o XorClient.o
```

On Linux x86-64 and Apple silicon, Lean 4.34.1 produced the same module and C file. Their SHA-256 digests were `4738413ef4cb98a009910888ee731e50cf887b3b4543ae6f6552cb6f3044af07` and `696ecdf06ef2eb44b1720297ad28c8b005360bebddfd8e7048e9ce78a66b395a`. The native object digests differed, as expected. All 14 axiom reports use only standard axioms. Eight changes to premises or conclusions stopped the intended proofs. This checks the mathematics; it does not prove the Lean compiler or the generated instructions correct.
