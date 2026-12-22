# A BLAKE3 client that feeds back the answer

Bob has a message `x`. He wants its first `k` bytes of BLAKE3 output, then the first `n` bytes of BLAKE3 output on the message **with that first answer appended**. He would like to read the message only once.

```text
start a session
feed x
y = ask for k bytes
feed y
z = ask for n bytes
return (y, z)
```

Can he prove this client before Alice has written a streaming implementation? Yes. He needs to know not just what `ask` returns, but **what he can do after it returns**. He need not know whether Alice keeps the message, saves a tree of partial results or changes the representation when he asks.

[BlakeClient.lean](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeClient.lean) proves the client in a model of calls, not machine instructions. It also gives a simpler way to prove the agreement. A proof about the last answer in every fixed schedule suffices even for callers that choose their next operation from a previous answer.

## The agreement

Fix the starting words and mode for a session. Write `H(x, n)` for `Blake3.blake3` in the [selected one-shot definition](https://github.com/servil-software-factory/BLAKE3/tree/737f768755ac4724b78fdbcc0a3682f2d5576ea5/c2sp/BLAKE3), with that choice of parameters. The mathematical state is the string of bytes supplied so far.

* **Start** with the empty string.
* **Feed** a string `b` to append it to the mathematical state. The cumulative length must be less than `2^64` bytes.
* **Ask** for `n` bytes, with `0 ≤ n < 2^64`. Return `H(x, n)` and keep the mathematical state `x`.

Each request begins at the start of the output for the current input. A query neither consumes the session nor advances an output cursor. It may return a *different concrete state*. All subsequent operations use the state the last call supplied.

Alice can choose any relation `R` between her states and byte strings. She must show that her initial state represents the empty string; each legal feed takes related states to related states; and a query returns the required bytes and leaves a state related to the same string. **One relation must do all three jobs.** She need not assign a meaning to every possible storage pattern. Bob proves his conclusion for every implementation that supplies such a relation.

## The exact limits on Bob’s client

For the plan above the replies must be

```text
y = H(x, k)
z = H(x ++ y, n)
```

Here `++` concatenates byte strings. For nonnegative lengths, the plan is legal exactly when

```text
length(x) + k < 2^64   and   n < 2^64.
```

Why count `k` but not `n` against the input limit? Bob feeds back `y`. He returns `z` without feeding it back. The agreement imposes no further bound on the sum of the two output lengths.

We need a fact about the one-shot function to prove that budget. Theorems `size` and `length` show that asking for `k` bytes really gives `k` bytes. Each output block has sixteen 32-bit words. Encoding the words gives 64 bytes per block. The definition generates enough blocks by rounding up, then takes exactly the requested bytes. The proof includes zero. Theorems `room` and `client` give the limits and both replies. These are mathematical lengths, not a claim that a particular machine can allocate the largest buffer.

## Why fixed schedules suffice

Consider a schedule chosen in advance. It can include any number of feeds and queries. Throw away every reply except the last. Suppose Alice proves the last reply correct for **all** such legal schedules. Can Bob now branch on the first reply?

Yes. Here is how to recover a common relation `R` from that hypothesis alone. Relate a concrete state to a string if every legal fixed continuation from that state gives the prescribed last reply for that string.

1. The initial state qualifies by hypothesis.
2. Put one feed in front of any continuation. The state after the feed must qualify for the longer string.
3. End with a single query. Its reply must be right. Now put that same query in front of any continuation and ignore its reply. The state it leaves must still qualify for the original string.

The last step explains the difference between **ignoring an answer and omitting the call**. A test that only ever asks once, at the end, says nothing about the state after the call.

Now take a plan whose next operation depends on a reply. The query law guarantees the reply Bob expected, so execution follows exactly the branch he proved legal. The same relation applies there. Induction on the plan gives the expected result. In particular `substitute` shows that Bob gets the same result from any two complete implementations, even with different types of state. This is replacement before the session starts, not migration of live state.

The equivalences `fixed_iff` and `adaptive_iff` concern all legal finite plans in this interface. They do not equate a finite test suite with a proof. The plans have exclusive use of one session. They see replies, not addresses, timing or representation.

## Frozen before supply

The [registration](prereg-blake-stream.md) fixes the reference files and the delivery questions. The client source has SHA-256 `21cf8963f1fd075c558d78e1b83fe41e1fad01926795aa87979f4743315fd7ba`. The two hosts produced identical compiled client modules. The seven general results use no axioms. The four BLAKE3 results use only standard axioms. Each of 27 separate changes broke a proof step. Altering any of the six selected inputs or the registration stopped the [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/blake_stream.py) before a build.

From the Ode repository root, with `ref` pointing to the selected BLAKE3-Servil `c2sp/BLAKE3` directory:

```sh
python3 paper/EXPERIMENTS/blake_stream.py "$ref"
```

No streaming supplier has been written for this experiment yet. The next question is whether Alice can discard earlier input and still meet the agreement, particularly when a query falls exactly at a chunk boundary.
