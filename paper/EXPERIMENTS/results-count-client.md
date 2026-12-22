# Count chunks without a 65-bit addition

A BLAKE3 message can have `2^64 − 1` bytes. How many chunks is that? Rounding up gives `2^54`. But add 1,023 in a 64-bit register before dividing by 1,024 and the answer is **zero**.

Bob wants the familiar rounding formula in his contract. He also wants to prove his machine code for every legal length before Alice supplies the operation it calls. Here is his complete chunk counter. The identifier in the first line names a promise, not an implementation.

```ode
use locate = "3hxrzge7hefczw56lcacl7wq3r4j7mnoqdgtgb27kpiupdhkxo7a"

extern "C" fn units(n: u64) -> u64
    ensures result == (if n == 0 { 1 } else { (n + 1023) >> 10 })
    stack(16)
{
    let one: u64 = 1
    let safe: u64 = select(n == 0, one, n)
    let i: u64 = safe - 1
    let q: u64 = locate.entry(i)
    return q + 1
}
```

The addition in the contract has no word limit. The instructions do something else: **find the chunk containing the last byte and add one to its index.** With 1,024 bytes, the last byte is number 1,023, in chunk zero. With 1,025 bytes, the last byte is number 1,024, in chunk one. The empty message has no last byte, but BLAKE3 still needs one chunk. For this count it suffices to ask about byte zero. No byte is read.

The [registration](prereg-blake-count.md) also asks for the number of 64-byte data blocks. Replace 1,023 and 10 in the contract with 63 and 6, and change the imported identifier. Keep the body. On each processor **every instruction byte of the caller stays the same**. The relocation names a different operation.

## The one index Bob never needs

Let `M = 2^64` and let `d` be the unit size. Write `i(n) = max(n, 1) − 1`. Every length `0 ≤ n < M` gives an index less than `M − 1`. Every such index `j` occurs: choose `n = j + 1`.

Suppose an operation can offer a set of answers at each index. Bob needs at least one answer every time he calls, and every answer must work. [BlakeCount.precise](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeCount.lean) proves the exact numerical requirement for this plan:

* At every `j < M − 1`, the set must be exactly `{floor(j/d)}`.
* At `M − 1`, the plan imposes no requirement at all.

Even if the final increment were allowed to wrap, there would be no second possible word answer at a reachable index. Wrapping would give zero, and the count is positive. The theorem concerns this arithmetic plan, not every conceivable way of counting chunks.

[BlakeCount.wrong](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeCount.lean) identifies exactly where adding `d − 1` in a word before dividing would go wrong, even with a correct zero case. These are the final `d − 1` lengths, `M − d < n < M`. The table gives the first failure and the answer required throughout that interval.

| Unit | First failing length | Lengths affected | Required count |
|---|---:|---:|---:|
| 64 bytes | 18,446,744,073,709,551,553 | 63 | 288,230,376,151,711,744 |
| 1,024 bytes | 18,446,744,073,709,550,593 | 1,023 | 18,014,398,509,481,984 |

## What these numbers count

The expectation comes from the [selected one-shot definition](prereg-blake-stream.md), not from either counter. [CountClient.forTree](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountClient.lean) uses the actual return register of a successful chunk service to choose the number of leaves. The tree built with that many leaves gives the specified output for every requested output length. It does not assume that distinct trees have distinct digests.

For the [incremental implementation](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeFeed.lean), suppose the state represents the same input, with `k` earlier chunks and a pending chunk of `p` bytes. `CountClient.forStream` relates returns from the two services, even on different processors. The chunk counter returns `k + 1`. The data block counter returns `16k + Blake3.blockCount(p)`. This includes the empty message and a pending chunk that is full. It excludes tree parents and output blocks. Asking for zero **output** bytes needs zero output blocks.

## Four conditional proofs

The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/count_client.py) reads the equations from the registration and compares the caller's extracted contract with that independent choice. The [laboratory mapping](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/contract_first.py) gives the compiler a C signature and a symbol. It supplies no body. Both targets use the same contract IDs. The index service takes `u64<0..18446744073709551615>` with the upper endpoint excluded, returns a full word, and uses no stack below its entry pointer. Both operations keep their argument out of the trace.

Each row gives the two BLAKE3-256 identifiers for one commission. ELF symbols add `ode_` to the identifier.

| Bytes | Index operation | Count operation |
|---:|---|---|
| 64 | `amrzltswjp2npzrim3a4bvtjamsu2a3i5fvbbxrlids6qiys243q` | `nczo5ed2a5ddnmtbvumpbh7c4ybg6w5mu3ge4oxp4a2osqgiyxdq` |
| 1,024 | `3hxrzge7hefczw56lcacl7wq3r4j7mnoqdgtgb27kpiupdhkxo7a` | `kevlcaqifccouqank7jshn44jgfddrdmaozpvpgem6rvlp7nhlhq` |

Each object is 1,024 bytes. The offsets below are in bytes from the start of the function. The two proof sizes are for blocks and chunks, respectively.

| Target | Instructions | Code bytes | Select | Call | Return | Proof bytes |
|---|---:|---:|---:|---:|---:|---:|
| x86-64 | 13 | 49 | 18 | 29 | 48 | 1,452 / 1,475 |
| AArch64 | 14 | 56 | 20 | 32 | 52 | 2,352 / 2,375 |

The x86-64 call uses a `PLT32` relocation at byte 30 with addend −4. AArch64 uses `CALL26` at byte 32 with addend zero. The conditional move or select does not branch. The *proof* considers cases: zero, positive and an impossible negative word.

Each proof took nine requests to the ordinary prover. Each has five case tags and four arithmetic groups, with 17 premise rows and 13 combination steps in all. We exchanged the decoded deductions among all four callers, keeping each caller's own name and claim. Only the four original pairings passed. All twelve exchanges stopped at arithmetic.

Yet one argument describes all four files. To go from blocks to chunks, change the header and substitute 1,024 for 64, 1,023 for 63, and `M/1024 − 1` for `M/64 − 1`, preserving signs in numerical fields. This changes seven premise rows and four steps. To go from x86-64 to AArch64, move the six coefficient columns numbered `7, 17, 33, 34, 35, 36` to `0, 33, 65, 66, 67, 68`. They name the input, a call result and two quotient/remainder pairs. Count columns from zero after the constant; omit trailing zeros. These substitutions reproduced the independently generated proofs byte for byte in all twelve directions. Lean still checks each conditional proof separately.

## What remains conditional

[CountClient.conditional](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountClient.lean) uses the caller's own verdict, a match between that caller and its code in a linked world, and the [promised entry](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Selected.lean) at the imported name. From those premises it establishes the count service, including its trace obligation. The numerical reading uses Ode's expression semantics. The proof does not infer any behavior from a missing body.

For the [entry states](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/HelperDelivery.lean) used here, every program starts at or above 4,096. The return address is 3,072. The stack pointer starts at 2,040 on x86-64 and 2,048 on AArch64 and ends at 2,048. With the service established, every length that fits in a word admits an execution, every return gives the required count, and all lengths give the same ordered model trace at that placement. This is not a comparison between implementations or a timing claim.

The ordinary object audit stops at the external symbol. Both whole-program verifiers separately stop at the missing supplier proof section. The conditional replay uses Lean, not a new mode of either ordinary audit tool. Changing just the imported permission to let the trace depend on the index stops that replay too. [The diagnostic](results-call-trace.md) explains why permission matters even without knowing what a supplier will do.

## Reproduce the caller files

Use the `c2sp/BLAKE3` directory of BLAKE3-Servil revision `737f768755ac4724b78fdbcc0a3682f2d5576ea5` as `REF`. From the Ode root, with a fresh output directory name:

```sh
(cd proof-core && lake build odeverify odeprove odespec SoundTop &&
    cargo build --release --locked --manifest-path verify2-rs/Cargo.toml)
ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_client.py "$REF" callers
```

Both hosts produced the same 18 files, 15,967 bytes. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/count_client.py) checks `ALL` for these files, including the two sources and four canonical contracts. `FROZEN` covers just the four object, statement and proof triples, 14,900 bytes. Each digest is SHA-256 of the compact JSON map from sorted relative paths to lowercase SHA-256 hex digests. Delivery will use those saved triples without another search for caller proofs.

In controls, 46 changes to the Lean arguments stopped the corresponding proofs. The file digest caught all 48 changes or substitutions of an object. On separate copies, changing the final increment from one to zero also failed conditional replay after decoding the changed instructions. Of 116 changes to statements and proofs, 108 stopped replay. Eight conversions to CRLF preserved the reading but changed the file digest. No changed program ran on a processor.

**No index implementation or supplier evidence was used for this result.** The next test is whether different implementations can complete these exact files and disagree at the spare word. A proof of the counts is not a machine proof of BLAKE3.
