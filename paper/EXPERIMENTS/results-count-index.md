# Two programs that disagree on one word

Bob's [chunk counter](results-count-client.md) accepts every 64-bit message length. The operation it calls takes a byte index. There is one word Bob never asks it about: `2^64 − 1`. Can two implementations satisfy the contract and give different answers there?

Alice supplies this function:

```ode
extern "C" fn locate(i: u64<0..18446744073709551615>) -> u64
    ensures result == i >> 10
    stack(0)
{
    return i >> 10
}
```

Dave supplies the same signature and contract with this body:

```ode
    let n: u64 = i + 1
    let full: u64 = n >> 10
    let edge: u64 = full << 10
    let one: u64 = 1
    let zero: u64 = 0
    let trim: u64 = select(n == edge, one, zero)
    return full - trim
```

Dave counts complete chunks through byte `i`. If this byte ends a chunk, its index is one less than the number of complete chunks. Otherwise it starts or continues the next chunk. For example, indices 1,023 and 1,024 both give `full = 1`. Only the former calls for a subtraction.

Neither program tests for the spare word. To ask what happens there, we stepped the **decoded instructions** in the plain machine model. We did not call either function on a processor outside its contract.

On that word, Dave's first addition wraps to zero. Now `n == edge` and the final subtraction wraps to the largest word. Alice's shift gives a much smaller answer. Here are the model returns at this one input. The 64-byte version uses shifts by six instead of ten. Both architectures gave the same results.

| Bytes per unit | Alice | Dave |
|---:|---:|---:|
| 64 | 288,230,376,151,711,743 | 18,446,744,073,709,551,615 |
| 1,024 | 18,014,398,509,481,983 | 18,446,744,073,709,551,615 |

Those two wrapping instructions violate no promise. The input fails the precondition. The [execution witnesses](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountIndex.lean) come from `EndsP` derivations, separately from the proofs that the functions meet the contract.

## Exactly which promises can they share?

Keep the same scalar interface: one input `i < m`, one word result, zero stack below entry, no buffers or definitions, and an argument kept out of the trace. Ask for an expression `f` that specifies the exact return value. Let `d` be 64 or 1,024.

[CountIndex.frontier](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CountIndex.lean) proves that **both programs supply this service if and only if**

1. `m ≤ 2^64 − 1`, and
2. for every `i < m`, `f` evaluates to `floor(i/d)`.

For sufficiency, [restrict the two existing services](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BitPromise.lean) and change the expression without changing its value. For necessity, within that range either program already determines the answer. Extend the range by one and the two executions above would force the same expression on the same input to have two different values. The argument works even when Alice and Dave target different processors.

This is a result about exact answers. An agreement that allows several results on the final word is a different question. The [caller proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeCount.lean) needs exactly one numerical answer at every earlier index.

## Check the evidence

Each supplier received one index commission, no caller and no other implementation. In each row the code size applies to both widths. The proof sizes are for 64 and 1,024 bytes, respectively.

| Program | Target | Instructions | Code bytes | Proof bytes |
|---|---|---:|---:|---:|
| Direct | x86-64 | 3 | 8 | 61 / 61 |
| Direct | AArch64 | 2 | 8 | 61 / 61 |
| Through the end | x86-64 | 13 | 49 | 1,318 / 1,356 |
| Through the end | AArch64 | 9 | 36 | 2,008 / 2,046 |

Both ordinary verifiers gave `shown` for all eight object and proof pairs. Alice's proof needs just the `for` header. Dave's adds three case tags and six arithmetic groups. Exchanging proofs stopped verification in both directions. The shared contract identifies the promise, not the evidence for a particular body.

Use the same `REF` and tools as in the [caller study](results-count-client.md). Run this from the Ode root with a new directory name:

```sh
ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_index.py "$REF" suppliers
```

Both hosts reproduced the same 16 files, 13,404 bytes. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/count_index.py) pins the pairs, decodes the objects and checks the proofs. The Lean replay compares all four target pairings at each width. In controls, 22 changes to the formal argument stopped the proofs. Of 60 changes at replay, 52 stopped the comparison and eight CRLF conversions preserved the reading.

We have checked the implementations separately. The next step is to bind them to Bob's saved callers and check the compositions.
