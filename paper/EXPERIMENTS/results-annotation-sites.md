# Did the prover hear the assertion?

Consider this identity function:

```ode
extern "C" fn same(x: trace u64) -> trace u64
    ensures result == x
    stack(0)
{
    join invariant x == x + 1
    return x
}
```

At `f9be837`, `ode pack` reported `shown` on x86-64 and AArch64. Both verifiers were right about the contract: the function returns `x`. But the author had also asked to establish an impossible equality. A `join` applies when an instruction transfers control to its offset. Entering a function is not such a transfer. Neither verifier had used or proved the equality.

Moving the assertion after a register copy made the search stop on `−1 ≥ 0`. The instruction before the join supplied the missing arrival. That difference identified the cause. The repair adds a **proof obligation, not a machine instruction**.

## Entry and later visits

The [prover](../../proof-core/prove.py) now emits `check 0` for the facts of a place at entry. For a loop it also asks that the measure be nonnegative. The original place still applies to jumps back to offset zero. The example now gives `no proof found` at offset zero. With `x == x`, it gives `shown` and the same object bytes as the version without the assertion.

A separate test starts a countdown at offset zero. It checks the initial value and the back edge. Another loop exits before taking a back edge. A false initial invariant stops both. An entry check establishes a fact at that instruction; it does not add the fact to what the prover may use later. [The doubling example](results-helper-boundary.md) shows when carrying it forward matters.

The producer also checks that annotations have instructions to attach to. Two adjacent high-level places used to cause the compiler to insert a `nop`. They now give a diagnostic naming both source lines. One `join invariant` can state several facts. The compiler uses one parse for the instructions and their annotations, and the same offsets for the object and `--places`.

## A range can disappear in two ways

After storing 1 into `dst[0]`, try this claim, where `wish(k)` gives two copies of `k`:

```ode
join invariant dst[0..1] == wish(7)[0..1]
```

The high-level translator used to take the scalar facts from a join and discard its output range. In a raw `place`, the prover used to finish writing a loop declaration at `decreases`, losing any later range. Now the translator carries the range through name binding and register allocation. The prover reads the whole block before emitting it. In either order the false claim stops at the first byte. Substituting `wish(1)` works with `ensures dst == wish(1)` and a second store of 1.

There is a limit. With stores of 1 and 5, the true prefix `[1 for i in 0..1]` passes at the join but `ensures dst == [1, 5]` still gives `no proof found`. The verifier records the prefix as a range in place of the individual writes. [The literal-list rule](../../proof-core/Core.lean) looks for individual writes. This repair neither drops the prefix nor adds a new verification rule.

## A reference program caught by the change

The first reference run stopped at the [Huffman decoder](tasks/zstd_huffman_literals_reference.ode). Its `load_raw_weights` loop specified two ranges: the full local temporary `ftmp` and the prefix of the output `wbuf`. A place has one field for a range of **caller output**. In each earlier proof the second record replaced the first. On each architecture, removing or changing the first record still gave `shown`. Reversing the two stopped both verifiers: `ftmp` is not a caller output. The helper’s contract and the verifier’s tracking of the stack buffer were doing the work.

The new producer stops on a local buffer in this position or two output ranges. The reference no longer needs either the 256-byte temporary or the loop copying it. In the compressed branch the helper can write directly to the destination:

```ode
lib.fse_weights_fn(&out wbuf, src, tpos, src.len)
```

The proof must now establish that the helper’s result meets the required weights formula at an arbitrary index. All 57 functions still pass both verifiers. The exported contract bytes, stack bound of 10,240 bytes, task and native harness are the same. The table compares the earlier and current decoder. Code includes padding. The stack column is the inferred bound for `load_raw_weights`, not the export.

| Target | Instructions | Code bytes | Proof bytes | Helper stack bytes |
|---|---:|---:|---:|---:|
| x86-64 | 5,328 → 5,303 | 21,070 → 20,958 | 1,335,280 → 1,329,544 | 4,144 → 3,872 |
| AArch64 | 5,070 → 5,044 | 20,672 → 20,576 | 1,354,436 → 1,350,899 | 4,128 → 3,856 |

## Scope and checks

These are **producer** changes. The cache compares the requested declarations as well as replaying the derivation. The producer rejects incomplete blocks, a second loop measure, a range in a `check`, and a label between `place` and its opening brace. The verifier rules and raw evidence readers have not changed. In particular, the readers still take the last range in an old proof. An audit of a delivered pair establishes the machine contract, not correspondence to every annotation of a source file.

Run [the focused tests](../../lang/test_annotation_sites.py) with the ordinary tools built:

```sh
ODE_PROOF_CACHE=0 python3 lang/test_annotation_sites.py -v
```

All 17 tests passed on both hosts. Twenty-two isolated reversals caused 43 intended failures. Both verifiers stopped on each of eight altered certificates. Fourteen earlier object/proof pairs still passed. The complete cache-off suite passed 291 tests and 4,110 subtests, with three platform cases run separately.

All six reference builds passed the dry run with both caches off. Both hosts produced identical objects and proofs. X25519 and frame decoding also matched their earlier files exactly. On each matching processor the native harnesses passed 26, 50 and 56 cases respectively for X25519, frame decoding and Huffman decoding. Those are execution tests, not speed measurements.
