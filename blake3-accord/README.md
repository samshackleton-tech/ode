# BLAKE3 Accord

**For a plain or keyed hash in one call, you can check the machine code from input bytes to the 32-byte digest.** Choose a [contract](kernels/orders/) first: equations specifying the result you want. The native object file (`.o`) carries a proof that its instructions meet that contract. Two verifiers, one in Lean and one in Rust, check the proof without relying on the compiler to have produced the right instructions.

This single-threaded crate uses `no_std` and needs neither an allocator nor runtime crate dependencies. The proof covers the native computation. The Rust state of a streaming `Hasher` is outside it.

Here is the same message in two pieces and in one call:

```rust
use blake3_accord::{convenience::{hash, Hasher}, initialize, Mode};

initialize();
let mut h = Hasher::new(Mode::Plain, None);
h.update(b"a").update(b"bc");
assert_eq!(h.finalize(), hash(b"abc"));
```

After [building the crate](#build-and-inspect), you can inspect it without running it. For example, on x86-64 Linux, run this from `blake3-accord/`:

```sh
python3 -B checks/receipt.py target/release/libblake3_accord.rlib --target x86_64
```

The command reports each contract ID, instruction count and caller duties. Expect `shown by both verifiers`. The `--target` selects the contracts for the machine that will run the code. Use `arm64` for AArch64.

<details>
<summary>Use the same imports as BLAKE3-Servil</summary>

The crate targets the Rust API of `blake3-servil-core` 0.20.0. A Cargo dependency alias lets you try it with the same imports. Here the caller and the Ode checkout are in adjacent directories.

```toml
[dependencies]
blake3-servil-core = { package = "blake3-accord", path = "../ode/blake3-accord" }
```

</details>

## What the proofs cover

### A whole hash

The [plain entry](kernels/digest.ode) supplies the BLAKE3 initial value. The [keyed entry](kernels/domain.ode) uses the caller's 32-byte key at the start of each chunk and each parent. Both number chunks, pad the last block, set the flags and combine the results. Both include the empty message.

Each link in the table opens the caller’s contract (`.ocl`) for one native entry. The corresponding object carries the local functions and a proof of their composition.

| Target | Chunks processed together | Plain | Key and mode supplied |
|---|---|---|---|
| x86-64 with AVX | 1 | [`digest`](kernels/orders/x86_64/h4pjnulk2ahmvfeic2erniurqfgparkuj7ug5mymkhwe7iknnusq.ocl) | [`domain`](kernels/orders/x86_64/e3aj3ydfj5edvyaobphtk2bzppxmgcnq5dau3eirsy4m6qck6pdq.ocl) |
| AArch64 with NEON | 1 | [`digest`](kernels/orders/arm64/daiughpi65ohva33fdlnqarfbcxlaklwamnktwj2luhloiuf6usa.ocl) | [`domain`](kernels/orders/arm64/e3rwcd3g6dpbyd7ijwjthwgqkfcfasgkiqofw5csq2yj72r7snma.ocl) |
| x86-64 with AVX-512 | 4, 8, 16 or 32 | [`digest16`](kernels/orders/x86_64/b4rqx4zeyi7vn3xwg7yd4rvbgfmzyxglpcjzjpncgqo5ao6khiga.ocl) | [`domain16`](kernels/orders/x86_64/heyzky4uy7tfwni52di4weofeekvg5uya56hg2v6hvjdzr6gddwa.ocl) |

The two columns of entries have these argument orders, respectively:

```text
digest(out, input, byte_count)
domain(out, key, input, byte_count, mode)
```

For all six entries the caller supplies 18,432 bytes of stack. Buffers can start at any byte address. The 32-byte destination must be disjoint from each input. The input message and key may overlap. The mode argument must be at most 64.

**Which key and mode?** For `Mode::Keyed` Rust supplies the caller's key and the BLAKE3 flag 16. Key derivation takes two calls. First hash a context string with the BLAKE3 initial value and flag 32. Then use the resulting key and flag 64 to hash the key material. `DeriveKeyWith` takes a prepared context key and needs only the second call. The proof covers each native call. Rust chooses the arguments and passes the first result to the second call.

**Parallel groups.** For 16 KiB, `digest16` compresses the first block of each 1 KiB chunk in parallel, then the second, and so on. It combines neighbors in pairs: 16 → 8 → 4 → 2 → 1. For [32 chunks](kernels/twins.ode), one group holds even-numbered chunks and another holds the odd ones. Chunks 0 and 1 occupy corresponding positions, as do 2 and 3, and so on. That lets the code form all sixteen parents at once. A [separate Lean proof](checks/Schedule.lean) compares the plain hash schedules under explicit assumptions about the smaller equations.

### Other operations and limits

**Short batches.** The six [packed functions](kernels/packed.ode) each read sixteen messages side by side. For each input length (16, 32 or 64 bytes), one function returns 32 bytes per message and the other returns the first 16. The equations pad each message to 64 bytes. The instructions skip additions of padding zeros.

**Chains.** Each 16-byte result becomes the next input, with the counter advanced by one. The [chain step](kernels/chains.ode) processes 32 such chains together. Its [contract](kernels/orders/x86_64/reqg2qebs55qi6ktbj2nwcuktamzbhakcnt5igd4chxkhgb5w74a.ocl) applies the same equation to two groups of sixteen. Each batch or step proof covers compression with the supplied key, counters and flags, and output in message order. Rust groups the inputs, advances the counters, passes results to the next step and handles the tail.

**Compression.** The [one-block](kernels/block.ode) and [parallel](kernels/wide.ode) functions compute all sixteen words of BLAKE3 compression. The parallel code also comes with proofs for the two functions that rearrange the bytes. Rust schedules streaming and extended output. The component proofs do not cover those Rust decisions.

**What the trace reveals.** Keep the input length and buffer addresses fixed. For each whole-hash entry, changing any input or key bytes leaves the sequence of instruction and memory addresses the same. This is a property of the machine model, not a hardware timing measurement.

**Where the proof ends.** The verdict concerns the native code and the chosen equations. The caller still checks that those equations describe the desired hash. Rust dispatch, the foreign call, compiler, linker, loader and processor remain outside the proof. See the [auditor's guide](../docs/ODE-FOR-AUDITORS.md) for the model and shared front end. The [Linux stdin program](../examples/b3stdin/) is a separate example with modeled I/O.

## Build and inspect

Use Python 3, Rust, Lean with Lake and `ar`. From the Ode repository root, build both verifiers and the library. A failed audit stops the build.

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
cd blake3-accord
cargo build --release --locked
```

You can now run the receipt command above. The build includes these implementations. The last column records where the Rust tests have run on a processor.

| Target | Required | Additional path | Tested on hardware |
|---|---|---|---|
| x86-64 Linux | AVX | AVX2, AVX-512F and AVX-512VL together | Yes |
| AArch64 macOS | NEON | — | Yes |
| AArch64 Linux | NEON | — | No |

Call `initialize()` before hashing. It checks the plain and keyed digests of the empty message and the first 64 bytes of plain output. On x86-64 it checks processor and operating system support before choosing instructions. If it selects AVX-512, it compares `digest16` with `digest` on four chunks and checks all six packed functions and the parallel compressor against single-block results. A mismatch aborts the process. These tests are separate from the proofs.

<details>
<summary>Read the contract and verify a whole hash directly</summary>

Here is the AVX-512 case on Linux. Choose the contract independently so the sender cannot substitute a weaker promise. The last command reads the object, not the Ode source.

```sh
order=kernels/orders/x86_64/b4rqx4zeyi7vn3xwg7yd4rvbgfmzyxglpcjzjpncgqo5ao6khiga.ocl
ar p target/release/libblake3_accord.rlib digest16.o > digest16.o
../ode audit digest16.o --contract "$order" --verifier both --show-contract
```

The object contains the canonical contract in `.ode.ocl` and its proof in `.ode.proof`. The proof includes the local functions’ contracts. The audit covers every instruction and each call target. The digest uses the same [compression equations](kernels/block.ode) as the one-block entry; the canonical text includes the definitions it needs.

</details>

<details>
<summary>Why can the parallel plain hash combine chunks in that order?</summary>

For a five-chunk message, BLAKE3 first builds the tree for chunks 0 through 3. It combines that result with chunk 4. Pairing chunk 3 with chunk 4 instead would make a different tree. You cannot assume that combining hash values is associative.

[Schedule.lean](checks/Schedule.lean) proves that the four ways of arranging chunks in vectors build the same trees as the serial split rule. That rule puts the largest power of two of chunks strictly below the chunk count on the left. The proof allows arbitrary block and parent operations. It matches the decoded entry equation `f0` and recursive equation `f1`, then applies the verifier’s soundness theorem to the decoded instructions and proof.

**What the agreement proof assumes.** `Parts` states what the smaller equations must compute for a short message, a chunk, a parent and each parallel group. Given a common interpretation satisfying those assumptions, the theorem `agreement` shows that the serial and parallel results match in all 32 bytes for every legal input. The theorem does not establish those assumptions from an independent BLAKE3 specification.

After building, run the comparison from `blake3-accord/`. Use `--target arm64` for an Arm archive. The [driver](checks/schedule.py) first audits the archive with both verifiers. It then repeats the Lean calculation and tests that changing a split, the cutoff, the stack bound or the evidence stops the comparison.

```sh
python3 -B checks/schedule.py target/release/libblake3_accord.rlib --target x86_64
```

</details>

<details>
<summary>Reuse another contract’s equations by content hash</summary>

Suppose you have chosen the Arm contract for the plain hash. You want exactly its mathematics on x86-64, with an AVX requirement. Here is a complete example using [compose](../lang/ode_compose.py). Run this Python code from `lang/` in the Ode checkout:

```python
from pathlib import Path
from ode_compose import compose

def read(cid):
    return (Path('../blake3-accord/kernels/orders/arm64') / (cid + '.ocl')).read_bytes()

cid = 'daiughpi65ohva33fdlnqarfbcxlaklwamnktwj2luhloiuf6usa'
claim = '''contract (out: &out [u8;32], msg: &[u8]) {
    ensures out == bytes_of(hash(msg))
    needs(avx) stack(18432)
}'''
order = compose(claim, {'hash': (cid, 'f0')}, read)
print(order['contract_id'])
```

`read(cid)` supplies the bytes of the [chosen contract](kernels/orders/arm64/daiughpi65ohva33fdlnqarfbcxlaklwamnktwj2luhloiuf6usa.ocl). `compose` checks the digest and canonical form. The local name `hash` refers to its `spec fn f0`. The new contract includes that function and all the definitions it uses. It does not require an Arm implementation or inherit the original caller’s obligations.

This reference is for writing contracts. The resulting `.ocl` and the copy in the object remain self-contained. Verification needs no lookup. Run [the full set of examples](checks/equations.py) from `blake3-accord/` to reconstruct ten of this library’s contracts from three others and compare every byte. The last example uses the hash of an order reconstructed earlier in the same run:

```sh
python3 -B checks/equations.py
```

</details>

<details>
<summary>Use a supplied archive instead of generating proofs</summary>

Add `--out kernels.a` to the receipt command to save the objects with their proofs. A build for the same target can use that archive. Both verifiers check every object again without searching for new proofs.

```sh
BLAKE3_ACCORD_ARCHIVE="$PWD/kernels.a" cargo build --release --locked
```

On Linux the original ELF objects go into the Rust archive. On Apple Silicon the build resolves calls within each object, places the code in a Mach-O object and keeps the original archive inside it. The receipt compares the entire placed section, including helpers before the entry, with the resolved bytes. Rust tests also compare the linked instructions in memory.

On x86-64 Linux you can add `--linked FILE` to the receipt command for an executable that includes every kernel and retains the symbols. It compares each complete code section at its linked address. This checks placement, not the rest of the executable.

</details>

<details>
<summary>Check compatibility and test the limits of the proofs</summary>

Run the [tests](tests/compat.rs) and compare with the BLAKE3-Servil release pinned in `Cargo.lock`. The comparison libraries are test dependencies only.

```sh
cargo build --release --locked
cargo test --release --locked
python3 -B checks/controls.py target/release/libblake3_accord.rlib
cargo fetch --locked
python3 -B checks/api.py
```

The tests use the official vectors in all three modes. They check 131 bytes of extended output per vector, spanning three 64-byte blocks. They also compare streaming, seeking, batches, subtree coordinates, counters, chains and Merkle paths against the release.

The [controls](checks/controls.py) take one snapshot of the named archive and check each kernel in turn. Changing a constant, a counter load or a lane selector, removing a proof, repeating an object or omitting it must stop the build. Reordering the archive members must work.

The [API comparison](checks/api.py) uses Rust nightly `2026-09-24` for its rustdoc JSON schema. It compares signatures, trait implementations, constants and constructors, including the interfaces used by the multithreaded `blake3-servil` crate. It tests that changing a return width and removing a method each produce a difference. Matching interfaces does not establish equal behavior, speed or platform coverage.

</details>

The interface follows BLAKE3-Servil. Copyright (c) the BLAKE3-Servil contributors and the Ode contributors. See the [MIT terms](../LICENSE-MIT) and [license choices](../README.md#licensing).
