# BLAKE3 Accord

**BLAKE3 Accord is a single-threaded Rust hash library. Its native object files carry their own proofs.** Choose a [contract](kernels/orders/): an `.ocl` file with equations for the result you want. [Ode](../README.md) packages the instructions and a proof that they meet that contract in one object file. Two verifiers, one in Lean and one in Rust, check the proof independently of the compiler. They share a decoder. The result concerns the native functions, not the surrounding Rust code.

The [sample client](examples/derive.rs) derives a key from a context string and an empty message:

```rust
initialize();
let hash = hash_with(Mode::DeriveKey(context), b"");
```

Did the machine code pass the right key from one hash to the next? In the [AVX-512 contract](kernels/orders/x86_64/4zp57tzstzxsqaqs3h4g6hrpa6pir65jyjvoillvexuva5rbumva.ocl), `f1` computes a hash. The first call hashes the context `a0` with initial value `v0` and flag 32. The second uses all 32 bytes of the resulting key `v1` to hash the material `a1` with flag 64.

```text
let v1 = f1(bytes_of(v0), a0, 32)
f1(bytes_of(v1), a1, 64)
```

On x86-64 Linux the linked program can carry the proofs. After [building the crate](#build-and-inspect), run these commands from `blake3-accord/`:

```sh
rustc --edition 2024 examples/derive.rs -o derive \
    --extern blake3_accord=target/release/libblake3_accord.rlib
python3 -B checks/receipt.py derive --target x86_64
```

The second command reads the program and your chosen contracts. It replays the proofs and compares the code at the linked addresses without running the program.

To inspect a library, give the same command a Rust archive. Use `--target arm64` for AArch64. The report lists contract IDs, instruction counts and requirements such as stack space. Look for `shown by both verifiers`.

```sh
python3 -B checks/receipt.py target/release/libblake3_accord.rlib --target x86_64
```

The crate uses `no_std`. It needs neither an allocator nor runtime crate dependencies.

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

**Do the equations describe BLAKE3?** For all three plain hash entries, you can check all 32 output bytes against the same [mathematical definition](checks/AccordBlake.lean). The proof applies to every legal input length through 2⁶⁴ − 1 bytes in the machine model. It covers the seven rounds, padding, counters, tree shape and byte order, including the parallel computation.

```sh
python3 -B checks/schedule.py target/release/libblake3_accord.rlib \
    --target x86_64 --vectors
```

Use `--target arm64` for an Arm archive. On x86-64 Linux you can supply a linked program with symbols in place of the archive. Look for `plain hash matches` beside each processor path.

Each link in the table opens one entry’s contract. All entries have proofs against their own contracts. The additional proof against the mathematical definition covers the three entries in the **Plain** column.

| Target | Chunks in a group | Plain | Key and mode | Derivation |
|---|---|---|---|---|
| x86-64 with AVX | 1 | [`digest`](kernels/orders/x86_64/h4pjnulk2ahmvfeic2erniurqfgparkuj7ug5mymkhwe7iknnusq.ocl) | [`domain`](kernels/orders/x86_64/e3aj3ydfj5edvyaobphtk2bzppxmgcnq5dau3eirsy4m6qck6pdq.ocl) | [`derive`](kernels/orders/x86_64/mox4epydv43qudwyxbpz4be7sxiel2j4ousu62wtqz5embbf47gq.ocl) |
| AArch64 with NEON | 1 | [`digest`](kernels/orders/arm64/daiughpi65ohva33fdlnqarfbcxlaklwamnktwj2luhloiuf6usa.ocl) | [`domain`](kernels/orders/arm64/e3rwcd3g6dpbyd7ijwjthwgqkfcfasgkiqofw5csq2yj72r7snma.ocl) | [`derive`](kernels/orders/arm64/fyirdeayqyx6y6kkjaxy57sg26bfniuphbkiljwocal4gcsigtha.ocl) |
| x86-64 with AVX-512 | 4, 8, 16 or 32 | [`digest16`](kernels/orders/x86_64/b4rqx4zeyi7vn3xwg7yd4rvbgfmzyxglpcjzjpncgqo5ao6khiga.ocl) | [`domain16`](kernels/orders/x86_64/heyzky4uy7tfwni52di4weofeekvg5uya56hg2v6hvjdzr6gddwa.ocl) | [`derive16`](kernels/orders/x86_64/4zp57tzstzxsqaqs3h4g6hrpa6pir65jyjvoillvexuva5rbumva.ocl) |

The plain hash (`digest`), keyed hash (`domain`) and key derivation (`derive`) take these arguments in order:

```text
digest(out, input, byte_count)
domain(out, key, input, byte_count, mode)
derive(out, context, context_bytes, material, material_bytes)
```

Buffers can start at any byte address. The 32-byte destination must be disjoint from each input. Inputs may overlap each other. The caller provides 18,432 bytes of stack for a digest or domain call and 18,688 for derivation. The domain contract accepts a number from 0 through 64 and adds it to each block’s flags. BLAKE3 uses 0 for plain hashing, 16 for keyed hashing and 32 and 64 for key derivation.

### Which key and mode?

For `Mode::Keyed` Rust supplies the caller's key and flag 16. For `Mode::DeriveKey` the [combined entry](kernels/derive.ode) serves `convenience::hash_with` as in the example above. The proof covers both trees and all 32 bytes passed between them.

For `DeriveKeyWith` the caller supplies a prepared context key, so only the second hash is needed. A streaming or batch caller can also prepare the key once.

### Parallel groups

Different chunks can advance independently. The `16` in `digest16` is the number of 32-bit lanes in a vector. The AVX-512 entries group 4, 8, 16 or 32 chunks at a time. For 16 KiB, `digest16` compresses the first block of each 1 KiB chunk in parallel, then the second, and so on. It combines neighbors in pairs: 16 → 8 → 4 → 2 → 1. For [32 chunks](kernels/twins.ode), one group holds even-numbered chunks and another holds the odd ones. Chunks 0 and 1 occupy corresponding positions, as do 2 and 3, and so on. That lets the code form all sixteen parents at once. The [proof of the tree order](checks/Schedule.lean) works for any parent operation. In particular, it never assumes that combining hashes is associative.

### Batches, chains and compression

**Short batches.** When `hash_many` has several messages of the same length, the [packed functions](kernels/packed.ode) can take sixteen messages at a time. Each message occupies 16, 32 or 64 bytes. The equations pad each message to 64 bytes. The instructions skip additions of padding zeros.

For [32-byte messages](kernels/pairs.ode) and [64-byte messages](kernels/blocks.ode), paired functions take two groups of sixteen together. Each [full result](kernels/orders/x86_64/c3dixb7rpgmrgmawgykiziapvimiymtnligb5xybqgf67glnkwra.ocl) has 32 bytes. The [short result](kernels/orders/x86_64/6slclyjmkz37uxdphxxsrowvnqke2vj342f7w3ki7ypf37x6g7ia.ocl) keeps the first 16 bytes per message. Its proof covers the call to the full computation and the selection of bytes.

**One chunk per message.** The [batch function](kernels/rows.ode) hashes 32 separate 1 KiB messages in parallel. Every chunk has counter zero, every last block has the root flag and there are no parents. The [contract](kernels/orders/x86_64/3566wernaazozkppmncm6uaye3ltttvipostemtp5urtngpzg7ha.ocl) specifies all 32 digests in input order.

**Chains.** Each 16-byte result becomes the next input, with the counter advanced by one. The [chain step](kernels/chains.ode) processes 32 such chains together. Its [contract](kernels/orders/x86_64/reqg2qebs55qi6ktbj2nwcuktamzbhakcnt5igd4chxkhgb5w74a.ocl) applies the same equation to two groups of sixteen. Each batch or step proof covers compression with the supplied key, counters and flags, and output in message order. Rust groups the inputs, advances the counters, passes results to the next step and handles the tail.

**Compression.** The [one-block](kernels/block.ode) and [parallel](kernels/wide.ode) functions compute all sixteen words of BLAKE3 compression. The parallel code also comes with proofs for the two functions that rearrange the bytes. Rust schedules streaming and extended output.

### Where the proof ends

Keep the input lengths and buffer addresses fixed. For each whole-hash entry, changing any input or key bytes leaves the sequence of instruction and memory addresses the same. This is a property of the machine model, not a hardware timing measurement.

The caller chooses which equations describe the desired hash. The proofs concern the decoded native code. Rust dispatch, the foreign call, compiler, linker, loader and processor remain outside the proof. See the [auditor's guide](../docs/ODE-FOR-AUDITORS.md) for the model and shared front end. The [Linux stdin program](../examples/b3stdin/) is a separate example with modeled I/O.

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

Call `initialize()` before hashing. It checks the plain, keyed and derived answers for the empty message and the first 64 bytes of plain output. On x86-64 it checks processor and operating system support before choosing instructions. For AVX-512 it also compares the parallel functions with the baseline. A mismatch aborts the process. These tests are separate from the proofs.

<details>
<summary>Extract the object for one contract and verify it directly</summary>

Select an object by its contract ID, regardless of where it sits in the archive. Here is the AVX-512 derivation in the sample client above. The last command reads the object, not the Ode source.

```sh
id=4zp57tzstzxsqaqs3h4g6hrpa6pir65jyjvoillvexuva5rbumva
python3 -B checks/receipt.py derive --target x86_64 \
    --object "$id" --out derive16.o
../ode audit derive16.o --contract "kernels/orders/x86_64/$id.ocl" \
    --verifier both --show-contract
```

The object contains the canonical contract in `.ode.ocl` and its proof in `.ode.proof`. The proof includes the local functions’ contracts. The audit covers every instruction and each call target. The derivation uses the same [compression equations](kernels/block.ode) as the one-block entry. The canonical text includes all the definitions it needs.

</details>

<details>
<summary>Check the plain hash against the mathematical definition</summary>

For example, a five-chunk message must split after the fourth chunk. Changing the split changes the tree. An equally important choice comes at 64 bytes: the last block gets an end flag even when it is full.

The [driver](checks/schedule.py) in [A whole hash](#a-whole-hash) first checks the delivery with both verifiers. Then [Lean](checks/Replay.lean) reads the same decoded definitions, instructions and proof. It applies the verifier’s soundness theorem and checks the connection to the mathematical definition. As controls, the driver changes one item at a time, such as a rotation, a counter word or the tree split. Each change must stop the comparison.

**Start at the result.** In [AccordPlain.lean](checks/AccordPlain.lean), `Computes` says that the native entry writes the 32 bytes of `AccordBlake.digest`. The theorem `computes` proves this for both `digest` and `digest16`. It uses the tree proof together with proofs of the smaller equations:

- [Compression](checks/AccordCompression.lean) connects the decoded rounds and word operations to the mathematical definition. [Chunk processing](checks/AccordSerial.lean) handles the last block, including the empty input.
- [The parallel equations](checks/AccordLayout.lean) specify the layout. [The lane proof](checks/AccordLanes.lean) follows one message through compression and one pair of children into a parent.
- [Groups of 4, 8 and 16](checks/AccordGroups.lean) select the same chunk for the input and the counter. [Groups of 32](checks/AccordDouble.lean) pair the even and odd chunks before reducing the tree.

The optional `--vectors` runs the mathematical definition on the official plain hash vectors. Those tests are separate from the proof.

</details>

<details>
<summary>Reuse another contract’s equations by content hash</summary>

A change of processor need not mean writing the hash equations again. Suppose you have chosen the Arm contract for the plain hash. You want exactly its mathematics on x86-64, with an AVX requirement. Here is a complete example using [compose](../lang/ode_compose.py). Run this Python code from `lang/` in the Ode checkout:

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

This reference is for writing contracts. The resulting `.ocl` and the copy in the object remain self-contained. Verification needs no lookup. Run [the full set of examples](checks/equations.py) from `blake3-accord/` to reconstruct eighteen contracts and compare every byte. The derivation orders each use one reference to a hash equation and apply it twice:

```sh
python3 -B checks/equations.py
```

</details>

<details>
<summary>Build with a supplied archive</summary>

Add `--out kernels.a` to the receipt command to save the objects with their proofs. A build for the same target can use that archive. Both verifiers check every object again without searching for new proofs.

```sh
BLAKE3_ACCORD_ARCHIVE="$PWD/kernels.a" cargo build --release --locked
```

The Rust archive keeps the original ELF objects together in one data section. The build resolves local calls and places the code in executable sections. The two derivation stages share code with the keyed hash. The short batch result shares code with the full result. In each case the entire called image must match the start of the caller’s image, and each entry keeps its own proof. A supplier whose images differ gets separate placements. The receipt compares every byte of each image, including helpers before the entry. The Rust tests also compare the instructions in memory.

On x86-64 Linux the executable retains the objects in `.ode.objects` outside its load segments. To check both files, add `--linked FILE` to the archive receipt command. Keep all native entries and their symbols in the program so that the verifier can locate the code. On Apple Silicon the receipt checks the Mach-O object inside the Rust archive.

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

The [controls](checks/controls.py) take one snapshot of the named archive and check each kernel in turn. Changing the intermediate key address, a mode or root flag, a counter load or a lane selector must stop the build. So must a missing proof or a repeated or missing object. Reordering the archive members must work.

The [API comparison](checks/api.py) uses Rust nightly `2026-09-24` for its rustdoc JSON schema. It compares signatures, trait implementations, constants and constructors, including the interfaces used by the multithreaded `blake3-servil` crate. It tests that changing a return width and removing a method each produce a difference. Matching interfaces does not establish equal behavior, speed or platform coverage.

</details>

The interface follows BLAKE3-Servil. Copyright (c) the BLAKE3-Servil contributors and the Ode contributors. See the [MIT terms](../LICENSE-MIT) and [license choices](../README.md#licensing).
