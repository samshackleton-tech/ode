# BLAKE3 Accord

Check the native code that mixes every block of your message without reading the assembly. Ode attaches a proof to that code. Two verifiers, one in Lean and one in Rust, check it against a mathematical contract you can read.

**The proof covers the compression function, not the entire Rust library.** The library hashes on one thread, uses `no_std` and needs neither an allocator nor runtime crate dependencies.

```rust
use blake3_accord::{convenience::{hash, Hasher}, initialize, Mode};

initialize();
let mut h = Hasher::new(Mode::Plain, None);
h.update(b"a").update(b"bc");
assert_eq!(h.finalize(), hash(b"abc"));
```

This is a development candidate for callers of `blake3-servil-core` 0.20.0. To try an existing caller without changing its imports, use a Cargo dependency alias. Point `path` at this directory in a checkout of Ode.

```toml
[dependencies]
blake3-servil-core = { package = "blake3-accord", path = "../ode/blake3-accord" }
```

## Build and inspect

Call `initialize()` before hashing. It tests the first 64 output bytes for the empty message and aborts on a mismatch. This test is separate from the proof.

The build targets x86-64 Linux with AVX and AArch64 Linux or macOS. We have run it on x86-64 Linux and Apple Silicon. Arm code uses NEON, not the shared SME2 accelerator. The commands below build the verifiers and the Rust library, then check the native code in the resulting `.rlib`.

Use Python 3, Rust, Lean with Lake and `ar`. From the Ode repository root:

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
cd blake3-accord
cargo build --release --locked
python3 -B checks/receipt.py target/release/libblake3_accord.rlib --target x86_64
```

Use `--target arm64` for an AArch64 library. The build proves and packs the [kernel](kernels/block.ode) and requires both verifiers to accept the exact object against the [chosen contract](kernels/orders/). A failed audit stops the build.

`receipt.py` checks the kernels inside the compiled Rust archive without executing them. Add `--out kernels.a` to save the objects with their proofs. A build for the same target can use `BLAKE3_ACCORD_ARCHIVE=/path/to/kernels.a cargo build --release --locked`. It checks the supplied code and proofs again without searching for new proofs.

## What the evidence says

The kernel takes a 32-byte chaining value, a 64-byte block, a 64-bit counter and two 32-bit words for length and flags. It computes all sixteen 32-bit output words of BLAKE3 compression. A digest uses the first eight words (32 bytes). Extended output uses all sixteen. For fixed buffer addresses, the instruction and memory address trace is independent of these inputs.

On Linux the original ELF object goes into the Rust archive. On Apple Silicon the build places the exact instructions in a Mach-O object and keeps the original archive inside it. The receipt compares the placed instructions with those in the proof-carrying object. The Rust tests also compare the linked instructions in memory.

The Rust code chooses the flags, constructs the tree, schedules buffers and calls the native code. Correctness of those steps, the Rust compiler, the final link and hardware behavior do not follow from the kernel proof. See the [auditor's guide](../docs/ODE-FOR-AUDITORS.md) for the model and the shared front end. The [Linux stdin program](../examples/b3stdin/) is a separate example with a proof of the complete modeled computation and I/O.

<details>
<summary>Check compatibility and test the limits of the proof</summary>

Compare with the released crate and check that a changed constant or missing proof stops the build. Run from this directory:

```sh
cargo test --release --locked
python3 -B checks/controls.py
cargo fetch --locked
python3 -B checks/api.py
```

The [tests](tests/compat.rs) use the official vectors in all three modes, checking two full output blocks and three more bytes per vector. They compare streaming, seeking, batches, subtree coordinates, counters, chains and Merkle paths with the release pinned in `Cargo.lock`. The comparison libraries are test dependencies only. The [controls](checks/controls.py) change an initial constant while keeping the proof, and remove the proof while keeping the code. Both changes must be detected.

`api.py` uses Rust nightly `2026-09-24` for its rustdoc JSON schema. It compares signatures, trait implementations, constants and constructors on the same target, including the interfaces used by the multithreaded `blake3-servil` crate. It also checks that changing a return width and removing a method each produce a difference. Matching interfaces does not establish equal behavior, performance or platform coverage.

</details>

The interface follows BLAKE3-Servil. Copyright (c) the BLAKE3-Servil contributors and the Ode contributors. See the [MIT terms](../LICENSE-MIT) and [license choices](../README.md#licensing).
