# BLAKE3 Accord

Hash on one thread and check the native code that mixes every message block. Each machine-code kernel comes with a proof. Two verifiers, one in Lean and one in Rust, check that proof against a [contract](kernels/orders/) giving the answer for every allowed input.

**The proofs cover compression and the vector layouts, not the entire Rust library.** The crate uses `no_std` and needs neither an allocator nor runtime crate dependencies.

Here is the same message in two pieces and in one call:

```rust
use blake3_accord::{convenience::{hash, Hasher}, initialize, Mode};

initialize();
let mut h = Hasher::new(Mode::Plain, None);
h.update(b"a").update(b"bc");
assert_eq!(h.finalize(), hash(b"abc"));
```

The development crate targets the Rust API of `blake3-servil-core` 0.20.0. To try it without changing an existing caller's imports, set a Cargo dependency alias. This example puts the caller and an Ode checkout in adjacent directories.

```toml
[dependencies]
blake3-servil-core = { package = "blake3-accord", path = "../ode/blake3-accord" }
```

## What the proofs cover

**One block.** The [single-block function](kernels/block.ode) takes a 32-byte chaining value, a 64-byte block, a 64-bit counter and two 32-bit words for length and flags. It computes all sixteen output words of BLAKE3 compression. A digest uses the first eight words (32 bytes). Extended output uses all sixteen.

**Sixteen blocks.** To hash 16 KiB, the [AVX-512 code](kernels/wide.ode) takes the first block of each of sixteen chunks, then the second block of each, and so on. `stripes` reads blocks 1,024 bytes apart and groups words at the same position into one vector. `parallel` performs a separate compression in each of the sixteen lanes of that vector. `transpose` restores message order. For a single block, `fast` uses one instruction per rotation.

**What the trace reveals.** At fixed buffer addresses, the instructions and memory addresses of each kernel are independent of the buffer contents, counters, lengths and flags. This is a property of the machine model, not a measurement of hardware timing.

**Where the proof ends.** Rust chooses flags, constructs the tree, schedules buffers and calls the kernels. The kernel proofs do not cover those steps, the Rust compiler, the final link or hardware behavior. See the [auditor's guide](../docs/ODE-FOR-AUDITORS.md) for the model and how both verifiers get their inputs. The [Linux stdin program](../examples/b3stdin/) is a separate example with a proof of the complete modeled computation and I/O.

## Build and inspect

Use Python 3, Rust, Lean with Lake and `ar`. From the Ode repository root, build both verifiers and the library. A failed audit stops the build.

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
cd blake3-accord
cargo build --release --locked
```

Run the following command from `blake3-accord/` to check the kernels inside the compiled Rust archive without executing it. Substitute `arm64` for `x86_64` for an AArch64 library.

```sh
python3 -B checks/receipt.py target/release/libblake3_accord.rlib --target x86_64
```

The build includes these implementations. The last column records where the Rust tests have run.

| Target | Required | Additional path | Tested on hardware |
|---|---|---|---|
| x86-64 Linux | AVX | AVX2, AVX-512F and AVX-512VL together | Yes |
| AArch64 macOS | NEON | — | Yes |
| AArch64 Linux | NEON | — | No |

Call `initialize()` before hashing. It checks the first 64 output bytes for the empty message. On x86-64 it checks processor and operating system support before choosing instructions. If it selects AVX-512, it compares both compressors with the AVX function on sixteen different blocks and counters. A mismatch aborts the process. These tests are separate from the proofs.

<details>
<summary>Use a supplied archive instead of generating proofs</summary>

Add `--out kernels.a` to the receipt command to save the objects with their proofs. A build for the same target can use that archive. Both verifiers check every object again without searching for new proofs.

```sh
BLAKE3_ACCORD_ARCHIVE="$PWD/kernels.a" cargo build --release --locked
```

On Linux the original ELF objects go into the Rust archive. On Apple Silicon the build places the exact instructions in a Mach-O object and keeps the original archive inside it. The receipt compares the placed instructions with the originals. The Rust tests also compare the linked instructions in memory.

</details>

<details>
<summary>Check compatibility and test the limits of the proofs</summary>

Run the [tests](tests/compat.rs) and compare with the release pinned in `Cargo.lock`. The comparison libraries are test dependencies only.

```sh
cargo test --release --locked
python3 -B checks/controls.py
cargo fetch --locked
python3 -B checks/api.py
```

The tests use the official vectors in all three modes. They check 131 bytes per vector to cross two output block boundaries. They also compare streaming, seeking, batches, subtree coordinates, counters, chains and Merkle paths against the release.

The [controls](checks/controls.py) check each kernel in turn. Changing a constant or lane selector, removing a proof, repeating an object or omitting it must stop the build. Reordering the archive members must work.

The [API comparison](checks/api.py) uses Rust nightly `2026-09-24` for its rustdoc JSON schema. It compares signatures, trait implementations, constants and constructors, including the interfaces used by the multithreaded `blake3-servil` crate. It tests that changing a return width and removing a method each produce a difference. Matching interfaces does not establish equal behavior, speed or platform coverage.

</details>

The interface follows BLAKE3-Servil. Copyright (c) the BLAKE3-Servil contributors and the Ode contributors. See the [MIT terms](../LICENSE-MIT) and [license choices](../README.md#licensing).
