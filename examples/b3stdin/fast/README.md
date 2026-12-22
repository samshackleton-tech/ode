# `b3stdin-fast`: Full-Performance, End-to-End Verified, Zero-Libc BLAKE3-256

`b3stdin-fast` is a standalone, zero-libc, static Linux ELF64 executable written entirely in Ode
for both x86-64 (16/32-way AVX-512) and AArch64 (NEON, two groups of four lanes). It reads arbitrary finite
inputs up to `2^64 - 1` bytes from standard input (`fd 0`), prints the 64 lowercase hexadecimal
digits of textbook BLAKE3-256 followed by a newline (`65` bytes) to standard output (`fd 1`), and
exits `0` (or exits `1` on an OS I/O error). Every byte of `.text` (100%) is covered by both
independent verifiers (`odeverify --exec` and `ode-verify2 --exec`), and an independent Lean 4
receipt anchors both executables directly to a pure mathematical BLAKE3-256 specification.

## Build and Run It

First [build the prover and both verifiers](../../../README.md#install). Then run this from the
repository root. The program needs Linux on x86-64 with AVX-512; the build works on other machines
too.

```sh
F=examples/b3stdin/fast
A=$F/orders/x86_64
B=$F/carol_b3stdin_fast_x86_64.acc

# Bob: his hex encoder, then the runner
./ode pack examples/b3stdin/bob_hex.ode --fn hex64_nl --target x86-64 --verifier both --out hex.o
python3 $F/bob_fast_runner.py --target x86-64 --orders $A --contract $B --hex-obj hex.o --out runner.a

# Alice: the hashing library
./ode pack $F/alice_b3_fast_x86.ode --target x86-64 --contract $A --verifier both --out library.a

# Carol: link, check and run
./ode link-exec --runner runner.a --library library.a --requires $A --contract $B \
    --verifier both --out b3stdin-fast
printf abc | ./b3stdin-fast
```

The last line should print:

```text
6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85
```

For AArch64, use `--target arm64`, `$F/orders/arm64`, `$F/carol_b3stdin_fast_arm64.acc` and
`$F/alice_b3_fast_arm.ode`.

## Why This Exists

The earlier streaming `examples/b3stdin` executable proved the three-party Bob/Alice/Carol
workflow, but read standard input one 1 KiB chunk at a time (`+1` byte lookahead) and compressed
one block per call (`0.262 GiB/s` on x86-64; `0.494 GiB/s` 1-way NEON kernel on AArch64).
`b3stdin-fast` removes both bottlenecks while keeping the entire binary pure Ode, zero libc, and
100% covered by proof certificates:

- **128 KiB page-aligned streaming without lookahead shifts or `memcpy`:** Bob's `_start` reads
  directly into a page-aligned `131,072`-byte stack buffer (`stack(163840)`).
- **Delayed-pair 54-level Merkle state (`1,792` bytes):** Holding one delayed 128 KiB pair
  `(left64, right64)` beside the 54 chaining-value slots allows `b3_finish128` to resolve whether
  the final 128 KiB block is the root without peeking ahead, using six single-`out` library
  orders that compose cleanly across `_start`.
- **Wide SIMD kernels in pure Ode:**
  - `x86-64`: 16-lane AVX-512 (`b3_wide.ode`, `b3_twins.ode`, `alice_b3_fast_x86.ode`,
    `needs(avx512)`), hashing 16 chunks in parallel per `compress_group` and 32 chunks per
    `compress32`.
  - `arm64`: two groups of four NEON lanes (`b3_neon8.ode`, `alice_b3_fast_arm.ode`, `needs=none`),
    hashing 8 chunks, or merging 8 pairs of chaining values, in one call. The half-rounds of the
    two groups take turns, so one group works while the other waits for its own results. Each
    group's result is promised on its own (`ensures cv[0..32] == ..., cv[32..64] == ...`), in the
    words Carol's contract already had. `b3_neon4.ode` takes 4 chunks at a time in a short tail.

## Independent Three-Party Composition (Bob, Alice, Carol)

The three roles stay completely separate:

1. **Bob (runner, zero Alice code):** `bob_fast_runner.py` reads only Carol's six library orders
   (`orders/{x86_64,arm64}/*.acc`), Carol's executable contract, and Bob's own verified
   `../bob_hex.ode` hex formatter, producing a conditional `runner.a` (`requires=6`, `verdict=None`)
   audited before Alice delivers a single object file.
2. **Alice (library):** Compiles and dual-verifies the six pure functions from
   `alice_b3_fast_x86.ode` (x86-64) or `alice_b3_fast_arm.ode` (arm64) into `lib.a`.
3. **Carol (link & audit, zero compiler, zero prover):** Runs `ode_link.link` on `runner.a` and
   `lib.a`, audits 100% of `.text` with both `odeverify --exec` and `ode-verify2 --exec`, and runs
   `fast_receive.py` to check the Lean 4 mathematical-BLAKE3 soundness receipt.

The table below lists each executable's pinned content-addressed contract ID, declared ISA
requirements, stack bound, verified `.text` coverage, and negative controls refused by
`fast_receive.py --controls`.

| Target | Carol `.acc` Contract ID (BLAKE3-256 base-32) | `needs` | `stack` | Verified `.text` (100%) | Lean Receipt Controls |
|---|---|---|---|---|---|
| `x86-64` | `h3b4pmvndmyl5w2zd7cbfgytk36soxz6zhjuixa2azj7fv5pqheq` | `avx512` | `163840` B | 49 fns, 11,775 insns, 70,513 / 70,513 B | 62 / 62 refused |
| `arm64` | `6xaw5gu3pruexddkuc4trgcgcq24hvpz7pdvkxnpn47l27v4mgcq` | `none` | `163840` B | 37 fns, 11,960 insns, 48,044 / 48,044 B | 55 / 55 refused |

## Lean 4 Mathematical-BLAKE3 Soundness Receipt

Seven standalone Lean 4 modules anchor both executables to textbook BLAKE3-256 using only the
standard axioms `[Classical.choice, Quot.sound, propext]` (complete proofs with no extra axioms
or kernel bypasses):

- `FastBlakeModel.lean`: Pure mathematical BLAKE3-256 (`digest`, `serial`, `b3stdinOutput`),
  three kernel-checked official test vectors (`""`, `"abc"`, and 1,025 zero bytes spanning
  multi-block chunks and parent-root merging), and universal equivalence theorems
  (`stepState128_inv`, `finishState128_eq_serial`) proving the 128 KiB delayed-pair 54-level
  state machine equals textbook serial BLAKE3 for every finite input up to `2^64 - 1` bytes.
- `FastB3Eval.lean`: Reusable `Ode.Value` combinators for compression, tables, slicing, word
  encoding, and parameterized `W`-lane parallel grids.
- `FastB3Defs.lean`: Canonical `Def` AST shapes for all 56 x86-64 equations and 49 AArch64
  equations as parsed directly by `Ode.ExecRead.parseExecOcl`.
- `FastB3Common.lean`, `FastB3Arm.lean`, `FastB3X86.lean`: Evaluation bridge proofs from Carol's
  canonical `.acc` definitions to `FastBlakeModel.b3stdinOutput`.
- `FastB3Exec.lean` + `fast_receive.py`: Native-compiled `fast-b3stdin-receipt` binary combining
  `Ode.ExecRead.parseExecOcl`, `Ode.verify_all_sound`, and
  `Ode.SoundExec.verifyExecBytes_sound_closed`.

For the claim that executing `b3stdin-fast` on a Linux host prints the exact BLAKE3-256 hex line
for every finite `stdin` up to `2^64 - 1` bytes (or exits `1..255` on OS I/O failure), Carol
relies on: the Lean 4 kernel and `proof-core/` machine/ELF model (`SoundExec.lean`), the
instruction tables (`core/x86.tab`, `arm64/arm64.tab`), `FastBlakeModel.lean`'s textbook BLAKE3
definition, and the host OS kernel and processor obeying Linux `read`/`write`/`exit_group` and
ISA semantics. Carol does not rely on the Ode compiler, the proof-discovery engine, or either
Bob's or Alice's build environment for soundness.

## Measured Performance

All measurements below report the run mean (`total bytes / total nanoseconds`) across alternating
pairs with digest identity verified against textbook BLAKE3-256.

### Linux x86-64 End-to-End Streaming (`b3stdin-fast-x86_64`)

Measured on an idle Linux x86-64 build host under the machine benchmark lock, pinned to core 4,
reading `/dev/shm` files and a two-core live OS pipe (`cat` on core 2 -> hasher on core 4). Each
cell shows mean wall time in milliseconds and throughput in GiB/s; the last column shows a
static C `read(0, buf, 131072)` binary that performs zero hashing.

| Input | Pairs | Old `b3stdin` | `b3stdin-fast-x86_64` | Speedup | Static C `read(0, 128 KiB)` |
|---|---:|---:|---:|---:|---:|
| `64 B` | 40 | `0.650 ms` | `0.652 ms` | `1.00x` | `0.760 ms` |
| `4 KiB` | 40 | `0.653 ms` | `0.651 ms` | `1.00x` | `0.748 ms` |
| `128 KiB` | 32 | `1.090 ms` (`0.112 GiB/s`) | `0.725 ms` (`0.168 GiB/s`) | `1.50x` | `0.805 ms` (`0.152 GiB/s`) |
| `1 MiB` | 24 | `4.242 ms` (`0.230 GiB/s`) | `0.909 ms` (`1.074 GiB/s`) | `4.67x` | `0.831 ms` (`1.175 GiB/s`) |
| `64 MiB` | 16 | `238.249 ms` (`0.262 GiB/s`) | `16.361 ms` (`3.820 GiB/s`) | `14.56x` | `8.894 ms` (`7.027 GiB/s`) |
| `64 MiB` pipe | 10 | `237.635 ms` (`0.263 GiB/s`) | `16.854 ms` (`3.708 GiB/s`) | `14.10x` | `8.872 ms` (`7.045 GiB/s`) |

On 64 MiB, subtracting the `8.894 ms` Linux `read()` copy floor leaves `7.467 ms` of pure-Ode
AVX-512 compute (`8.37 GiB/s` effective hashing rate). On small inputs up to 128 KiB, zero-libc
`b3stdin-fast-x86_64` finishes faster than the static C `read()`-only baseline because it skips
libc startup.

### Apple Silicon AArch64 Native Kernel (`b3_side64`, `needs=none`)

One call of `b3_side64` hashes 64 KiB: 64 chunks and the 63 parents above them. The table gives the
mean rate of each kernel on an Apple M6 over 60 alternating rounds, in cache, in two separate runs.
The first two rows do the same work under the same contract, and their outputs were equal on 128
sides, with counters up to the top of the range. The hand-written kernel hashes the chunks only.

| Kernel | First run | Second run |
|---|---:|---:|
| Before: one group of four lanes, parents one at a time | 1.97 GiB/s | 1.97 GiB/s |
| Now: two groups of four lanes, parents eight at a time | 3.44 GiB/s | 3.44 GiB/s |
| Hand-written eight-lane NEON kernel, no parents | 4.08 GiB/s | 4.09 GiB/s |

## Running the Full Test & Receipt Suite

```sh
ODE_PROOF_CACHE=0 python3 examples/b3stdin/fast/test_b3stdin_fast.py -v
```

This runs Bob-first conditional builds, Alice parallel library verification on both ISAs, Carol
zero-prover linking, 100% `.text` dual-verifier audits, the native Lean 4 receipt with all 117
negative mutation controls, and (on Linux) live execution on all 35 official BLAKE3 test vectors,
19 streaming/carry boundaries up to 512 KiB, prime-chunked partial-read pipes, and closed-stdout
error handling.

## Language and Toolchain Findings From Building `b3stdin-fast`

Building and verifying `b3stdin-fast` end-to-end turned up ten concrete opportunities to improve
Ode, Accord, and the toolchain (items 1 and 9 are done; the others are recorded for follow-up):

1. **Fixed (`ExecRead.lean` and `verify2-rs/src/exec_read.rs`):** Both standalone executable `.acc`
   parsers missed the built-in `words(...)` seed for `[M]u32` `spec fn`s taking only byte-array
   parameters, and `verify2-rs` omitted `le_bytes(eb, ...)` wrapping for non-word-mode fixed
   multi-byte arrays. Both are now aligned with `lang/ode2_ocl.py` and guarded by
   `test_exec_read_words_seed_and_le_bytes_parity` in `lang/test_b3stdin_exec.py`.
2. **High-level `.ode` `executable` entry points:** Writing `_start` directly in Ode source would
   eliminate Python assembly builders such as `bob_fast_runner.py`.
3. **`ExecVerify.lean` `stepCall` support for `mut` and multi-`out` callees:** Supporting `mut`
   state updates and multi-output calls from `_start` would remove `b3_copy_state` and avoid
   splitting 128 KiB hashing into separate `b3_side64` calls.
4. **Empty `stdinSlice` and two-sided disjointness in `ExecVerify.lean`:** Allowing `len == 0`
   in `checkSubstSpans` and checking both sides of span disjointness in `keepDisjointReadSpecs`
   would simplify streaming loop invariants.
5. **Early return with `mut [8]u32` left as passed:** Returning early without storing back to an
   `mut` word array currently requires a dummy load/store to satisfy the word-run postcondition.
6. **`Core.lean` `counter(r)` plainness and `vartime u64` vs `vartime usize`:** Surfacing the
   integer/word type distinction cleanly in diagnostics would remove a recurring spec friction.
7. **`seval` around `each` comprehensions and multi-variable `decreases`:** Allowing `let`/`if`
   around `each` in `Core.lean` and lexicographic `decreases` in `statement.py` would simplify
   tree-reduction specs.
8. **AArch64 NEON register pool and concurrent `pack_verified`:** Allowing opt-in callee-saved
   `v8..v15` in `lang/ode_hl.py` would widen AArch64 SIMD kernels from 22 to 30 live vector
   registers, and removing shared module state during `ode_audit.pack_verified` would make
   multithreaded packing safe alongside `ProcessPoolExecutor`.
9. **Done (word arrays in parts):** A function can promise two halves of one array separately, and
   its caller can use each promise (`paper/PROPOSALS/word-arrays-in-parts.md`). The two-group kernel
   needed this: without it, Carol's contract would have had to speak of eight lanes.
10. **Words in general registers:** The verifiers follow a `u32` in a general register through `+%`,
   but not through `^`. The fastest hand-written Arm kernel runs scalar lanes beside the NEON
   lanes, and a verified one would need that.
