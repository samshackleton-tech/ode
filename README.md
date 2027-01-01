# Ode

A contract says exactly what a function computes and what it asks of its callers. Choose one before you receive a library. When the library arrives as machine code, Ode (*Object-code Direct Evidence*) lets you check that the code meets this contract. You need no source and no compiler, and you do not rely on the prover that found the proof.

Each object that Ode makes is an ELF64 file (`.o`) with the machine code, the contract in `.accord` and the complete proof in `.accord.proof`. A library can be a single object or an archive of them. You supply the ID of the contract that you chose, and the supplier's file supplies the evidence.

## Where to Start

- **[Machine code that keeps Accord contracts](examples/accord/).** [Accord](paper/ACCORD-LANGUAGE.pdf) is a new language for contracts, for any program and any compiler. Choose a contract by its ID, verify the code that keeps it, and try to fool the verifier. That takes a few minutes and one build.
- **[Read a proof with proof-carrying code](examples/reading/).** Check two implementations against one contract. See how five functions in machine code read the parts of a proof record and how Lean relates their answers to the mathematics of the verifier.
- **[Fast BLAKE3](examples/b3stdin/fast/).** A complete Linux program, written in Ode, that prints the BLAKE3 hash of its standard input. It uses AVX-512 on x86-64 and NEON on AArch64. Both verifiers check all of its code, and a Lean proof connects its contract to [the specification of BLAKE3](examples/blake3/).
- **[A streaming BLAKE3 program in two deliveries](examples/b3stdin/).** Check the runner before its library arrives, or the library first. Link and verify the complete Linux executable without a compiler or prover.
- **[RFC 8439 ChaCha20](examples/chacha20/).** The ChaCha20 block function written as a 10-round loop over `[16]u32`, verified on x86-64 and AArch64 and executed against the RFC 8439 test vectors.
- **[FIPS 180-4 SHA-256](examples/sha256/).** The 64-round SHA-256 block compression function with an in-place 16-word rolling message schedule, verified on x86-64 and AArch64 and executed against FIPS 180-4 test vectors.
- **[FIPS 180-4 SHA-512 / SHA-384](examples/sha512/).** The 80-round 64-bit SHA-512 / SHA-384 block compression function over `[8]u64` and `[16]u64` with a single 16-round loop and rolling message schedule, verified on x86-64 and AArch64 and executed against FIPS 180-4 SHA-512 and SHA-384 test vectors.
- **[FIPS 202 Keccak-f[1600] / SHA-3](examples/sha3/).** The 24-round 64-bit Keccak-f[1600] sponge permutation over `[25]u64` (`theta`, `rho`+`pi`, `chi`+`iota`), verified on x86-64 and AArch64 and executed against official vectors for all six FIPS 202 instantiations (SHA3-224/256/384/512, SHAKE128, SHAKE256).
- **[FIPS 202 SHA3-256](examples/sha3_256/).** Hash-addressed composition of variable-length SHA3-256 (`reveal msg.len`) with `examples/sha3/keccak_f1600.ode`: Bob proves the sponge before Alice compiles Keccak-f[1600], `accord link` joins both objects with no re-proving on x86-64 and AArch64, and native execution checks official FIPS 202 SHA3-256 vectors plus randomized 0..1000-byte messages.
- **[LZ4 block decompressor](examples/lz4/).** Constant-stack official LZ4 block decompressor with extended `0xFF` lengths, overlapping LZ77/RLE back-references, and exact bounds/offset error rejection, verified on x86-64 and AArch64 and executed against 100 randomized roundtrips and 200 fuzzed streams.
- **[RFC 7748 X25519](examples/x25519/).** Constant-time elliptic-curve Diffie-Hellman over Curve25519 (`GF(2^255 - 19)`, 10 unsigned radix-`2^25.5` limbs, branchless Montgomery ladder and canonical reduction, `trace depends on nothing`), verified on x86-64 and AArch64 and executed against all RFC 7748 §5.2 vectors (including 1,000 iterations), §6.1 Alice-Bob key exchange, and 12 low-order / non-canonical points.
- **[RFC 8032 Ed25519](examples/ed25519/).** Constant-time, table-free Ed25519 digital signatures (`ed25519_pubkey` with `trace depends on nothing`, `ed25519_sign` and `ed25519_verify` with `reveal msg.len`) composed by contract hash with `examples/sha512/sha512.ode`: Bob proves all three operations in isolation before Alice compiles SHA-512, `accord link` joins each object into 73-/97-/108-function libraries audited in ~0.35–0.52 s on Rust (`shown` on both verifiers, x86-64 and AArch64), and native execution checks official RFC 8032 §7.1 vectors, `S + L` malleability rejection, and non-canonical point encodings.
- **[FIPS 203 ML-KEM-512](examples/mlkem512/).** Post-quantum key generation, encapsulation and decapsulation, with a contract that follows the text of the standard. Only the published seed ρ, and in encapsulation the public key, may show in the trace. Keccak-f[1600] is called by its contract hash and linked in later. Verified on x86-64 and AArch64 and compared with OpenSSL.
- **[Constant-time public-key hybrid encryption (`sealed_box`)](examples/sealed_box/).** Four-layer, eight-object hash-addressed composition of X25519 + HKDF-SHA256 + ChaCha20-Poly1305 (`seal_box` & `open_box`, `trace depends on nothing`): Bob proves both operations in isolation before any supplier compiles code, `accord link` joins all eight objects into 98-/101-function libraries audited in ~0.4 s on Rust (`shown` on both verifiers, x86-64 and AArch64), and native execution checks end-to-end encryption, decryption, and single-bit forgery zeroing.
- **[FIPS 197 AES-128 (bitsliced, table-free)](examples/aes128/).** Constant-time FIPS 197 AES-128 block encryption using the Boyar-Peralta (2010) 115-gate algebraic S-box over eight 16-bit bit-planes (`trace depends on nothing`, zero lookup tables, zero branches), verified on x86-64 and AArch64 and executed against FIPS 197 Appendix B, Appendix C.1, NIST SP 800-38A ECB-AES128, and 50 randomized reference checks.
- **[NIST SP 800-38D AES-128-GCM](examples/aes128_gcm/).** Hash-addressed composition of variable-length `aes128_gcm_seal` and constant-time `aes128_gcm_open` (table-free branchless shift-register `GF(2^128)` GHASH + forgery zeroing, only lengths in the trace) with `examples/aes128/aes128.ode`: Bob proves both operations in isolation before Alice compiles AES-128, `accord link` joins both objects into 70-function libraries audited in ~0.45 s on Rust (`shown` on both verifiers, x86-64 and AArch64), and native execution checks official NIST SP 800-38D Test Cases 1–4, single-bit forgery zeroing, and 30 randomized roundtrips.
- **[RFC 7693 BLAKE2s](examples/blake2s/).** The 10-round BLAKE2s block compression function over `[16]u32`, verified on x86-64 and AArch64 and executed against RFC 7693 test vectors.
- **[RFC 7693 BLAKE2b](examples/blake2b/).** The 12-round 64-bit BLAKE2b block compression function over `[16]u64` (128-byte blocks, 64-bit rotations, 128-bit byte counter), verified on x86-64 and AArch64 and executed against RFC 7693 test vectors.
- **[RFC 8439 Poly1305](examples/poly1305/).** The variable-length Poly1305 one-time authenticator in five 26-bit limbs with branchless final reduction (`reveal msg.len`), verified on x86-64 and AArch64 and executed against RFC 8439 test vectors.
- **[RFC 2104 / RFC 4231 HMAC-SHA256](examples/hmac_sha256/).** Hash-addressed composition of HMAC-SHA256 with `examples/sha256/sha256.ode`: Bob proves the caller before Alice compiles SHA-256, `accord link` joins both objects with no re-proving, and native execution checks all 7 RFC 4231 test vectors.
- **[RFC 5869 HKDF-SHA256](examples/hkdf_sha256/).** Three-layer hash-addressed composition (`hkdf_sha256` -> `hmac_sha256` -> `sha256_compress`): Bob proves HKDF against only the HMAC-SHA256 contract hash, `accord link` joins all three objects with no re-proving on x86-64 and AArch64, and native execution checks all 3 RFC 5869 Appendix A test vectors.
- **[RFC 8439 ChaCha20-Poly1305 AEAD](examples/aead_chacha20_poly1305/).** Two-supplier hash-addressed composition (`aead_seal` and constant-time `aead_open` from `chacha20_block` and `poly1305_mac`): Bob proves AEAD against both supplier contract hashes before either supplier delivers code, `accord link` joins all three objects with no re-proving on x86-64 and AArch64, and native execution checks RFC 8439 Section 2.8.2 plus forgery rejection.
- **[A tar reader with two suppliers](paper/EXPERIMENTS/results-tar-delivery.md).** Prove a caller before its supplier delivers code, on the condition that the supplier's function meets its contract. Swap suppliers, check the new code against the same contract, and keep the caller's proof. See why a proof of `docs.report` won't do when you asked for `docs/report`.
- **[A verifier written in Ode](examples/verifier/core/).** A small Linux program that verifies small functions. Both verifiers check its machine code, and a Lean theorem says what its answer means, from the bytes that it reads to the runs of the machine.
- **[Accord: Design Principles](paper/ACCORD.pdf).** Two pages on contracts and substitution, with [experiments and scope](paper/PROPOSALS/accord-principles.md).
- **[Accord Language Report](paper/ACCORD-REPORT.pdf).** Eight pages specifying nameless content-addressed contracts: canonicalization rules, test vectors, specification semantics, machine obligations, reliance boundaries, and concrete grammar.
- **[Quickstart](docs/QUICKSTART.md)** ([PDF](paper/quickstart.pdf)). Write, check and pack a library for two processors.
- **[Auditor's guide](docs/ACCORD-FOR-AUDITORS.md).** Check a binary with both verifiers.
- **[Ode 2.0 Language Report](paper/ODE.pdf).** Contracts, machine models, proof format, what each result depends on and measured costs.

## How Verification Works

1. **One source format (`.ode`).** Put the mathematical definition (`spec fn`), the computation (`fn`) and the argument connecting them in the same file. An invariant states what a loop must preserve. A `use` declaration links another file by its hash, without merging the two namespaces. A function that someone else writes is declared by the hash of its contract: `extern "C" fn answer = "em5gufx4…"`. Neither `use` nor `extern` takes a path. A folder or a package manager can offer a file, and the hash decides whether it is the right one.
2. **Contract identity.** Accord replaces the author's function and parameter names with standard names, then hashes the resulting `.acc` text with BLAKE3-256. The ID is 52 lowercase base-32 characters. The linker symbol is `accord_` followed by that ID.
3. **One proof-carrying library.** `ode pack` embeds the proof, including any helper contracts and explicit arithmetic rows, then audits the finished object before publishing it. The proof adds no instructions or loaded data.
4. **Two verifiers, and each reads the file itself.** Give one the ID of the contract you chose and the file you received: `accord-verify-lean ID FILE`. It finds the contract, the instructions and the proof there. What made the file, and what the other verifier says, play no part.
   - **`accord-verify-lean`** (Lean 4) — a theorem says what its `shown` means, from the bytes of the file to the runs of the machine ([functions](proof-core/SoundObject.lean), [programs](proof-core/SoundProgram.lean), standard axioms only).
   - **`accord-verify-rust`** ([Rust](proof-core/verify2-rs)) — a separate implementation. Use it alone, or as a second opinion.
5. **Read the result.** `shown`: the code meets the contract. `refused with a proof`: here is an input for which it does not. `no proof found`: nothing is decided. A test is a `run`: it says what happened with one input.

A verdict is only as good as the contract. Its types can be believed: `accord id` gives no ID to a contract with a definition that breaks the types it declares, or does not end, or with a `requires` that no call meets. Whether it asks for the right thing is yours to judge.

## Install

You need Python 3.9 or later, [Lean](https://lean-lang.org/install/) and [Rust](https://rustup.rs). Clone the repository, then build the prover and both verifiers from its root. This takes a few minutes. (To audit with the Rust verifier alone, you need neither Lean nor the first line.)

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
```

You can compile for x86-64 and for AArch64 on either kind of machine. The BLAKE3 programs run on Linux, and the fast one needs AVX-512 or NEON.

## Quick Commands

`./accord` is for whoever chooses contracts and receives code. `./ode` is for whoever writes Ode.

```bash
# Type-check, compile, and verify a single function during development
./ode check paper/examples/all_zero_hl.ode --target arm64

# Compile, prove, and dual-verify a proof-carrying ELF64 library
./ode pack paper/examples/all_zero_hl.ode --target arm64 \
    --verifier both --out /tmp/all_zero.o

# Audit the library with both independent verifiers
# (pass --verifier rust to audit with the Rust verifier alone, without Lean installed)
./accord verify /tmp/all_zero.o --verifier both \
    --contract chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda

# Build a standalone Linux program that hashes up to 2⁶⁴ − 1 bytes from stdin.
# Use --impl alt for the second library or --target arm64 for AArch64.
python3 examples/b3stdin/build_b3stdin.py build-exec --preset b3stdin-stream --target x86-64 --out /tmp/b3stdin
printf 'hello world' | /tmp/b3stdin

# Audit the program against the contract that its user chose. The ID is the hash of the text in
# examples/b3stdin/carol_b3stdin_stream_x86_64.acc.
./accord verify /tmp/b3stdin \
    --contract 4ojj54dkedo6hpvl6i4hgs6xbiibif5t6uyxwbxjjfxbojscvhsa

# Make the program's own part before its library is there: it meets the contract if five functions meet theirs.
python3 examples/b3stdin/build_b3stdin.py build-runner --target x86-64 --out /tmp/runner.o \
    --contract 4ojj54dkedo6hpvl6i4hgs6xbiibif5t6uyxwbxjjfxbojscvhsa \
    --requires $(basename -s .acc examples/b3stdin/orders/stream/x86_64/*.acc) \
    --store examples/b3stdin --store examples/b3stdin/orders/stream/x86_64

# See what is in an object (this verifies nothing), or verify it and see one step of its proof.
./accord inspect /tmp/all_zero.o
./accord verify /tmp/all_zero.o --contract chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda --line 16
```

To see how the prover **found** the argument, add `--show-search` to `pack` above. The [search view](paper/EXPERIMENTS/results-search-view.md) reports attempts, work and retries, including when there is no proof. Add `--json` for individual requests. A cache hit reports reuse, not a new search.

The [proof view](paper/EXPERIMENTS/results-proof-view.md) checks the supplied certificate with both verifiers. It reports certificate structure, not the prover's search history. Pass `--contract ID` to compare with a contract you chose independently. Use the line numbers from your own listing if you build a different proof.

## Optional: simulate a call

How much of a 64-byte slice does `all_zero` read? Ask the [performance adviser](advice/README.md) about a sample input:

```sh
./ode advise paper/examples/all_zero_hl.ode --target arm64 --arch ampere1 \
  --asm --trace --arg x1=64
```

The sample starts with a nonzero byte, so the function reads one byte and returns. `--asm` shows the instructions and registers. `--trace` follows one call, including helpers, and estimates its cost on the selected processor model. Use `./ode compare A.ode B.ode` to inspect two alternatives. Measure them on hardware to decide which is faster.

This use of `advise` takes **source** and needs no prover. On an **object** the same command explains the embedded proof. `accord verify` needs no simulator, and a cycle estimate cannot justify a verdict.

<details>
<summary>Repository layout</summary>

Use this map to find the documents, tools and proofs for each part of Ode.

| Directory | Purpose |
|---|---|
| `paper/` | Accord: Design Principles (`ACCORD.pdf`), the Accord Language Report (`ACCORD-REPORT.pdf`), the Ode Language Report (`ODE.pdf`), the Quickstart (`quickstart.pdf`), tested examples and tools for reviewing rendered pages |
| `docs/` | Quickstart (`QUICKSTART.md`) and Auditor's Guide (`ACCORD-FOR-AUDITORS.md`) |
| `lang/` | Parser, type system, compiler, linker, auditor and the two command lines (`accord_tool.py`, `ode_tool.py`) |
| `std/` | Ordinary, content-addressed Ode 2.0 modules (`vec.ode`, `bytes.ode`, `int.ode`, `xxh64.ode`) imported by BLAKE3-256 digest via `--store std` |
| `proof-core/` | Lean verifier, soundness proofs (`Sound*.lean`), prover (`prove.py`) and Rust verifier (`verify2-rs/`) |
| `core/` | x86-64 instruction table (`x86.tab`), table parser (`table.py`), encoder (`asm.py`), and decoder (`decoder.py`) |
| `arm64/` | Standalone AArch64 instruction table (`arm64.tab`), encoder/decoder, hardware cross-checks, and Lean agreement proofs against Google's `arm64-semantics` (`arm64/agree/`) |
| `kcheck/` | Pure Ode 2.0 contract evaluator (`ode.py`) and linear arithmetic prover (`klin.py`, `kprove.py`, `varith.py`) |
| `advice/` | Microarchitectural cost advice and cache-line analysis |

</details>

## Licensing

Choose any of four licenses: MIT, Apache-2.0, TGPPL-1.0 or BOSL-1.0.
