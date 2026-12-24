# Ode

Choose a contract before you receive a library. Ode (*Object-code Direct Evidence*) lets you check the library against that contract without reading its source, running a compiler or relying on the prover that found the proof.

Each ELF64 object (`.o`) contains machine code, the contract in `.accord` and the complete proof in `.accord.proof`. A library can be a single object or an archive of them. `ode audit` takes evidence only from the objects it checks.

## Where to Start

- **[Read a proof with proof-carrying code](examples/reading/).** Check two implementations of the same order. See how five native functions read the parts of a proof record and how Lean relates their answers to the mathematics of the verifier.
- **[Fast BLAKE3](examples/b3stdin/fast/).** A complete Linux program, written in Ode, that prints the BLAKE3 hash of its standard input. It uses AVX-512 on x86-64 and NEON on AArch64. Both verifiers check all of its code, and a Lean proof connects its contract to a mathematical definition of BLAKE3.
- **[A streaming BLAKE3 program in two deliveries](examples/b3stdin/).** Check the runner before its library arrives, or the library first. Link and verify the complete Linux executable without a compiler or prover.
- **[A tar reader with two suppliers](paper/EXPERIMENTS/results-tar-delivery.md).** Prove a caller before its supplier delivers code. Swap suppliers without changing the caller's proof. See why a proof of `docs.report` won't do when you asked for `docs/report`.
- **[Accord: Design Principles](paper/ACCORD.pdf).** Two pages on contracts and substitution, with [experiments and scope](paper/PROPOSALS/accord-principles.md).
- **[Quickstart](docs/QUICKSTART.md)** ([PDF](paper/quickstart.pdf)). Write, check and pack a library for two processors.
- **[Auditor's guide](docs/ODE-FOR-AUDITORS.md).** Check a binary with both verifiers.
- **[Ode 2.0 Language Report](paper/ODE.pdf).** Contracts, machine models, proof format, what each result depends on and measured costs.
- **[Catalog](CATALOG.md).** Libraries and status on x86-64 and AArch64.

## How Verification Works

1. **One source format (`.ode`).** Put the mathematical definition (`spec fn`), the computation (`fn`) and the argument connecting them in the same file. An invariant states what a loop must preserve. A `use` declaration links another file by its hash, without merging the two namespaces. A function that someone else writes is declared by the hash of its contract: `extern "C" fn answer = "em5gufx4…"`. Neither takes a path, so no file system or package manager has a say in what a source means.
2. **Contract identity.** Ode replaces the author's function and parameter names with standard names, then hashes the resulting `.acc` text with BLAKE3-256. The ID is 52 lowercase base-32 characters. The linker symbol is `accord_` followed by that ID.
3. **One proof-carrying library.** `ode pack` embeds the proof, including any helper contracts and explicit arithmetic rows, then audits the finished object before publishing it. The proof adds no instructions or loaded data.
4. **Two proof verifiers, one decoder.** A shared Python front end decodes the object. Two separate implementations each read the text of the contract you chose and check the proof against it.
   - **`odeverify`** (Lean 4) — proved sound against formal x86-64 and AArch64 machine semantics ([`SoundTop.lean`](proof-core/SoundTop.lean), standard axioms only).
   - **`ode-verify2`** ([Rust](proof-core/verify2-rs)) — a separate implementation that checks the same decoded statement and embedded proof records.
5. **Read the result.** Distinguish `shown` from `refused with a proof` and `no proof found`. A test is a `run`, not a proof.

The decoded statement omits the argument and result types of `spec fn` definitions. Review those interfaces and the definitions' domains and termination separately.

## Install

You need Python 3, [Lean](https://lean-lang.org/install/) and [Rust](https://rustup.rs). Clone the repository, then build the prover and both verifiers from its root. This takes a few minutes.

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
```

Ode compiles for x86-64 and AArch64 on either kind of machine. The BLAKE3 programs run on Linux.

## Quick Commands

Run commands via the top-level `./ode` launcher (or `python3 lang/ode_tool.py`):

```bash
# Type-check, compile, and verify a single function during development
./ode check paper/examples/all_zero_hl.ode --target arm64

# Compile, prove, and dual-verify a proof-carrying ELF64 library
./ode pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \
    --verifier both --out /tmp/all_zero.o

# Audit the library with both independent verifiers
# (pass --verifier verify2 to audit with the Rust verifier alone, without Lean installed)
./ode audit /tmp/all_zero.o --verifier both \
    --expect-contract zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa

# Build a standalone Linux program that hashes up to 2⁶⁴ − 1 bytes from stdin.
# Use --impl alt for the second library or --target arm64 for AArch64.
./ode build-exec --preset b3stdin-stream --target x86-64 --verifier both --out /tmp/b3stdin
printf 'hello world' | /tmp/b3stdin

# Independently audit the static executable directly against Carol's raw `.acc` bytes
./ode audit /tmp/b3stdin --verifier both \
    --contract examples/b3stdin/carol_b3stdin_stream_x86_64.acc

# Check the runner alone, conditional on the five library contracts.
./ode build-runner --target x86-64 --out /tmp/runner.a \
    --requires examples/b3stdin/orders/stream/x86_64 \
    --contract examples/b3stdin/carol_b3stdin_stream_x86_64.acc

# Locate a deduction, then inspect its premises, steps and machine instruction.
./ode advise /tmp/all_zero.o
./ode advise /tmp/all_zero.o --line 15
```

To see how the prover **found** the argument, add `--show-search` to `pack` above. The [search view](paper/EXPERIMENTS/results-search-view.md) reports attempts, work and retries, including when there is no proof. Add `--json` for individual requests. A cache hit reports reuse, not a new search.

The [proof view](paper/EXPERIMENTS/results-proof-view.md) checks the supplied certificate with both verifiers. It reports certificate structure, not the prover's search history. Pass `--expect-contract ID` to compare with a contract you chose independently. Use the line numbers from your own listing if you build a different proof.

## Optional: simulate a call

How much of a 64-byte slice does `all_zero` read? Ask the [performance adviser](advice/README.md) about a sample input:

```sh
./ode advise paper/examples/all_zero_hl.ode --target arm64 --arch ampere1 \
  --asm --trace --arg x1=64
```

The sample starts with a nonzero byte, so the function reads one byte and returns. `--asm` shows the instructions and registers. `--trace` follows one call, including helpers, and estimates its cost on the selected processor model. Use `./ode compare A.ode B.ode` to inspect two alternatives. Measure them on hardware to decide which is faster.

This use of `advise` takes **source** and needs no prover. On an **object** the same command explains the embedded proof. `ode audit` needs no simulator, and a cycle estimate cannot justify a verdict.

<details>
<summary>Repository layout</summary>

Use this map to find the documents, tools and proofs for each part of Ode.

| Directory | Purpose |
|---|---|
| `paper/` | The Ode Language Report (`ODE.pdf`, `ode.typ`), the Quickstart (`quickstart.pdf`, `quickstart.typ`), tested examples and tools for reviewing rendered pages |
| `docs/` | Quickstart (`QUICKSTART.md`) and Auditor's Guide (`ODE-FOR-AUDITORS.md`) |
| `lang/` | Parser, type system, compiler, linker, auditor and command line (`ode_tool.py`) |
| `std/` | Ordinary, content-addressed Ode 2.0 modules (`vec.ode`, `bytes.ode`, `int.ode`, `xxh64.ode`) imported by BLAKE3-256 digest via `--store std` |
| `proof-core/` | Lean verifier, soundness proofs (`Sound*.lean`), prover (`prove.py`) and Rust verifier (`verify2-rs/`) |
| `core/` | x86-64 instruction table (`x86.tab`), table parser (`table.py`), encoder (`asm.py`), and decoder (`decoder.py`) |
| `arm64/` | Standalone AArch64 instruction table (`arm64.tab`), encoder/decoder, hardware cross-checks, and Lean agreement proofs against Google's `arm64-semantics` (`arm64/agree/`) |
| `kcheck/` | Pure Ode 2.0 contract evaluator (`ode.py`), x86-64 decoder (`kdecode.py`), and linear arithmetic prover (`klin.py`, `kprove.py`, `varith.py`) |
| `advice/` | Microarchitectural cost advice and cache-line analysis |

</details>

## Licensing

Choose any of four licenses: MIT, Apache-2.0, TGPPL-1.0 or BOSL-1.0.
