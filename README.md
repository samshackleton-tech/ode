# Ode

*Object-code Direct Evidence* — native machine code whose actual bytes carry a machine-checked proof against a readable contract.

Ode is built for **Bob**, the skeptical auditor. Bob reads a short declarative contract and checks a compiled object and its proof against that contract. He need not read the implementation, run the compiler or rely on the prover. The audit covers the instructions in the object; it stops before linking.

**Distribute source or proof-carrying code.** For a binary release, send the `.o` and its matching `.proof` together. A bare object may run, but it is not a supported delivery. `ode audit` requires the proof and never calls the prover.

---

## Where to Start

- **[Accord: Design Principles](paper/ACCORD.pdf).** What can a caller prove before the supplier writes the code? Two pages on contracts and substitution, with [experiments and scope](paper/PROPOSALS/accord-principles.md). This is a design study, not a change to the file formats.
- **The Language Book:** [`paper/ODE.pdf`](paper/ODE.pdf) — the complete Ode 2.0 design report (contracts, nameless BLAKE3 contract identities, linked local namespaces, machine models, proof format, reliance sets, and measured results).
- **The Quickstart:** [`paper/quickstart.pdf`](paper/quickstart.pdf) / [`docs/QUICKSTART.md`](docs/QUICKSTART.md) — a hands-on guide to writing, checking, packing, and auditing two-target Ode 2.0 `.ode` programs.
- **For Auditors:** [`docs/ODE-FOR-AUDITORS.md`](docs/ODE-FOR-AUDITORS.md) — how to audit a compiled binary with `ode audit` and cross-check it with the independent Rust second verifier `proof-core/verify2-rs` (`ode-verify2`).
- **Verified Catalog:** [`CATALOG.md`](CATALOG.md) — target libraries and status across x86-64 and AArch64.

---

## How Verification Works

1. **One source format (`.ode`).** Put the mathematical definition (`spec fn`), the computation (`fn`) and the argument connecting them in the same file. An invariant states what a loop must preserve. A `use` declaration links another file by digest without merging the two namespaces.
2. **Nameless, content-defined contracts.** Canonicalizing a contract strips all chosen names and hashes the resulting `.ocl` text with BLAKE3-256 to a 52-character lowercase base-32 identifier (`ode_<52>`). The same contract produces the exact same identifier on x86-64 and AArch64.
3. **Separate proof-carrying artifacts.** `ode pack` produces a standard ELF64 object file (`.o`, with the canonical contract embedded in `.ode.ocl`) and a separate `.proof` file whose arithmetic refutation steps carry explicit rows (`r ...`), independent of any verifier's internal fact order.
4. **Two independent verifiers.**
   - **`proof-core/odeverify`** (Lean 4) — proved sound in Lean 4 against formal x86-64 and AArch64 machine semantics (`SoundTop.lean`, zero `sorry`, standard axioms only).
   - **`proof-core/verify2-rs`** (Rust, binary `ode-verify2`) — an independent second verifier sharing zero verification code with Lean, checking the exact same `.statement` and order-independent (`r ...`) `.proof` files via `--verifier both` or `--verifier verify2`.
5. **Four exact verdicts:** `shown`, `refused with a proof`, `no proof found`, and `run`.

The verifiers share a Python front end that decodes the object and translates the contract. The decoded statement omits the argument and result types of `spec fn` definitions. Bob must review those interfaces and the definitions' domains and termination separately. A machine proof does not settle those questions.

---

## Quick Commands

```bash
# Type-check, compile, and verify a single function during development
python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64

# Compile, prove, and dual-verify a release ELF64 .o + separate .proof bundle
python3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \
    --verifier both --out /tmp/all_zero.o --proof /tmp/all_zero.proof

# Audit an object file and proof bundle with both independent verifiers
# (pass --verifier verify2 to audit with the Rust verifier alone, without Lean installed)
python3 lang/ode_tool.py audit /tmp/all_zero.o --proof /tmp/all_zero.proof --verifier both \
    --expect-contract yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra

# Locate a deduction, then inspect its premises, steps and machine instruction.
python3 lang/ode_tool.py advise /tmp/all_zero.o --proof /tmp/all_zero.proof
python3 lang/ode_tool.py advise /tmp/all_zero.o --proof /tmp/all_zero.proof --line 12
```

To see how the prover **found** the argument, add `--show-search` to `pack` above. The [search view](paper/EXPERIMENTS/results-search-view.md) reports attempts, work and retries, including when there is no proof. Add `--json` for individual requests. A cache hit reports reuse, not a new search.

The [proof view](paper/EXPERIMENTS/results-proof-view.md) checks the supplied certificate with both verifiers. It reports certificate structure, not the prover's search history. Pass `--expect-contract ID` to compare with a contract you chose independently. Use the line numbers from your own listing if you build a different proof.

---

## Repository Layout

| Directory | Purpose |
|---|---|
| `paper/` | The Ode Language Report (`ODE.pdf`, `ode.typ`), the Quickstart (`quickstart.pdf`, `quickstart.typ`), tested Ode 2.0 examples, and cold-room editorial tooling |
| `docs/` | Quickstart (`QUICKSTART.md`) and Auditor's Guide (`ODE-FOR-AUDITORS.md`) |
| `lang/` | Pure Ode 2.0 parser (`ode2_parse.py`), `.ocl` bridge (`ode2_ocl.py`), stage expander (`ode2_proto.py`), capability type pass (`ode2_type.py`), lowerer (`ode2_lower.py`), linked local namespaces (`ode_unified.py`), canonicalizer (`ode_canon.py`), compiler (`odec.py`), packer/auditor (`ode_audit.py`), and CLI (`ode_tool.py`) |
| `std/` | Ordinary, content-addressed Ode 2.0 modules (`vec.ode`, `bytes.ode`, `int.ode`, `xxh64.ode`) imported by BLAKE3-256 digest via `--store std` |
| `proof-core/` | Lean 4 verifier (`Core.lean`, `Arithmetic.lean`, `Contract.lean`, `Machine.lean`, `Reader.lean`, `Trace.lean`), Lean soundness proofs (`Sound*.lean`), prover (`prove.py`), and independent Rust second verifier (`verify2-rs/`) |
| `core/` | x86-64 instruction table (`x86.tab`), table parser (`table.py`), encoder (`asm.py`), and decoder (`decoder.py`) |
| `arm64/` | Standalone AArch64 instruction table (`arm64.tab`), encoder/decoder, hardware cross-checks, and Lean agreement proofs against Google's `arm64-semantics` (`arm64/agree/`) |
| `kcheck/` | Pure Ode 2.0 contract evaluator (`ode.py`), x86-64 decoder (`kdecode.py`), and linear arithmetic prover (`klin.py`, `kprove.py`, `varith.py`) |
| `advice/` | Microarchitectural cost advice and cache-line analysis |

---

## Licensing

Dual/quad-licensed under MIT, Apache-2.0, TGPPL-1.0, or BOSL-1.0, at your option.
