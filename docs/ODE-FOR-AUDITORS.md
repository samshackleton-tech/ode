# Ode for Security Auditors

> **Documentation-Driven Design note:** This pocket guide describes the minimal auditor workflow
> using Ode 2.0 `.ocl` (Ode Contract Language) contracts and `ode audit`. [Appendix D](#appendix-d-prototype-status-todays-commands-vs-this-guide)
> maps each step to the exact commands that run in this repository today and notes the pieces still
> on our roadmap.

So you are auditing a codebase, and it contains Ode code. You have come to the right place.

Ode code ships with a complete formal proof that the compiled binary matches a short formal
specification—called a **contract**—written in `.ocl` (Ode Contract Language). Because the verifier
checks the compiled machine-code bytes directly against that contract, you can ignore the `.ode`
source files and `.proof` files, run `ode audit` on the binary, and focus your audit on the
contract.

---

## 1. Start From the Binary

Begin with the compiled binary artifact that will actually run, and run:

```sh
ode audit path/to/binary --proof path/to/binary.proof
```

Each Ode binary carries its canonical `.ocl` contract in a non-executable `.ode.ocl` metadata
section (while the proof lives in a separate `.proof` file, or is regenerated on demand). Running
`ode audit` does four things:

1. Extracts the single canonical `.ocl` contract bound to the binary (and confirms it has no
   comments, unused definitions, or author-chosen names).
2. Verifies the proof directly against the binary's actual machine-code bytes.
3. Confirms that the contract covers 100% of the binary's executable code and exported symbols, with
   no extra code, extra exported symbols, or startup hooks (such as `.init_array`).
4. Prints the full **52-character lowercase base-32 BLAKE3 hashes** (RFC 4648 base-32 without
   padding: letters `a–z` and digits `2–7`) of both the binary and its canonical contract:

```text
BINARY:   all_zero.o
  AUDIT MODE:        match independently expected contract
  TARGET:            arm64
  ABI:               AAPCS64 (arm64 C ABI)
  BLAKE3(binary):    qaz4rdd3bcuomwrfca5t63ct55j5ijq5mwugw2363jhlt6twaejq
  BLAKE3(contract):  yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra  (embedded .ode.ocl)
  SYMBOL:            ode_yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra
  OBLIGATIONS:       requires=0, needs=none, stack=0
  TRACE POLICY:      a0, a0.len
  COVERAGE:          100% of .text (1 function, 13 instructions, 52/52 B; 1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)
  FRONT END:         ELF64 + decoder (Python)
  VERIFIERS:         odeverify (shown), verify2 (shown)
  VERDICT:           shown
```

`ode audit` separates expectation flags from display flags and always reports which of three modes occurred:

1. **`match independently expected contract`** (`--expect-contract ID` and/or `--contract FILE`): the release-gate mode. Every supplied expectation must match `.ode.ocl` (mismatches always return `refused` and never fall back to review).
2. **`review embedded contract`** (`--show-contract`, without an expectation): prints the embedded canonical `.ode.ocl` text (optionally rendered with local `--glossary G` display names outside the hash; `--glossary` requires `--show-contract`).
3. **`validate embedded contract`** (neither flag): checks internal consistency of `.text`, `.ode.ocl`, and `.proof`, without checking against any external expectation.

To cross-check the decoded `.statement` and `.proof` file with **both** independent verifiers (Lean 4 `odeverify` and standalone Rust `proof-core/verify2-rs` / `ode-verify2`), or to verify without installing Lean, pass `--verifier`:

```sh
ode audit path/to/binary --proof path/to/binary.proof --verifier both
ode audit path/to/binary --proof path/to/binary.proof --verifier verify2
```

*(Passing `--verifier verify2` removes the Lean installation; both verifiers share the Python ELF-to-statement front end listed under `FRONT END:` and verify the exact same decoded `.statement`.)*

### Canonical-Text Contract Identifiers

An Ode contract has **no author-chosen name**; its identifier is the 52-character lowercase base-32 BLAKE3-256 digest of its canonical Ode 2.0 `.ocl` text (a canonical-text identifier, not an equivalence test for algebraically distinct formulas). Every caller obligation—including refinement bounds, `requires`, `needs`, `stack`, capability permissions (`&`, `&out`, `&mut`), `ensures`, `decreases`, `trace` types, and `reveal` clauses—enters `.ode.ocl` and its digest, while author names, comments, register `calling` clauses, and local `frame(arch)` placement are stripped. Implementations on x86-64 and AArch64 share one identifier whenever their entire canonical contracts match, and receive distinct identifiers whenever any definition, clause, or caller duty differs (such as `stack(8)` vs. `stack(16)`, `needs(avx)`, or different alignment). Every exported linker symbol is `ode_<52-character-hash>`, so a contract mismatch fails at link time as well as during `ode audit`.

When you already know the expected contract hash (for example, from a prior review or registry),
pass it to `--expect-contract` so the tool checks it:

```sh
ode audit path/to/binary --proof path/to/binary.proof \
    --expect-contract yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra
```

Standalone `.ocl` files produced by `ode canon --out-dir` are named by their 52-character hash
(`<52-character-hash>.ocl`). Whenever `ode audit --contract` or `ode spec-test` reads a
hash-named `.ocl` file, it hashes the file's contents and refuses if the contents do not match the
filename.

To inspect the exact canonical contract text that was verified—or render it with your own local
glossary of human-readable names—run:

```sh
ode audit --show-contract path/to/binary --proof path/to/binary.proof
ode audit --show-contract --glossary my_names.json path/to/binary --proof path/to/binary.proof
```

You do not need to read any `.ode` source files or `.proof` files. The verifier checks the binary
bytes themselves, so the verdict does not rely on the author, the `.ode` compiler, the assembler, or
the prover.

---

## 2. Read and Test the Contract

If a sound verifier answers `shown` on the decoded machine bytes, those bytes satisfy the contract for every input meeting its preconditions: no trace dependence outside `trace` types and `reveal` clauses, no overflow of exact operations, and no violation of the stated result, memory permissions, or stack bound, on the instruction-table semantics. A sound verifier accepts conforming bytes rather than proving compilers bug-free; it does not rule out omissions in the contract itself, intentional wrapping (`+%`/`-%`/`*%`), post-link modifications, or microarchitectural channels beyond the architectural trace.

### A complete canonical Ode 2.0 contract example

Below is the exact canonical Ode 2.0 `.ocl` contract whose 52-character base-32 BLAKE3 hash is
`yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra`. Every helper and parameter uses a neutral
slot (`f0`, `f1`, `a0`, `a1`); author-chosen names live in an optional glossary file.

```ocl
spec fn f1(a0: &[u8], a1: nat) -> bool
    requires a1 <= a0.len
    decreases a0.len - a1
{
    if a1 == a0.len { true } else if a0[a1] != 0 { false } else { f1(a0, a1 + 1) }
}

spec fn f0(a0: &[u8]) -> bool
{
    f1(a0, 0)
}

contract (a0: &[trace u8]) -> trace bool {
    ensures result == f0(a0)
    stack(0)
}
```

### The Closed-World Rule

Every Ode contract is a **closed world**: anything the contract does not explicitly permit, the
binary is forbidden to do. On the example above, `shown` establishes for every valid input of every
length `a0.len` that the binary reads only `a0[0..a0.len]`, writes no caller memory, returns
`f0(a0)` (`true`/`1` iff every byte is zero, else `false`/`0`), uses at most `0` bytes of stack,
terminates, and returns cleanly. Both our x86-64 and AArch64 implementations—and both raw-assembly
and structured implementations—share this exact same 52-character contract hash.

### Contract Clauses at a Glance

The table below lists each type and clause that can appear inside an Ode 2.0 `contract` block, what
the verifier proves, and what to check while reading it.

| Clause / Type | What the verifier proves | What you need to check |
|---|---|---|
| `a0: &[T]` / `&[T; N]` / `&out [T; N]` / `&mut [T; N]` | Capability buffer passed by pointer (`&[T]` adds a trailing `uint64_t` length register); `&` is read-only, `&out` is write-only and disjoint, `&mut` is exclusive in-out. | Buffer sizes, element widths, and aliasing match what callers pass. |
| `a1: u64<lo..hi>` / `u32` / `u8` / `bool` | Bounded unsigned integer argument (passed in a full-width 64-bit register). | Bounds and sentinel values match what callers expect. |
| `requires COND` | Assumed true at entry (for example, `disjoint(a0, a1, 64)`, `aligned(a0, 64)`, `a0.len <= 1000`). | Callers actually satisfy alignment, granule disjointness, and bounds, and the preconditions are not contradictory. |
| `ensures result == EXPR` | Binary returns `EXPR` on every valid input. | Edge cases (empty, maximum-length, boundary inputs) match the intended behavior. |
| `ensures a0 == EXPR` | Binary writes `EXPR` (e.g., byte comprehension or `le_bytes(w, [...])`) into `&out`/`&mut` parameter `a0`. | Every output byte or word matches the intended behavior. |
| `stack(N)` (or formula) | Binary uses at most `N` bytes of stack (including callees). | Fits inside the caller's stack budget. |
| `decreases EXPR` | Recursive calls strictly decrease `EXPR` (so the function terminates). | Nothing — checked mechanically by the verifier. |
| `needs(avx, avx512)` | Binary uses only instructions from the listed CPU features. | Callers check CPU features before calling the function. |

### Testing the contract on concrete vectors

To evaluate any `spec fn` inside a `.ocl` contract on RFC vectors, boundary inputs, or regression
cases:

```sh
ode spec-test yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra.ocl --call f0 --arg "[0, 0]"   # -> 1 (true)
ode spec-test yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra.ocl --call f0 --arg "[0, 7]"   # -> 0 (false)
```

---

## 3. Recording Your Audit Result

When reporting your conclusion to your client, record **both** full 52-character base-32 BLAKE3
hashes from `ode audit`:

- **`BLAKE3(binary)`** binds your audit to the exact binary bytes you inspected and tested.
- **`BLAKE3(contract)`** binds your audit to the exact canonical contract text that the binary was
  proved to satisfy, so your client can check it automatically with `--expect-contract`.

---

## Advanced Chapter A: Auditing Timing Side Channels

*Read this chapter when the code handles keys, authentication tags, passwords, or other data that
must be kept out of timing side channels.*

Ode 2.0 contracts govern which inputs may affect **instructions executed** and **memory addresses
read or written** through `trace`-qualified types and optional `reveal` clauses:

- **Default (no `trace` qualifier and no `reveal` clause):** No scalar parameter and no buffer byte
  may influence control flow or memory addresses. For example, our `std/xxh64.ode` avalanche
  contract omits `trace` everywhere:
  ```ocl
  contract (a0: u64) -> u64 {
      ensures result == f0(a0)
      stack(32)
  }
  ```
  A `shown` verdict proves that `a0` never affects which instructions run or which memory addresses
  are touched.
- **Explicit `trace` types and `reveal` clauses:** Marking `a0: &[trace u8]` or `a1: trace u64`, or
  adding `reveal f1(a0, a1)` for a tag comparison, permits trace dependence only on the listed
  values. Every parameter without `trace` is kept out of the timing trace (for `&[u8]`, only the
  slice length `a0.len` may appear in the trace).

**Scope of the trace theorem:** `Ode.verify_all_trace` guarantees identical instruction streams and
memory-address sequences across runs that agree on the permitted trace inputs. It does not model
data-dependent arithmetic latency on specific CPUs, power or electromagnetic leakage, or speculative
execution (Spectre/Meltdown).

---

## Advanced Chapter B: Mixed-Language Binaries (Ode Linked With Rust or C)

When a final executable combines verified Ode objects with Rust or C code, the audit splits 100% of
the executable code in the final binary into two lists:

1. **Verified by Ode:** each Ode code unit (with its `BLAKE3(binary)`, `BLAKE3(contract)`, and
   `ode_<52-character-hash>` link symbol checked against the Rust or C call site).
2. **Not verified by Ode:** all remaining objects and functions in the binary, which you audit
   using your normal process.

Where legacy C or Rust callers expect a fixed legacy name, keep that alias as a one-line wrapper
outside Ode pointing to `ode_<52-character-hash>`, so the link still fails if the contract changes.

---

## Advanced Chapter C: Installing and Verifying Ode Itself

*Read this chapter if you want to build `odeverify` from source, check its Lean 4 soundness proof,
or review the exact reliance set behind a `shown` verdict.*

### Building `odeverify` and checking its soundness proof

```sh
cd proof-core && lake build odeverify && cd ..
python3 -m unittest proof-core/test_sound.py
```

`test_sound.py` confirms that Lean 4 checks the 11 top-level soundness theorems
(`Ode.verify_all_sound`, `Ode.verify_all_trace`, `Ode.verify_all_result`, and supporting machine
theorems) with zero `sorry`, zero `maxHeartbeats`, and only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### Your reliance set (what a `shown` verdict relies on today)

The table below lists every component that a `shown` verdict relies on in the current repository, its
measured size (`paper/facts.json`), and how it is checked.

| Component | Size | How it is checked today |
|---|---|---|
| **Shared Python ELF-to-statement front end** | 7,004 lines across 10 files (`ode_audit.py`, `ode_canon.py`, `ode2_parse.py`, `ode2_ocl.py`, `statement.py`, ELF/ISA decoders) | Tested with positive and adversarial controls (`lang/test_ode_canon.py`, `lang/test_ode2.py`, `proof-core/test_verify2.py`, `proof-core/test_verify2_soundness.py`); not yet formally proved in Lean. Relied on by both verifiers. |
| **Lean 4 verifier & machine model (`proof-core/*.lean`)** | 13,030 lines across 8 files (`Core.lean`: 7,934 lines) | Formally proved sound by 11 verbatim theorems in Lean 4 (`Sound*.lean`: 50,649 lines across 20 files, zero `sorry`, standard axioms only). This is the verifier and machine model, not the Lean kernel itself. |
| **Independent Rust verifier (`proof-core/verify2-rs`)** | 14,562 lines across 10 Rust files (`chumsky` + `num-bigint`, release `overflow-checks = true`) | Shares zero verification code with Lean or the prover; checks the exact same decoded `.statement` and `.proof` file (where arithmetic rows `r ...` are order-independent while control tags and bottom-up callee order remain ordered) via `--verifier verify2` or `--verifier both`; covered by 30 Rust unit tests and adversarial soundness tests (`proof-core/test_verify2_soundness.py`). |
| **Instruction tables (`core/x86.tab`, `arm64/arm64.tab`)** | 118 x86-64 rows (`115` sampled); 76 AArch64 rows (`67` sampled) | Sampled against real x86-64 and AArch64 CPUs (`0` diffs; omits calls, returns, jumps, data-address loads); 75 of 76 AArch64 rows are formally proved against Google DeepMind's `arm64-semantics` (`arm64/agree/`). |
| **Lean 4 kernel / Rust compiler** | External | Standard toolchain (`odeverify` relies on Lean's kernel + 3 standard axioms; `--verifier verify2` relies on Rust instead of Lean; `--verifier both` cross-checks both). |

---

## Appendix D: Prototype Status (Today's Commands vs. This Guide)

The table below maps each step of this guide to what runs in this repository today and what remains
on our roadmap.

| Target workflow in this guide | Status today (December 2026) | Exact command that runs today |
|---|---|---|
| Canonical `<52-char-hash>.ocl` extraction + glossary split + hash-filename check | **Working today** (`lang/ode_canon.py`, `lang/ode2_ocl.py`) | `python3 lang/ode_tool.py canon program.ode --fn name --target x86_64 --out-dir /tmp` |
| Hash-bound ELF `.o` (`ode_<52>` symbol + embedded `.ode.ocl` + separate `.proof`) | **Working today** for single-function and multi-function ELF `.o` bundles (`lang/ode_audit.py`) | `python3 lang/ode_tool.py pack program.ode --fn name --target arm64 --out /tmp/u.o --proof /tmp/u.proof` |
| Binary-first `ode audit` (100% `.text` & symbol coverage across exported + `STB_LOCAL` functions, rejects hooks/extra sections/external symbols/non-NOP gaps/shadowing/spoofed `<hash>.ocl`, runs `odeverify`, standalone Rust `ode-verify2`, or `--verifier both`) | **Working today** for single- and multi-function ELF `.o` bundles (`lang/ode_tool.py audit`) | `python3 lang/ode_tool.py audit /tmp/u.o --proof /tmp/u.proof --expect-contract yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra --verifier both --show-contract` |
| Concrete `.ocl` vector tests (`ode spec-test`) | **Working today** (`lang/ode_tool.py spec-test`) | `python3 lang/ode_tool.py spec-test /tmp/<52-char-hash>.ocl --call f0 --arg "[0, 7]"` |
| Multi-function `.o` bundles with local Ode callees & `calling { preserves_all }` | **Working today** — pure-Python ELF64 merger (`ode_audit.merge_elf_objects`), verified on `paper/examples/quad.ode` and `std/xxh64.ode` callers | `python3 lang/ode_tool.py pack paper/examples/quad.ode --fn quad --target arm64 --verifier both --out /tmp/q.o --proof /tmp/q.proof` |
| Cross-platform binary decoding (Mach-O, COFF) | `ode_audit.py` and `statement.py` decode **ELF `.o`** today (x86-64 & AArch64) | On macOS Mach-O / Windows COFF builds, compare linked `.text` instruction bytes against the verified ELF `.o` |
| Pure Ode 2.0 single source format | **Live across the entire repository** — all pre-2.0 parsers, emitters, and legacy `.spec` paths have been removed | Pass any Ode 2.0 `.ode` file directly to `ode_tool.py canon`, `check`, `advise`, or `pack` |

### Where to go next

- The Ode Language Report: [`paper/ODE.pdf`](../paper/ODE.pdf)
- Practitioner's Quickstart: [`paper/quickstart.pdf`](../paper/quickstart.pdf) / [`docs/QUICKSTART.md`](QUICKSTART.md)
- Verified catalog across x86-64 and AArch64: [`CATALOG.md`](../CATALOG.md)
