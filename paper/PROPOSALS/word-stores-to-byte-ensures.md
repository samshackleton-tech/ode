# Proposal: Aligned `.u32`/`.u64` Stores to Byte-List `ensures` Contracts

## Motivation

In Crucible 13 (`crucible13-huff-x25519-zfd-c256`), `place_error` surged from 5 to 19 rounds (`+14`), and **six** of those rounds — including two Round-5 final failures across two distinct tasks (`x25519__gpt-6.2-astra__arm64__exp_selfload.r5`, `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload.r5`, plus four Sol X25519 rounds) — failed with:

```
refused: a place: a byte of the run is not known written (run out, offset 0, phase ensures-return)
```

even though the functions wrote every byte of `out` with four straight-line aligned `out.u64(0..24) := ...` (or `out.u64(j*8) := 0`) stores.

## Root Cause

In `proof-core/Core.lean:2741-2786` (mirrored in `proof-core/verify2-rs/src/step.rs:430-449`), a 4-byte or 8-byte store to output run `w` at offset `o` chooses between byte mode (`symStoreBytes`, writing into `s.wrote`) and word mode (`symStore4`/`symStore8`, writing into `s.wroteW`) via:

```lean
def storeByteMode (s : Sym) (w : Nat) (o : Row) : Bool :=
  !(s.wroteW.any (fun e => e.1 == w)) &&
  match Lin.isConst o with
  | some c => c % 4 != 0 || s.wrote.any (fun e => e.1 == w) ||
              (match s.range with | some rg => rg.w == w | none => false)
  | none => true
```

When a function writes its first store to `out` at offset `0` with `.u32` or `.u64` (no prior 1-byte store and no active loop `writes` range), `storeByteMode` returns `false`, so all aligned word stores go into `s.wroteW` and `s.wrote` stays empty. At `return`, `checkEnsure` checks `ensures out = bytes_fn(...)` via `symEnsureBytesW` (which succeeds only when the spec evaluates to 32-bit word IDs) and then falls back to `filled` (`Core.lean:3681-3692`), which inspects **only** `s.wrote` — refusing byte 0 even though every 32-bit word of `out` is verified in `s.wroteW`.

## Options

### Option 1 (Recommended — minimal, zero new soundness surface): Contract-aware `storeByteMode`

Let `storeByteMode` accept `ctx : Ctx` and return `true` when `ctx.contract.ensures` has a byte-list postcondition (not `ensuresw`) on run `w` and the store is not a `words` / `in-out` word run (`out` has byte-mode contract semantics).

- **How it works:** When `out` has an `ensures out = ...` byte-list contract (not `ensuresw`), `symStoreBytes` immediately decomposes each 4- or 8-byte store into little-endian bytes in `s.wrote` using the **existing** proved `pushStoreBytes` / `symStoreBytes` machinery (`Core.lean:2720-2740`).
- **Soundness:** Zero new memory-representation bridging lemmas — `symStoreBytes` is already proved sound in `SoundStep.lean` and already mirrored in `verify2-rs/src/step.rs`! The only soundness condition is ensuring `out` is not read back as `wroteW` (`in-out` runs already use `ensuresw` / word mode and keep `storeByteMode = false`).
- **Meter 1:** `0` (no new syntax, no new EBNF productions, no new proof tokens).
- **Meter 2:** `~+6` lines in `Core.lean`, `~+6` lines in `verify2-rs/src/step.rs`, `~0` lines in `Sound*.lean` (reuses `symStoreBytes` soundness verbatim).
- **Trade-off:** Functions with `ensures out = bytes_fn(...)` that use `symEnsureBytesW` (which checks `wroteW` directly for `bytes_of(words)`) must keep word mode when `ensures` is `ensuresw` or `bytes_of(...)`; `ctx.contract.ensures` distinguishes `ensures` vs `ensuresw` cleanly.

### Option 2 (Fallback read in `filled` / `wroteAt`): Derive byte `i` from `wroteW` at `return`

Keep `storeByteMode` as-is, and extend `wroteAt` / `filled` (Lean + Rust) so when `(w, o)` is absent from `s.wrote` and `o = 4*k + r` (`0 <= r < 4`), it reads word `(w, 4*k)` from `s.wroteW` and extracts byte `r` via `symDivByte` / `(word / 256^r) % 256`.

- **Soundness:** Requires new `SoundList.lean` lemma connecting `wroteW` little-endian 32-bit word invariants to byte-level `mem` reads in `filled` (both `Core.lean` and `verify2-rs`).
- **Meter 1:** `0`.
- **Meter 2:** `~+25` lines in `Core.lean`, `~+40` lines in `SoundList.lean`, `~+25` lines in `verify2-rs/src/verify.rs`.
- **Advantage:** Preserves fast `symEnsureBytesW` word-level checking when the spec evaluates to words, while seamlessly proving byte-list `eachOf` contracts when `symEnsureBytesW` does not apply!

## Dual-Wirth Review

A 4-auditor zero-history Niklaus Wirth review (`$0.6179`: 2 Delta-Aware seeing `b2ebe0de..6d895a82` + live Lean/Rust code + Quickstart, and 2 Fresh Cold-Room seeing zero history + live Lean/Rust code + Quickstart + `paper/ode.typ`, across `anthropic/claude-sonnet-5.5` and `openai/gpt-6.2-sol`) audited this proposal before implementation.

### Unanimous 4/4 Critiques of the Initial Draft
1. **Naive Option 1's discriminator was wrong:** `symReturnBody` (`Core.lean:4719`) runs `symEnsureBytesW` over plain `ctx.contract.ensures` *before* `symEnsure`, so distinguishing `ensures` from `ensuresW` alone is not enough — a `callB` contract whose `ensures` evaluates via `weval` to `.wbytes ids` still needs `wroteW`, and `in-out` runs read back from `wroteW`.
2. **Naive Option 2's scope and cost were larger than estimated:** patching only `filled` omits `symEnsureRange` (`wroteTailCount`/`wroteHeadCount` scan `s.wrote` before `filled`) and the explicit-list `written` path, while widening global `wroteAt` leaks into `keepWrote` and loop invariants. Moreover, `wroteW` stores term IDs (`Nat`), not linear `Row`s.
3. **Delete the Quickstart gotcha:** teaching users about internal `wrote` vs `wroteW` selection violates WWWD.
4. **Tighten the negative tests:** misaligned stores are already allowed in byte mode when in bounds (test bounds/alignment per op), and a wrong byte yields `refused` (not necessarily `refused with a proof` unless the refuter fires).

### 2-vs-2 Architectural Split & Decisive Code Check
- **Claude Sonnet 5.5 (Delta + Fresh) — Path A (Refined Option 1: `byteContract`):** Decide byte mode deterministically from the run's contract using the same syntactic predicate `symEnsure` already routes on (`isByteEnsureValue`: explicit `.list`, `.each`, or `.call f _` where `f` is a non-`own` def whose body is `.each _ _ 0 hi` (`hi >= 0`) or `.list _`), restricted strictly to write-only runs (`!inouts`, `!fixeds`, no `ensuresW`), keeping `!(s.wroteW.any ...)`. Zero new soundness lemmas, zero `Sound*.lean` changes, and fixes `.u64`-then-`.u8` mixed-width order dependence too.
- **GPT-6.2-Sol (Delta + Fresh) — Path B (Return-Local Byte View):** Keep store dispatch contract-independent and project bytes from `wroteW` at return across `filled`, `written`, and `wroteTailCount`/`wroteHeadCount`.
- **Decisive ground-truth check (`Core.lean:1063` & `Core.lean:2698`):** `valOfTerm` already exists, **but** `symStore8` interns the low half of a 64-bit row `x` as `Node.atom x` (`isWord32Row = false`), so `valOfTerm` allocates an opaque variable with no linear equality tying it back to `x % 2^32`. Thus Path B fails on non-constant 64-bit stores like `X25519_R5` unless `symStore8` / `wroteW` are also redesigned to carry remainder rows. Path A calls `symDivByte` directly on `x` with zero soundness growth (`Sound*.lean = +0`).

### Approved Decision: Path A (`byteContract`)
Implemented Path A (`isByteEnsureValue` + `byteContract` inside `storeByteMode`) identically in `proof-core/Core.lean` and `proof-core/verify2-rs/src/step.rs` (zero edits to `Sound*.lean`, all 11 Lean theorems preserved verbatim), deleted the Quickstart word-mode gotcha, and verified both saved Crucible 13 R5 candidates clear `finish` / `emit_bytes`.

## Acceptance Plan (Completed)

1. Implement Path A (`byteContract`) identically in `proof-core/Core.lean` (zero open proof holes, zero heartbeat overrides, all 11 theorems preserved with zero `Sound*.lean` edits) and `proof-core/verify2-rs/src/step.rs`.
2. Add dual-ISA, dual-verifier unit tests (`proof-core/test_word_store_bytes.py`):
   - Positive: 4 aligned `out.u64(0..24) := ...` storing symbolic 64-bit values into a 32-byte `eachOf` `ensures`, 8 aligned `out.u32(...)` into a 32-byte `eachOf` `ensures`, aligned `out.u64(0)` into an explicit list literal `ensures`, and mixed `out.u64(0)` followed by `out[8]` on a byte-list output.
   - Negative: missing one word (`out.u64(16)` omitted -> `refused` by both verifiers), wrong byte value -> `refused` by both verifiers, out-of-bounds store -> `refused` by both verifiers, plus `in-out` word read-back regression check.
3. Replay both saved Crucible 13 R5 candidates (`x25519__gpt-6.2-astra__arm64__exp_selfload.r5.ode` and `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload.r5.ode`) and record exact outcomes.
4. Remove the word-mode gotcha from `docs/QUICKSTART.md` and `paper/quickstart.typ`, rebuild `paper/quickstart.pdf`, refresh `paper/facts.json`, and verify `paper/test_paper.py` 11/11 GREEN.
