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

## Acceptance Plan (if approved)

1. Implement Option 2 (or Option 1 if smaller Meter 2 is preferred) in both `proof-core/Core.lean` (+ `Sound*.lean`, zero open proof holes, zero heartbeat overrides, all 11 theorems preserved) and `proof-core/verify2-rs`.
2. Add dual-ISA, dual-verifier unit tests:
   - Positive: 4 aligned `out.u64(0..24) := ...` stores proving a 32-byte `[... for i in 0..32]` `ensures`, and 8 aligned `out.u32(...)` stores proving a 32-byte `ensures`.
   - Negative: missing one word (`out.u64(16)` omitted -> `refused`), wrong byte value -> `refused with a proof`, misaligned/out-of-bounds store -> `refused`.
3. Replay both saved Crucible 13 R5 candidates (`x25519__gpt-6.2-astra__arm64__exp_selfload.r5.ode` and `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload.r5.ode`) and record whether they clear `finish` / `emit_bytes` and pass dual verification + native execution.
4. Refresh `paper/facts.json` and verify `paper/test_paper.py` 11/11 GREEN.
