# Proposal: Checked Projection Bounds and Fixed-Layout Proof Reuse

**Status:** Proposal (surfaced by Crucible 11 Step 9 post-mortem, clusters `arith_need_entail_5bc0dff8` and passing-code recomputation analysis).
**Target modules:** `proof-core/Core.lean` (`FnDecl`, `symCallPlain`), `proof-core/verify2-rs/src/calls.rs`, `lang/ode_unified.py`.

## Motivation

Crucible 11 surfaced two closely related contract-boundary friction patterns across real-world crypto and codec tasks:

1. **Packed-return projection bounds (`arith_need_entail_5bc0dff8`):** In `zstd_frame_decode` (Astra `arm64` prompt R5), a helper returned a bit-packed scalar `pos * 512 + n` (`below ...`) where the low field `n = ret % 512` was bounded by `n <= 256` inside the helper, yet the caller only received the coarse width bound `n < 512` from `% 512` and failed its `returns ... below 258` obligation. Because a helper contract has only one `below K` bound on the full return scalar, callers had to run a separate `walk_length` pass just to recover the tight bound `n < 258`.
2. **Multi-word result recomputation:** Both Crucible 11 passing solutions repeated whole traversals to obtain multiple scalar outputs from a single logical computation:
   - `x25519` (Astra `arm64` prompt R5) invoked the full 255-step Montgomery ladder 32 times and field inversion 16 times per scalar multiplication because each `result_word(i)` helper returned one scalar limb at a time.
   - `zstd_frame_decode` (Astra `x86_64` prompt R5) walked the block chain separately for length bounds, byte materialization, and XXH64 checksum lanes.

## Proposed Options (Ranked by Meter Cost)

### Option A — Same-Language Pilot First (Meter 1: 0, Meter 2: 0)
Before extending the verifier, test whether existing fixed-size local stack buffer contracts (`out: 32 bytes` / `out: 256 bytes` with `ensures out = f(...)` and `buf[i]` / `buf.u64(i)` read-back) already eliminate recomputation in `x25519` (one ladder writing a 40-byte limb state buffer, one inversion writing 32 bytes) and `zstd_frame_decode` (one block-materialization pass feeding both output and checksum lanes). Measure native call counts, instruction counts, proof size, and dual verification time.

### Option B — Checked Return Postcondition Clause (If Option A Needs Scalar Projections)
Allow a helper contract to attach one checked linear postcondition on its return value `result` (e.g. `ensures result % M < B` or a named projection `returns packed(a, b) with b < 258`):
- **Producer obligation:** proved at every `ret` path of the callee via existing `entail`.
- **Caller import:** injected as one linear fact into `s.facts` after `symCallPlain` (matching existing `ret_below` soundness in `Core.lean` and `verify2-rs`).
- **Meter cost:** small (Meter 1: 1 optional contract clause; Meter 2: ~30 lines each in `Core.lean`/`Sound.lean` and `verify2-rs/src/calls.rs`, zero new axioms).

## Recommendation

Execute Option A first on `x25519` and `zstd_frame_decode` to establish a zero-Meter baseline. Only open a formal `Core.lean` PR for Option B if Option A exposes a concrete missing buffer-view or projection rule that cannot be expressed cleanly via existing fixed-size `buf` contracts.
