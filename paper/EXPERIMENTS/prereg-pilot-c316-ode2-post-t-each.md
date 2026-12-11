# Pre-Registration: Commit 316 Validation Pilot (`pilot-c316-ode2-post-t-each`)

- **Date (UTC):** 2026-12-11
- **Codebase commit:** `7d3b2b9855572c87fae5055677def044bb505dc3` (Commit 315) + this pre-registration commit (Commit 316)
- **Run ID:** `pilot-c316-ode2-post-t-each`
- **Experience directory:** `paper/EXPERIMENTS/experience/v5-ode2`
- **Design:** 12-cell targeted validation pilot — 2 models (`openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`) × 3 hard tasks (`x25519`, `zstd_frame_decode`, `zstd_huffman_literals`) × 2 targets (`x86_64`, `arm64`) × 1 arm (`exp_selfload`), 5 rounds per cell, both verifiers (`odeverify` + `ode-verify2`), native C oracle (`50/50`) on both Linux x86-64 and Apple Silicon arm64.
- **Estimated cost & budget:** `~$13.00` from Standing Experiment Budget (`$1,123.51 / $1,600.00` spent prior to launch, `$476.49` remaining); `$0.00` Fresh-Context Audit Budget (kept at `$98.15 / $100.00`).

## Changes Under Test (Commits 313–315 vs. Commit 312 `pilot-c311-ode2-struct-chain` Baseline)

1. **Commit 313 (`24dc294`):** `frameArgOf` (`Core.lean`, `SoundCallW.lean`, `verify2-rs/src/calls.rs`) resolves `len(buf)` for input regions and local sequences, and `ode2_lower.py` emits direct comprehensions for 1-field structs (`struct Status { valid }`) and `y.len` arguments without redundant `__ode2_elem_*` wrappers. Replaying Astra's saved pilot C311 x86-64 `zstd_frame_decode` candidate verbatim turned `FAIL` into `VERDICT: shown` (Lean + Rust) + `NATIVE_PASS 50/50`.
2. **Commit 314 (`76c5316`):** Pointwise `t each` mode in `symEnsureRangeEquiv` (`Core.lean`, `SoundList.lean`, `verify2-rs/src/verify.rs`, `prove.py`), enabling functions that fill small fixed-size `struct` outputs (`<= 32` elements) via a helper call after a loop with per-field concrete invariants (or heterogeneous per-field `ensures`) to verify without requiring a single universal index proof. Replaying Astra's saved pilot C311 arm64 `x25519` `times` function verbatim turned `FAIL` (3,164 queries / 40M solver steps) into `< 1 s` `shown`.
3. **Commit 315 (`7d3b2b9`):** Pure forwarding `spec fn` alias pre-collapse (`fwd_wraps`: `nxt.count > count and nxt.held == held` at `opened == 0`) in `prove.py`, plus refreshed zero-leakage `v5-ode2` `field_notes` covering `&Struct` chaining, read-only pre-loop `frame var` survival, uniform `u16`/`u32` struct fields for small flags/counts, `== 1` / `!= 1` 0/1 flag checks, pure `spec fn` `let`, and linear `for` upper bounds.

## Matched Baseline & Pre-Registered Hypotheses

- **Matched baselines:**
  - `pilot-c311-ode2-struct-chain` (Commit 312, identical 12-cell slice): `0/12` strict passes (`$13.01`, `8.1m`, `0 other`, `0` truncations).
  - Crucible 22 matched 12-cell `exp_selfload` slice (Commit 306, `astra` + `sol` × 3 tasks × 2 targets): `1/12` strict passes (`zstd_frame_decode__gpt-6.2-astra__arm64`).
- **H1 (Strict pass lift):** Live strict passes (dual-verified by both Lean `odeverify` and Rust `ode-verify2` + `NATIVE_PASS 50/50`) increase from `0/12` (C311 pilot) and `1/12` (C22 matched slice) to **`>= 2/12`**, with at least one strict pass on `x86_64` and at least one on `arm64`.
- **H2 (Zero regressions on tool hygiene):** `0` `other` failure categories, `0` output-token truncations, `0` Lean-vs-Rust verifier disagreements, and `6/6` dual-verified + native reference controls on `--dry-run --no-ref-cache`.
- **Falsification criterion:** If strict passes remain `<= 1/12`, inspect every near-miss `r5.diag.txt` and `r5.ode` offline (`$0` API spend) to classify whether residual blockers are (a) remaining verifier/prover completeness gaps or (b) task-architecture complexity requiring better decomposition/experience notes before running a full 36-cell Crucible 23.
