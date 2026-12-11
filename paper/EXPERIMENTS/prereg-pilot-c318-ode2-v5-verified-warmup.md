# Pre-Registration: Commit 318 Validation Pilot (`pilot-c318-ode2-v5-verified-warmup`)

- **Date (UTC):** 2026-12-11
- **Codebase commit:** `1841b2ecefe22242b8f150b55dd1aefd17244843` (Commit 317) + this Commit 318 (`experience/v5-ode2` upgrade + pre-registration)
- **Run ID:** `pilot-c318-ode2-v5-verified-warmup`
- **Experience directory:** `paper/EXPERIMENTS/experience/v5-ode2`
- **Design:** 12-cell targeted validation pilot — 2 models (`openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`) × 3 hard tasks (`x25519`, `zstd_frame_decode`, `zstd_huffman_literals`) × 2 targets (`x86_64`, `arm64`) × 1 arm (`exp_selfload`), 5 rounds per cell, both verifiers (`odeverify` + `ode-verify2`), native C oracle (`50/50`, `26/26`, `56/56`) on Linux x86-64 and Apple Silicon arm64.
- **Estimated cost & budget:** `~$12.50` from Standing Experiment Budget (`$1,135.89 / $1,600.00` spent prior to launch, `$464.11` remaining); `$0.00` Fresh-Context Audit Budget (kept at `$98.15 / $100.00`).

## Changes Under Test (Commits 317–318 vs. Commit 316 `pilot-c316-ode2-post-t-each` Baseline)

1. **Commit 317 (`1841b2e`):** Straight-line trunk `base` advancement across early-return guards (`Core.lean`, `SoundTop.lean`, `ProveMain.lean`, `verify2-rs/src/verify.rs`), enabling local `FrameRun` buffers filled with trunk-computed arguments to survive downstream `join invariant` diamonds; plus Ode 2.0 `frame var` diagnostic cleanup and `"a part of a list: not here yet"` classification (`0` `other`).
2. **Commit 318 (this commit — `experience/v5-ode2`):** Offline comparison of Crucible 18 (`8/36` strict on `v3`) vs. Pilots C311/C316 (`0/12` on `v5-ode2`) identified three missing zero-leakage architectural principles and substantial verified examples:
   - Restored exact-spec helper boundaries (`ensures result == spec.<exact_name>(...)` with tight `-> u64<0..B>` scalar bounds), scalar-returning helper preference over `&out Struct` for bounded values/0-1 flags, direct validity checks on rejecting paths (`if valid == 0`), and suffix-recursion scan invariants (`spec.f(src) == spec.f_from(src, i)`).
   - Replaced toy 20-line warmup examples with live dual-verified (`odeverify` + `ode-verify2`, x86-64 + arm64) pure Ode 2.0 `utf8_valid` and multi-helper `tlv_valid` alongside `xxh64_primitives` and `pair_combine_struct_frame` (100% zero task leakage).

## Matched Baseline & Pre-Registered Hypotheses

- **Matched baselines:**
  - `pilot-c311-ode2-struct-chain` (Commit 312, identical 12-cell slice): `0/12` strict passes (`$13.01`, `8.1m`).
  - `pilot-c316-ode2-post-t-each` (Commit 316, identical 12-cell slice): `0/12` strict passes (`$12.38`, `6.6m`).
  - Crucible 22 matched 12-cell `exp_selfload` slice (Commit 306): `1/12` strict passes (`zstd_frame_decode__gpt-6.2-astra__arm64`).
- **H1 (Strict pass breakthrough):** Live strict dual-verified + native passes jump from `0/12` (C311/C316) to **`>= 2/12`**, with strict passes on both `x86_64` and `arm64`.
- **H2 (Zero regressions on hygiene & parity):** `0` `other` failure categories, `0` output-token truncations, `0` Lean-vs-Rust verifier disagreements, and `6/6` reference controls green on `--dry-run --no-ref-cache`.
- **Falsification criterion:** If strict passes remain `<= 1/12`, stop running pilots and inspect why pure Ode 2.0 candidates still diverge from Crucible 18's passing `x25519` / `zstd_frame_decode` structures (`git show` side-by-side comparison of C18 passing code vs. C318 R5 code).
