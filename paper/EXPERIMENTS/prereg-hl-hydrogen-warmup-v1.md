# Pre-Registration: `hl-hydrogen-warmup-v1`

- **Run ID:** `hl-hydrogen-warmup-v1`
- **Purpose:** Evaluate `google/gemini-4-hydrogen` (`$1.50/M` in, `$7.50/M` out — 5.3× cheaper than `openai/gpt-6.2-astra`) as the replacement third model in `DEFAULT_FAST_MODELS` on the 4 strictly disjoint warmup tasks (`utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`), measuring latency, cost, and Ode pass rate while producing its private self-distilled warmup experience pack (`experience/v3/google-gemini-4-hydrogen` / `gemini-4-hydrogen.json`).
- **Base toolchain commit:** `f6eee428a46cdddd7e2427cac6df54e5ab4ba181` (post-Commits 145–146: `inline fn` `N u32`, callee-aware straight-line `cyc/B` suppression, updated `classify_failure`, bounded secondary `_check_extra` caps, and flat associative/commutative/cancelling XOR normalization).
- **Tasks (4, strictly disjoint from all 13 held-out evaluation tasks):** `utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`.
- **Models (1):** `google/gemini-4-hydrogen` (`effort="medium"`, `max_tokens=65536`, `max_rounds=5`, `opt_rounds=0`, `max_truncations=2`, `hedge_after=45s`, `api_timeout=360s`).
- **Targets (2):** `x86_64`, `arm64`.
- **Total cells:** 8 (4 tasks × 1 model × 2 targets, LPT scheduled).
- **Spend ceiling:** `$10.00` USD (hard budget guard).
- **Dual verification & native execution:** Every passing cell requires `odeverify` (`shown`), `ode-verify2` (`shown`), and real-silicon native execution on matching architecture (`x86_64` locally, `arm64` via Apple Silicon relay).
- **No cherry-picking:** No retries on failed proofs; no dropping or adding cells after inspecting outcomes.

## Frozen SHA-256 Digests

- `SYSTEM_PROMPT`: `cc56c06fdcd2b0adb724b5183068e60d42d676fdde1554405d3fe5f1e8251f93`
- `docs/QUICKSTART.md`: `074808040548d8a45c83337d1a7d8394d24e93108bad4bfbd6161579840e8571`
- `paper/EXPERIMENTS/suites/hl-hydrogen-warmup-v1.json`: `cae88083b4dde7d0c04f64edb10833c073e088f6521b433b409302988e1d5aee`
- `proof-core/.lake/build/bin/odeverify`: `72e4b6ebdb02717f757f3d3cf2d6e67cc38aaefb6ef04618a73b70302979492a`
- `proof-core/verify2-rs/target/release/ode-verify2`: `30ac76000ca97e0e9c27e839eb7a43b59426719107c3df56ba6af5da241d3c68`

## Dry-Run Control

All 8 reference controls (`utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512` × `x86_64` / `arm64`) passed `odeverify`, `ode-verify2`, and native `x86_64` execution cleanly prior to launch.
