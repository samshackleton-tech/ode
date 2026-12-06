# Pre-Registration: `crucible3-chacha20-poly1305-selfload-c175` (Ode Crucible Run 3)

- **Run ID:** `crucible3-chacha20-poly1305-selfload-c175`
- **Protocol:** Step 3 of *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), following Crucible Run 2 (`crucible2-chacha20-poly1305-selfload-c170`, `0/8`), Step 4–9 fixes (Commit `ffec6351`: exact call-arity checks & stack-budget hint accuracy), Commit `25ca1f69` (`callB` local stack `buf` symmetry + `FrameRun` dynamic byte reads in Lean + full soundness + Rust `verify2-rs`), and Crucible Run 3 Steps 1–2 (Audits 40 & 41 fixes, Commit `4b40987e`).
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible3-chacha20-poly1305-selfload-c175.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible2-chacha20-poly1305-selfload-c170.json` (`0/8` strict passes)
- **Hypotheses:**
  1. Allowing byte-ensuring calls (`symCallB`, e.g., `std/chacha20.ode`'s `chacha20_block`) to write directly into a caller's local stack buffer (`buf block[64] align 16`) with `FrameRun` constant & loop-carried dynamic byte reads (Commits `25ca1f69`, `4b40987e`) removes the exact root-cause blocker that stopped `gpt-6.2-sol` in Crucible Run 2 (`refused: a called function is given to write what is not whole words of a run this function may write`).
  2. Exact call-arity checking and accurate stack-budget hints (Commit `ffec6351`) eliminate misleading diagnostics on callers combining `std/chacha20.ode` and `std/poly1305.ode`.
  3. Holding `docs/QUICKSTART.md`, task spec/harness, and zero-leakage `experience/v3/` packs identical to Run 2 isolates the causal impact of Commits `ffec6351`, `25ca1f69`, and `4b40987e`, while comparing `exp_prompt` vs. `exp_selfload` cleanly across both models and both ISAs.
- **Matrix (8 cells total):**
  - **Task:** `chacha20_poly1305` (RFC 8439 AEAD seal, constant-time `trace depends on mn, an, knn`)
  - **Models (2):** `openai/gpt-6.2-sol` (`effort=medium`), `qwen/qwen4-max` (`effort=low`)
  - **Targets (2):** `x86_64`, `arm64`
  - **Experience arms (2, identical zero-leakage `experience/v3/` packs):** `exp_prompt`, `exp_selfload`
- **Fixed parameters:** `max_rounds = 5`, `max_truncations = 2`, `max_tokens = 32768`, `effort = medium` (`effort_by_model = {"qwen/qwen4-max": "low"}`), `temperature = 0.2`, `api_timeout = 540`, `hedge_after = 0`, `workers = 8`, `max_usd = 10.00`.
- **Dry-run reference control (passed prior to any paid call):**
  - `chacha20_poly1305` `x86_64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions)`, native: `NATIVE_PASS 54/54`.
  - `chacha20_poly1305` `arm64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions)`.
- **Rules:** No retries of failed proofs; no dropping or adding cells after seeing outcomes; dual verification (`odeverify` + `ode-verify2`) + native execution required for every strict pass.

## Pinned Artifact Digests (BLAKE3-256 hex, captured from `--dry-run`)
- `docs/QUICKSTART.md`: `3ff60a4fe1e84031...`
- `paper/EXPERIMENTS/run_suite.py`: `772bd5e1ea1d9fa6...`
- `paper/EXPERIMENTS/suites/crucible3-chacha20-poly1305-selfload-c175.json`: `6624b7876ea99c48...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode`: `c27df21e69505495...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c`: `0703074c4341cffe...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify`: `1b9014464324012c...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `898b42c577de87aa...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
