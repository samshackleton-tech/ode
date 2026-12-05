# Pre-Registration: `crucible2-chacha20-poly1305-selfload-c170` (Ode Crucible Run 2)

- **Run ID:** `crucible2-chacha20-poly1305-selfload-c170`
- **Protocol:** Step 3 of *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), following Crucible Run 1 (`crucible1-chacha20-poly1305-selfload-c166`), Step 4–8 fixes (Commit `0a4afd59`), Step 9 residual RCA fix (Commit `2684a39a`, alpha-equivalent spec `def`/`const` unification across imported modules), and Crucible Run 2 Steps 1–2 (Audits 38 & 39 fixes, Commit `c474fe68`).
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible2-chacha20-poly1305-selfload-c170.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible1-chacha20-poly1305-selfload-c166.json` (`0/8` strict passes)
- **Hypotheses:**
  1. Preserving explicit `stack var` storage across `inline fn` calls (Commit `0a4afd59`) eliminates the `arg_r2` register-exhaustion rounds observed on `gpt-6.2-sol` R1/R4 in Crucible Run 1.
  2. Alpha-equivalent spec `def`/`const` unification (Commits `2684a39a`, `c474fe68`) allows callers to import `std/chacha20.ode` and `std/poly1305.ode` directly without unfolding 20 ChaCha20 rounds.
  3. Setting `effort_by_model: {"qwen/qwen4-max": "low"}` + retrying transient mid-stream OpenRouter SSE server errors (Commit `0a4afd59`) eliminates `qwen4-max`'s 32,768-token reasoning exhaustion and `gpt-6.2-sol` R2 stream drops.
  4. Comparing `exp_selfload` vs. `exp_prompt` cleanly across both models with batched `LOAD` guidance tests on-demand self-loading vs. upfront prompt injection.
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
- `paper/EXPERIMENTS/suites/crucible2-chacha20-poly1305-selfload-c170.json`: `90fb07d14ab79384...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode`: `c27df21e69505495...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c`: `0703074c4341cffe...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify`: `dcfc09bb948b8396...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `e4c47ab2d6242aaf...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
