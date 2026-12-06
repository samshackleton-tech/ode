# Pre-Registration: `crucible4-chacha20-poly1305-selfload-c178` (Ode Crucible Run 4)

- **Run ID:** `crucible4-chacha20-poly1305-selfload-c178`
- **Protocol:** Step 3 of *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), following Crucible Run 3 (`crucible3-chacha20-poly1305-selfload-c175`, `0/8`), Step 4/7/8 fixes (Commit `271643c8`), and Crucible Run 4 Steps 1–2 (Audits 42 & 43 fixes, Commit `9d217782`).
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible4-chacha20-poly1305-selfload-c178.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible3-chacha20-poly1305-selfload-c175.json` (`0/8` strict passes)
- **Hypotheses:**
  1. Documenting `std/chacha20.ode` (`chacha20_block`, `cc_ks_byte_fn`) and `std/poly1305.ode` signatures plus local-`buf` byte-ensuring call symmetry (`callB` + `FrameRun` dynamic `buf[i]` tracking) in `docs/QUICKSTART.md` (`3,493` words, 0 task leakage) lets cOders compose `std/chacha20.ode` directly into local `buf ks[64] align 16` instead of spending all 5 rounds re-implementing 20-round ChaCha20 from scratch.
  2. Suppressing secondary-probe (`_check_extra`) budget-exhaustion false positives in `proof-core/prove.py` eliminates misleading mid-proof `need entail` diagnostics on valid functions in `also, other functions...`.
  3. Honoring `effort_by_model: {"qwen/qwen4-max": "none"}` in `paper/EXPERIMENTS/run_suite.py` eliminates `qwen/qwen4-max`'s 8/8 zero-content 32,768-token reasoning truncations, cutting wall-clock time from 11.5 m to ~6 m and allowing `qwen4-max` to emit full verified `.ode` attempts.
- **Matrix (8 cells total):**
  - **Task:** `chacha20_poly1305` (RFC 8439 AEAD seal, constant-time `trace depends on mn, an, knn`)
  - **Models (2):** `openai/gpt-6.2-sol` (`effort=medium`), `qwen/qwen4-max` (`effort=none`)
  - **Targets (2):** `x86_64`, `arm64`
  - **Experience arms (2, identical zero-leakage `experience/v3/` packs):** `exp_prompt`, `exp_selfload`
- **Fixed parameters:** `max_rounds = 5`, `max_truncations = 2`, `max_tokens = 32768`, `effort = medium` (`effort_by_model = {"qwen/qwen4-max": "none"}`), `temperature = 0.2`, `api_timeout = 540`, `hedge_after = 0`, `workers = 8`, `max_usd = 10.00`.
- **Dry-run reference control (passed prior to any paid call):**
  - `chacha20_poly1305` `x86_64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions)`, native: `NATIVE_PASS 54/54`.
  - `chacha20_poly1305` `arm64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions)`.
- **Rules:** No retries of failed proofs; no dropping or adding cells after seeing outcomes; dual verification (`odeverify` + `ode-verify2`) + native execution required for every strict pass.

## Pinned Artifact Digests (BLAKE3-256 hex, captured from `--dry-run`)
- `docs/QUICKSTART.md`: `7d5deb58ebcabe26...`
- `paper/EXPERIMENTS/run_suite.py`: `cae0ce37c879d999...`
- `paper/EXPERIMENTS/suites/crucible4-chacha20-poly1305-selfload-c178.json`: `8749d0be91ac79ed...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode`: `c27df21e69505495...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c`: `0703074c4341cffe...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify`: `1b9014464324012c...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `898b42c577de87aa...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
