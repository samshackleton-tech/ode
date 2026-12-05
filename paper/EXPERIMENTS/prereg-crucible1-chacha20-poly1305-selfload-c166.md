# Pre-Registration: `crucible1-chacha20-poly1305-selfload-c166` (Ode Crucible Run 1)

- **Run ID:** `crucible1-chacha20-poly1305-selfload-c166`
- **Protocol:** Step 3 of *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), following Step 1 (Audit 36 bug fixes, Commit `980ef7b0`) and Step 2 (Audit 37 simplicity & consistency fixes, Commit `980ef7b0` + `run_suite.py` fixes).
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible1-chacha20-poly1305-selfload-c166.json`
- **Baseline:** `paper/EXPERIMENTS/results-hl-experienced-v4-chacha20-poly1305-c162.json` (`0/4` strict passes before Commits 163–166)
- **Hypothesis:**
  1. Fixing all three `v4-c162` toolchain bugs (Commit 163 `spec_fuel_proof` + grouped `stack(...)` buffer params, Commit 164 8-byte x86-64 ABI stack alignment, Commit 165 arm64 leaf pool) plus Audit 36/37 fixes (Commit 166) removes the toolchain blockers observed in `v4-c162`.
  2. Letting cOders load their own zero-leakage experience files on demand (`exp_selfload`: compact 10-line index + `LOAD <filename>`, up to 3 non-consuming load turns) eliminates upfront prompt bloat vs. monolithic `v3` prompt injection (`exp_prompt`) while still giving access to both `field_notes.md` and verified warmup `.ode` files.
- **Matrix (8 cells total):**
  - **Task:** `chacha20_poly1305` (RFC 8439 AEAD seal, `0..128` B plaintext + `0..64` B AAD, constant-time `trace depends on al, pl`)
  - **Models (2):** `openai/gpt-6.2-sol`, `qwen/qwen4-max`
  - **Targets (2):** `x86_64`, `arm64`
  - **Experience arms (2, strictly identical zero-leakage `experience/v3/` packs):**
    - `exp_prompt`: full `v3` experience pack injected into initial prompt
    - `exp_selfload`: compact index of `field_notes.md` + `examples/*.ode` with on-demand `LOAD <filename>` turns
- **Fixed parameters:** `max_rounds = 5`, `max_truncations = 2`, `max_tokens = 32768`, `effort = medium`, `temperature = 0.2`, `api_timeout = 540`, `hedge_after = 0` (zero hedging), `workers = 8`, `max_usd = 10.00`.
- **Dry-run reference control (passed prior to any paid call):**
  - `chacha20_poly1305` `x86_64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions)`, native: `NATIVE_PASS 54/54`.
  - `chacha20_poly1305` `arm64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions)`.
- **Rules:** No retries of failed proofs; no dropping/adding cells after seeing outcomes; dual verification (`odeverify` + `ode-verify2`) + native execution required for every strict pass.

## Pinned Artifact Digests (BLAKE3-256 hex, captured from `--dry-run`)
- `docs/QUICKSTART.md`: `14fb7adf06d21ba2...`
- `paper/EXPERIMENTS/run_suite.py`: `0f564ba86e69540c...`
- `paper/EXPERIMENTS/suites/crucible1-chacha20-poly1305-selfload-c166.json`: `aafef79dddecf3f4...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode`: `c27df21e69505495...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c`: `0703074c4341cffe...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify`: `dcfc09bb948b8396...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `e4c47ab2d6242aaf...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
