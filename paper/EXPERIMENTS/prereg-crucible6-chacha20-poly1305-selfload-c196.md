# Pre-Registration: `crucible6-chacha20-poly1305-selfload-c196` (Ode Crucible Run 6)

- **Run ID:** `crucible6-chacha20-poly1305-selfload-c196`
- **Protocol:** Step 3 of *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), following Crucible Run 5 (`crucible5-chacha20-poly1305-selfload-c183`, `0/12`, `$7.77`), Run 5 Step 6–8 fixes (Commit `d2c54682`), lazy abstraction (`t hold`) + Step-1/2 audit fixes (Commits `655c807c`, `0c29995a`, `2383685c`, `5cee36e0`), Two-Way Wirth Audit 2A+2B TOOWTDI cleanups (Commits `f2a14138`, `e2651649`, `8690425d`), Part B region-length trace agreement (Commit `a0bfcc33`), Part A first-class `SFact.definedNat (c : SCall) (hi : Option Nat)` (Commit `42a18e72`), and zero-history adversarial bug audit (`bugs_gpt62sol`, `bugs_sonnet55`, `$0.2620`, zero soundness or parity findings).
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible6-chacha20-poly1305-selfload-c196.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible5-chacha20-poly1305-selfload-c183.json` (`0/12` strict passes)
- **Hypotheses:**
  1. **Sequential `writes` loops via `constOf` + `QUICKSTART.md` stack budgets (Commit `d2c54682`):** Generalizing `rangeShown` / `range_shown` from syntactic constants to `constOf s.facts diff` unblocks multi-phase `for` loops (`0..pn` -> `pn..pn + 16` -> `pn + 16..208`) that blocked `gpt-6.2-astra` at line 245/257 in Run 5, while documenting exact `std/chacha20.ode` (`stack 1024`/`512`) and `std/poly1305.ode` (`stack 1024`) stack budgets eliminates the #1 Run 5 failure (`12/60` rounds of `stack_budget_exceeded`).
  2. **Lazy abstraction (`t hold`) + first-class `SFact.definedNat` (Commits `655c807c`, `5cee36e0`, `42a18e72`):** Allowing lazy `t hold` on `.seq` bytes, frame-run byte loads, and verified callee returns (with `hi : Option Nat` propagated across `openCallWith`) eliminates eager `DEEP = 8` spec-depth blowups on compound helper `returns` expressions (e.g. `read_r2(rk)` in Run 5) and preserves tight return bounds across wrapper opens.
  3. **Region-length trace agreement + TOOWTDI syntax cleanup (Commits `f2a14138`, `e2651649`, `a0bfcc33`, `8690425d`):** Automatically treating region-length scalar parameters (`a: n bytes`) as allowed in the trace and removing legacy duplicate syntax (`for .. unroll`, vector `+`) lowers boilerplate and error friction across both ISAs, lifting strict dual-verified + native-passing solutions on `chacha20_poly1305` from `0/12` (Run 5) to `>= 1/12`.
- **Matrix (12 cells total):**
  - **Task:** `chacha20_poly1305` (RFC 8439 AEAD seal, constant-time `trace depends on mn, an, knn`)
  - **Models (3):** `openai/gpt-6.2-astra` (`effort=medium`), `openai/gpt-6.2-sol` (`effort=medium`), `qwen/qwen4-max` (`effort=none`)
  - **Targets (2):** `x86_64`, `arm64`
  - **Experience arms (2, zero-leakage `experience/v3/` packs):** `exp_prompt`, `exp_selfload`
- **Fixed parameters:** `max_rounds = 5`, `max_truncations = 2`, `max_tokens = 32768`, `effort = medium` (`effort_by_model = {"qwen/qwen4-max": "none"}`), `temperature = 0.2`, `api_timeout = 540`, `hedge_after = 0`, `workers = 12`, `max_usd = 14.00`.
- **Dry-run reference control (passed prior to any paid call):**
  - `chacha20_poly1305` `x86_64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions, verify2)`, native: `NATIVE_PASS 54/54`.
  - `chacha20_poly1305` `arm64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions, verify2)` (native execution verified live via Apple Silicon relay).
- **Rules:** No retries of failed proofs; no dropping or adding cells after seeing outcomes; dual verification (`odeverify` + `ode-verify2`) + native execution on the matching ISA (`x86_64` local + `arm64` via Apple Silicon relay) required for every strict pass.

## Pinned Artifact Digests (BLAKE3-256 hex, captured from `--dry-run`)
- `arm64/arm64.tab`: `f1daed0fb3ac5c31...`
- `core/x86.tab`: `c74304e52ec1ebe8...`
- `docs/QUICKSTART.md`: `8b1ef80b455f4873...`
- `paper/EXPERIMENTS/run_suite.py`: `8c6955baca6ab798...`
- `paper/EXPERIMENTS/suites/crucible6-chacha20-poly1305-selfload-c196.json`: `a3d22596d9404ba1...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode`: `c27df21e69505495...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c`: `0703074c4341cffe...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json`: `3b06089988cb2e02...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify`: `101cd8b8bf977624...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `3dc301a120124b8f...`
- `std/bytes.ode`: `764ca47f8e33075a...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/int.ode`: `ba41efc41e9437b5...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
- `std/vec.ode`: `fe5e2cbf31f4e47c...`
