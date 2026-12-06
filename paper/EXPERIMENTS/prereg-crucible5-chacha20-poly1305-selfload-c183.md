# Pre-Registration: `crucible5-chacha20-poly1305-selfload-c183` (Ode Crucible Run 5)

- **Run ID:** `crucible5-chacha20-poly1305-selfload-c183`
- **Protocol:** Step 3 of *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), following Crucible Run 4 (`crucible4-chacha20-poly1305-selfload-c178`, `0/8`), Run 4 Step 7/8 fixes (Commit `e0328227`), `openai/gpt-6.2-astra` restoration + Step 11 automation (Commit `bee7e9e9`), Proposal `frame-call-read-arg` implementation across Lean 4 + Rust `ode-verify2` + soundness proofs (Commit `263cf0b1`), and Crucible Run 5 Steps 1–2 Audits 44 & 45 fixes (Commit `5f274861`).
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible5-chacha20-poly1305-selfload-c183.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible4-chacha20-poly1305-selfload-c178.json` (`0/8` strict passes)
- **Hypotheses:**
  1. **Local frame `buf` as fixed-size read-only `bytes` argument (Commits `263cf0b1`, `5f274861`):** Allowing a local stack `buf` filled by a byte-ensuring call to be passed as a fixed-size read-only `N bytes` argument to both scalar-returning (`symCallPlain`) and byte-output (`symCallB`) checked `fn`s unblocks the RFC 8439 ChaCha20-Poly1305 composition (`chacha20_block(otk, key, 0, nonce)` -> `poly1305_mac(tag, ..., otk)`), lifting strict passes from `0/8` (Run 4) to `>= 1/12` dual-verified + native-passing solutions.
  2. **Prover `.retEnsures` + `ode_audit` `only_fn` + narrowed hints (Commits `e0328227`, `263cf0b1`, `5f274861`):** Fixing missing byte-ensures checks on `return` in `ProveMain.lean` and helper diagnostic misattribution in `ode_audit.py` removes the Run 4 two-headed Step 7 refusal on byte-ensuring helpers.
  3. **Restored `openai/gpt-6.2-astra` comparison (Commit `bee7e9e9`):** Including `openai/gpt-6.2-astra` (`experience/v3/gpt-6.2-astra.json`, byte-identical to its zero-leakage self-distilled `experience/v2/gpt-6.2-astra.json` pack from the same 4 warmup tasks) alongside `openai/gpt-6.2-sol` and `qwen/qwen4-max` (`effort=none`) yields a clean 3-model apple-to-apple measurement across both ISAs and both experience arms.
- **Matrix (12 cells total):**
  - **Task:** `chacha20_poly1305` (RFC 8439 AEAD seal, constant-time `trace depends on mn, an, knn`)
  - **Models (3):** `openai/gpt-6.2-astra` (`effort=medium`), `openai/gpt-6.2-sol` (`effort=medium`), `qwen/qwen4-max` (`effort=none`)
  - **Targets (2):** `x86_64`, `arm64`
  - **Experience arms (2, zero-leakage `experience/v3/` packs):** `exp_prompt`, `exp_selfload`
- **Fixed parameters:** `max_rounds = 5`, `max_truncations = 2`, `max_tokens = 32768`, `effort = medium` (`effort_by_model = {"qwen/qwen4-max": "none"}`), `temperature = 0.2`, `api_timeout = 540`, `hedge_after = 0`, `workers = 12`, `max_usd = 14.00`.
- **Dry-run reference control (passed prior to any paid call):**
  - `chacha20_poly1305` `x86_64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions)`, native: `NATIVE_PASS 54/54`.
  - `chacha20_poly1305` `arm64`: `ode pack` + `ode audit` `shown`, `verify2`: `shown (52 functions)`.
- **Rules:** No retries of failed proofs; no dropping or adding cells after seeing outcomes; dual verification (`odeverify` + `ode-verify2`) + native execution on the matching ISA (`x86_64` local + `arm64` via Apple Silicon relay) required for every strict pass.

## Pinned Artifact Digests (BLAKE3-256 hex, captured from `--dry-run`)
- `docs/QUICKSTART.md`: `e55b8880ec77fe5b...`
- `paper/EXPERIMENTS/run_suite.py`: `8c6955baca6ab798...`
- `paper/EXPERIMENTS/suites/crucible5-chacha20-poly1305-selfload-c183.json`: `fffb36451107d618...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_spec.ode`: `c27df21e69505495...`
- `paper/EXPERIMENTS/tasks/chacha20_poly1305_native.c`: `0703074c4341cffe...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json`: `3b06089988cb2e02...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify`: `daaf4c7b319a4661...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `c3f5cd4591ed8059...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
