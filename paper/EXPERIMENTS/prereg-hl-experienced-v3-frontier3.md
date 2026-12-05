# Pre-Registration: `hl-experienced-v3-frontier3`

- **Date (UTC):** 2026-12-05
- **Toolchain commit:** `efb2cf8ebbf28eaee498ae8329af2519f6d8b05d` (post Commits 149–152)
- **Suite preset:** `paper/EXPERIMENTS/suites/hl-experienced-v3-frontier3.json` (BLAKE3 prefix `8373700e1999e4d8`)
- **Spend ceiling:** `$10.00` (`max_usd: 10.0`; expected `~$3.50–$4.50`)
- **Baseline comparison:** Exact 3-task slice of `hl-experienced-v3-fast` (`380e9686`), which scored **`1/18`** (`poly1305_mac` `0/6`, `verifier_arm64_decode` `1/6`, `chacha20_poly1305` `0/6`).

## Hypothesis
Commits 149–152 removed three concrete blockers observed directly in `hl-experienced-v3-fast`:
1. Commit 149 (`9ea9615c`): empirically bounded primary prover budgets (`40M`/`20M` solver work, `1600` facts) prevent stragglers.
2. Commit 150 (`06ee8d7f`): `symSplit` on specification `/` and `%` in Lean `Core.lean` and Rust `verify2-rs/src/expr.rs` eliminates spurious quotient unknowns when extracting fields from packed bytes (directly fixing `verifier_arm64_decode`'s `need same: v274 >= v202` refusal).
3. Commits 151–152 (`5aca1762`, `efb2cf8e`): committing proven `need held` matches (with bounded non-fuel fallback) eliminates `2^K` backtracking on diamond specification DAGs such as Poly1305 `add_mod_p_w` (directly fixing `field_high`, `sum_lo`, and `add_p0` helper refusals).

We test whether these fixes increase strict pass rate on the 3-task frontier slice (`18` cells) above the `1/18` baseline under identical prompts, models, targets, and experience packs.

## Matrix & Protocol
- **Tasks (3):** `poly1305_mac`, `verifier_arm64_decode`, `chacha20_poly1305`
- **Models (3):** `openai/gpt-6.2-sol`, `qwen/qwen4-max`, `anthropic/claude-haiku-5.5`
- **Targets (2):** `x86_64`, `arm64`
- **Cells:** `18` (`max_rounds = 5`, `opt_rounds = 0`, `api_timeout = 540`, `max_tokens = 65536` per model)
- **Strict pass gate:** `ode pack --c-abi --verifier both` (`odeverify` `shown` + independent Rust `ode-verify2` `shown`) + real-silicon native harness pass (`x86_64` on Linux x86-64, `arm64` on Apple Silicon via `MAP_JIT`). No retries, no cell dropping or adding after observing outcomes.

## Pinned Digests (`--dry-run --no-ref-cache` 6/6 Reference Controls PASS)
- `proof-core/.lake/build/bin/odeverify`: `b0f579035b3b8523...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `083ad4064033257a...`
- `docs/QUICKSTART.md`: `4018e02f6306b85c...`
- `paper/EXPERIMENTS/run_suite.py`: `f9266728ba3ae103...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `paper/EXPERIMENTS/experience/v3/claude-haiku-5.5.json`: `60d1bb2612b4c916...`
- Reference controls verified:
  - `verifier_arm64_decode` (`x86_64` & `arm64`): `odeverify` + `verify2` `shown`, `NATIVE_PASS 1426/1426`
  - `poly1305_mac` (`x86_64` & `arm64`): `odeverify` + `verify2` `shown`, `NATIVE_PASS 69/69`
  - `chacha20_poly1305` (`x86_64` & `arm64`): `odeverify` + `verify2` `shown`, `NATIVE_PASS 54/54`
