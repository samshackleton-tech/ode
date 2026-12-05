# Pre-Registration: `hl-experienced-v4-chacha20-poly1305-c156`

- **Date (UTC):** 2026-12-05
- **Toolchain commit:** `9832b8f895a028dd666f6a6797a136e7508cb8dd` (post Commit 156)
- **Suite preset:** `paper/EXPERIMENTS/suites/hl-experienced-v4-chacha20-poly1305-c156.json` (BLAKE3 prefix `c7e847e956a3cdae`)
- **Spend ceiling:** `$4.00` (`max_usd: 4.0`; expected `~$1.60–$2.10`)
- **Baseline comparison:** Exact 4-cell `(gpt-6.2-sol, qwen4-max) × (x86_64, arm64)` slice of `hl-experienced-v4-chacha20-poly1305` (`a927500d`), which scored **`0/4`** with identical prompts and concise `experience/v4/` packs.

## Hypothesis
Commit 156 (`9832b8f8`) fixes two exact toolchain bugs isolated directly from `hl-experienced-v4-chacha20-poly1305`:
1. **Bounded nested `t open` inside `need held` (`proof-core/prove.py`):** Prevents wrapper `def`s (`spec.cc_block_w` -> `spec.cc_state8`) from unrolling 20 rounds of `cc_rounds8` into `40.1M` solver steps before backtracking to collapse the loop-exit invariant (`cc_rounds8(..., 20, w)`) first. Already turned live `gpt-6.2-sol` `chacha_word` (`arm64` R5) from `125.3s (no proof found)` into `1.19s (shown)`.
2. **Cache-first `_check_extra` + filtered imported secondary noise (`proof-core/prove.py`, `lang/ode_tool.py`):** Stops fast-fail secondary probing from falsely blaming already-verified imported `use poly` functions (`poly.mul_limb_fn`, `poly.mul_mod_p_w_fn`, `poly.tag_byte_fn`) in caller diagnostics.

We test whether fixing these two bugs cracks the 14th and final frontier task (`chacha20_poly1305`, strict pass rate `> 0/4`) under identical prompts, models, targets, and `experience/v4/` packs.

## Matrix & Protocol
- **Task (1):** `chacha20_poly1305` (exact unchanged `paper/EXPERIMENTS/tasks/chacha20_poly1305.json`)
- **Models (2):** `openai/gpt-6.2-sol`, `qwen/qwen4-max`
- **Targets (2):** `x86_64`, `arm64`
- **Cells:** `4` (`max_rounds = 5`, `opt_rounds = 0`, `api_timeout = 540`, `max_tokens = 65536` per model)
- **Strict pass gate:** `ode pack --c-abi --verifier both` (`odeverify` `shown` + independent Rust `ode-verify2` `shown`) + real-silicon native harness pass (`x86_64` on Linux x86-64, `arm64` on Apple Silicon via `MAP_JIT`). No retries, no cell dropping or adding after observing outcomes.

## Pinned Digests
- `proof-core/.lake/build/bin/odeverify`: `b0f579035b3b8523...`
- `proof-core/verify2-rs/target/release/ode-verify2`: `083ad4064033257a...`
- `docs/QUICKSTART.md`: `4018e02f6306b85c...`
- `paper/EXPERIMENTS/run_suite.py`: `f9266728ba3ae103...`
- `paper/EXPERIMENTS/suites/hl-experienced-v4-chacha20-poly1305-c156.json`: `c7e847e956a3cdae...`
- `paper/EXPERIMENTS/experience/v4/gpt-6.2-sol.json`: `799543572feebe86...`
- `paper/EXPERIMENTS/experience/v4/qwen4-max.json`: `f9c2ada1639b1783...`
