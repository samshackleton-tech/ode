# Targeted `chacha20_poly1305` Validation (`hl-experienced-v4-chacha20-poly1305` vs `hl-experienced-v3-frontier3`)

This report analyzes the pre-registered 6-cell targeted validation run **`hl-experienced-v4-chacha20-poly1305`** (`a927500d`, using concise field-notes-only `experience/v4/` packs + Commits 153 & 155) against the identical `chacha20_poly1305` slice of **`hl-experienced-v3-frontier3`** (`8a11f7c1`). Every contract, spec, and task prompt in `paper/EXPERIMENTS/tasks/chacha20_poly1305.json` was held fixed.

---

## 1. Meta (Harness, Timing, Spend, Concurrency, Stragglers)

| Metric | `frontier3` `chacha20_poly1305` (`v3` packs) | `v4` `chacha20_poly1305` (concise `v4` packs) | Delta |
|---|---:|---:|---:|
| Strict passes (`odeverify` + `ode-verify2` + native) | 0 / 6 | 0 / 6 | 0 |
| `qwen/qwen4-max` R1 `540s` API timeouts | **2 / 2** (blocked R1 on both ISAs) | **0 / 2** (full `10/10` rounds completed) | **-2 (100% resolved)** |
| Total rounds completed | 22 | **30 / 30** | +8 |
| Total API spend | `$1.30` (`qwen4-max` `$0.00` timed out) | **`$2.28`** (`$0.38/cell`, within `$6.00` cap) | — |
| Wall-clock (`6` parallel cells) | — | **`32.0 min`** (`4/6` cells done in `10.5 min`) | — |
| ARM64 relay drops | 0 | **0** | 0 |

### Per-Model Outcome Summary

| Model | Target | Rounds | Final Failure Class | Spend | Notes |
|---|---|---:|---|---:|---|
| `openai/gpt-6.2-sol` | `arm64` | 5 | `spec_need_open` | `$0.57` | Exposed prover `need held` unbounded `t open` bug on valid `chacha_word` |
| `openai/gpt-6.2-sol` | `x86_64` | 5 | `spec_need_open` | `$0.48` | Same `spec.cc_state8 == spec.cc_rounds8` wrapper loop pattern |
| `qwen/qwen4-max` | `arm64` | 5 | `word_vector_rule` | `$0.61` | Cleared R1 cleanly (`-68%` pack size); reached R4 execution & R5 vector block |
| `qwen/qwen4-max` | `x86_64` | 5 | `compile_or_parse_error` | `$0.52` | Cleared R1 cleanly; Commit 155 `callB` stack-`buf` hint fired on R2 |
| `anthropic/claude-haiku-5.5` | `arm64` | 5 | `prover_fast_fail` | `$0.04` | Clean fast rounds (`5.7s–21.3s`) |
| `anthropic/claude-haiku-5.5` | `x86_64` | 5 | `prover_fact_cap` | `$0.05` | Reached R4 concrete execution |

- **Concise `experience/v4/` hypothesis confirmed:** Trimming `verified_examples` out of `experience/v4/qwen4-max.json` (`20.7 KB -> 6.6 KB`, `-68%`) completely eliminated `qwen4-max`'s R1 `540s` OpenRouter SSE timeouts (`2/2 -> 0/2` API errors).

---

## 2. Ode Toolchain Behavior (Two Concrete Prover/Diagnostic Bugs Isolated & Fixed in Commit 156)

1. **Bug A (`proof-core/prove.py` — unbounded `t open` inside `need held` ignored `spec_max_open`):**
   - `gpt-6.2-sol`'s `chacha_word` (`arm64` R5) wrote a clean, mathematically sound 20-round loop maintaining `spec.cc_state8(kn, ctr, w) == spec.cc_rounds8(p0..p7, r, w)` and returning the wrapper `spec.cc_block_w(kn, ctr, w)`.
   - At the `return` site, `prove.py` opened `cc_block_w` first; inside `openCall`, `need held` failed to find `cc_state8` (because loop-exit `cc_rounds8(..., 20, w)` had not been collapsed yet) and blindly executed `t open` recursively through all 20 rounds of `cc_rounds8` without checking `self.spec_max_open` — burning `40.1M` arithmetic solver steps (`125.3s`, `no proof found`) instead of backtracking to collapse `cc_rounds8(..., 20, w)` first.
   - **Commit 156 fix:** Bound nested `t open` inside `need held` while `in_spec` against `max(4, 2 * self.spec_max_open)` (setting `spec_fuel_hit = True` so iterative deepening still widens automatically when needed). On live `gpt-6.2-sol` `chacha_word` (`arm64` R5), this turned **`125.3s (40.1M solver steps, no proof found)` into `1.49s (shown)`**.
2. **Bug B (`proof-core/prove.py` `_check_extra` + `lang/ode_tool.py` — false secondary failures on imported `use` modules):**
   - When a user file imported `use poly = "baqsbm..."` (`poly1305_mac_reference.ode`), secondary probing (`_check_extra`) skipped `proof_cache.lookup_verified`, ran tiny `max_asks=64 / max_solver=2M` checks on the imported `poly.*` functions, and printed misleading `poly.mul_limb_fn` / `poly.mul_mod_p_w_fn` / `poly.tag_byte_fn` failures with the user's filename. This misled `gpt-6.2-sol` into abandoning `use poly` and attempting to reimplement Poly1305 from scratch.
   - **Commit 156 fix:** `_check_extra` now checks `proof_cache.lookup_verified` first, and `format_also_proof_failures` filters non-hard fast-fail `need ...` entries on imported `m\d+__` module symbols (while preserving hard `refused:` entries and all user-file failures).
3. **Commit 155 `callB`-to-stack-`buf` hint verified live:** Fired directly on `qwen4-max__x86_64` R2 (`ks_gen` + `chacha20_poly1305_seal`), and `qwen4-max` immediately resolved that pattern in R3–R5.

---

## 3. Ode Language Learnings from the cOders

- **Wrapper `def`s over loop-invariant `def`s are natural cOder style:** Both `gpt-6.2-sol` (`arm64` R5 `chacha_word`) and `x86_64` R5 (`raw_word`) naturally combined the 20-round loop (`cc_state8 == cc_rounds8`) and the feed-forward (`cc_block_w = (cc_state8 + cc_init_w) % 2^32`) inside a single function instead of splitting them into two separate functions as in the reference solution. Fixing Bug A makes that natural single-function style prove in `1.5s`.
- **Clean imported-module diagnostics matter for composition:** When a coder imports a verified library via `use`, secondary fast-fail diagnostics must never blame the imported library for budget exhaustion or display the caller's filename on imported helpers; otherwise rational coders waste multiple rounds reimplementing already-verified code.
