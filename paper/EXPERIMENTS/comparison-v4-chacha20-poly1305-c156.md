# Post-Commit-156 Targeted Validation (`hl-experienced-v4-chacha20-poly1305-c156` vs `hl-experienced-v4-chacha20-poly1305`)

This report compares the pre-registered 4-cell validation run **`hl-experienced-v4-chacha20-poly1305-c156`** (`b48aa4ae`, post Commit 156) against the identical 4-cell `(gpt-6.2-sol, qwen4-max) × (x86_64, arm64)` slice of **`hl-experienced-v4-chacha20-poly1305`** (`a927500d`). Prompts, task contract, models, targets, and concise `experience/v4/` packs were held fixed.

---

## 1. Meta (Harness, Timing, Spend, Concurrency, Stragglers)

| Metric | `v4` 4-cell slice (`a927500d`) | `v4-c156` (`b48aa4ae`) | Delta |
|---|---:|---:|---:|
| Strict passes (`odeverify` + `ode-verify2` + native) | 0 / 4 | 0 / 4 | 0 |
| `qwen/qwen4-max` R1 `540s` API timeouts | 0 / 2 | **0 / 2** | 0 (confirmed reproducible) |
| Total rounds completed | 20 / 20 | **20 / 20** | 0 |
| Total API spend | `$2.18` | **`$2.32`** (within `$4.00` cap) | `+$0.14` |
| Wall-clock (`4` parallel cells) | `32.0 min` | **`24.4 min`** | **`-7.6 min`** |
| ARM64 relay drops | 0 | **0** | 0 |

### Per-Cell Progress Comparison

| Model | Target | `v4` Final Failure | `v4-c156` Final Failure | Spend | Closest Point Reached |
|---|---|---|---|---:|---|
| `openai/gpt-6.2-sol` | `arm64` | `spec_need_open` (helper `chacha_word`) | `prover_fact_cap` (entry `chacha20_poly1305_seal`) | `$0.50` | **100% of helpers proved `shown` by R4**; reached line 302 of `chacha20_poly1305_seal` in R4 and missed `ODE_PROVE_MAX_FACTS=1600` by `17` facts (`1617 > 1600`) in R5 |
| `openai/gpt-6.2-sol` | `x86_64` | `spec_need_open` | `arith_need_entail` | `$0.50` | Kept `use poly` cleanly through R5 (`0` bogus `poly.*` errors); reached line 425 of `chacha20_poly1305_seal` |
| `qwen/qwen4-max` | `arm64` | `word_vector_rule` | `place_error` | `$0.70` | Full 5 rounds, 0 API timeouts |
| `qwen/qwen4-max` | `x86_64` | `compile_or_parse_error` | `arith_need_entail` | `$0.62` | Full 5 rounds, 0 API timeouts |

---

## 2. Ode Toolchain Behavior (Commit 156 Causal Impact)

1. **Both Commit 156 fixes worked cleanly end-to-end:**
   - **`spec_need_open` failures cut in half (`4 -> 2` across the 20 rounds):** Neither `gpt-6.2-sol` cell ended stuck on `spec_need_open`; `gpt-6.2-sol` `arm64` proved **every helper function in the entire AEAD** (all of ChaCha20 + all of `use poly` + AAD handling) by Round 4.
   - **Zero bogus imported-module secondary diagnostics:** Filtering fast-fail `need ...` noise on imported `m\d+__` functions eliminated every misleading `poly.mul_limb_fn` / `poly.tag_byte_fn` message, and both `gpt-6.2-sol` cells kept `use poly` intact through Round 5 instead of abandoning it to reimplement Poly1305 from scratch.
2. **New actionable bottleneck observed on `gpt-6.2-sol` `arm64` R4–R5:**
   - In R4, `chacha20_poly1305_seal` itself reached `pc +0xac0` (`while off < pn`, `899` linear facts) and needed a single branch/helper split for `an == 0` (`poly_aad_end`).
   - In R5, when `gpt-6.2-sol` added that branch inside `chacha20_poly1305_seal`, straight-line linear facts crossed the `1600` cap by `17` facts (`1617 > 1600`), showing that full combined AEAD entry functions naturally accumulate ~900–1650 facts unless the AAD / CT / tail phases are factored into 2–3 small phase helpers (or a `join maintains` merge point is inserted between phases).

---

## 3. Ode Language Learnings from the cOders

- **Phase-level factoring is the final key to full AEAD (`chacha20_poly1305`):** With Commit 156, `gpt-6.2-sol` already proves every ChaCha20 and Poly1305 helper cleanly and reaches the final `chacha20_poly1305_seal` body by R4. The remaining gap is keeping the top-level `chacha20_poly1305_seal` body under the linear-fact cap by factoring the AAD accumulation loop, CT encryption/accumulation loop, and final tag+zero-tail emission into separate contracted phase helpers (just as `chacha20_poly1305_reference.ode` does).
- **Concise `experience/v4/` packs are reliably timeout-free:** Across both `v4` runs (`4/4` `qwen4-max` cells, `20/20` rounds), trimming raw warmup code dumps eliminated `540s` R1 SSE timeouts completely (`0/4` vs `2/2` under `v3`).
