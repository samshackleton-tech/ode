# Post-Commit-162 Validation (`hl-experienced-v4-chacha20-poly1305-c162` vs `v4-c156`)

This report compares the pre-registered 4-cell validation run **`hl-experienced-v4-chacha20-poly1305-c162`** (`3a9c47a5`, post Commits 158–162) against the identical 4-cell `(openai/gpt-6.2-sol, qwen/qwen4-max) × (x86_64, arm64)` run **`hl-experienced-v4-chacha20-poly1305-c156`** (`b48aa4ae`). Task contract, models, targets, and concise `experience/v4/` packs were held fixed; `docs/QUICKSTART.md` and the toolchain advanced through Commits 158–162.

---

## 1. Meta (Harness, Timing, Spend, Concurrency, Stragglers)

| Metric | `v4-c156` (`b48aa4ae`) | `v4-c162` (`3a9c47a5`) | Delta |
|---|---:|---:|---:|
| Strict passes (`odeverify` + `ode-verify2` + native) | 0 / 4 | **0 / 4** | 0 |
| Rounds completed (of 20 max) | 20 / 20 | **17 / 20** | `-3` (`qwen4-max` `x86_64` hit 2 consecutive 65k-token truncations) |
| API `540s` timeouts | 0 / 4 | **0 / 4** | 0 |
| Total API spend (`$4.00` cap) | `$2.32` | **`$2.25`** | `-$0.07` |
| Wall-clock (`4` parallel cells) | `24.4 min` | **`18.8 min`** (`1125.6 s`) | **`-5.6 min`** |
| Apple-Silicon native relay drops | 0 | **0** | 0 (`--dry-run` reference: `NATIVE_PASS 54/54` on both ISAs) |

### Per-Cell Summary

| Model | Target | Rounds | Spend | `v4-c156` Final Failure | `v4-c162` Final Failure | Key Observation |
|---|---|---:|---:|---|---|---|
| `openai/gpt-6.2-sol` | `arm64` | 5 | `$0.53` | `prover_fact_cap` | `arith_need_entail` | Hit `stack` buffer-param refusal (R1), then hit **misleading `prove.locate()` replay bug** on `qr_pair` (R4: reported `v34 + v36 >= 0` instead of `need spec` limit); adopted `stack(arm64) p0,p1,...` cleanly |
| `openai/gpt-6.2-sol` | `x86_64` | 5 | `$0.50` | `arith_need_entail` | `arith_need_compare` | Hit `stack` buffer-param refusal (R1), `callB` stack-`buf` hint (R3), then local `buf state[64]` 4-byte alignment refusal (R4), then `r_byte` `need compare` (R5) |
| `qwen/qwen4-max` | `arm64` | 5 | `$0.61` | `place_error` | `arith_need_entail` | Caught real OOB bug via `refused with a proof` (R2), then hit the **exact same `prove.locate()` replay bug** on `cc_qr2` in BOTH R3 and R5 (`v34 + v36 >= 0`) |
| `qwen/qwen4-max` | `x86_64` | 2 | `$0.61` | `arith_need_entail` | `output_token_limit_partial` | Two consecutive 65,536-token truncated replies (`432.2 s` R1, `538.0 s` R2); straggler stopped cleanly |

---

## 2. Ode Toolchain Behavior (Three Concrete Bugs Isolated Directly from Transcripts)

1. **Bug #1 (High-impact diagnostic regression — hit BOTH models on 3 rounds!):**
   In `gpt-6.2-sol` `arm64` R4 (`qr_pair`) and `qwen4-max` `arm64` R3 & R5 (`cc_qr2`), the prover printed a baffling `need entail` at the very first `add` instruction:
   `cannot show: v34 (u32 0..2^32-1) + v36 (u32 0..2^32-1) >= 0` even though `v34 >= 0` and `v36 >= 0` were literally listed in `relevant facts`!
   - **Root cause reproduced in 1 s:** `qr_pair` actually passed every `add` and reached `return` where `spec.qr2` requires >14 nested `def` opens; `proof-core/prove.py:1700` triggered `self.spec_fuel_hit = True` without recording `self.spec_fuel_proof = proof`, writing an **empty** `.proof` file (`[]`) on failure. `lang/ode_audit.py:1396` then ran `prove.locate(stmt_path, proof_path)` on that empty `.proof`, replaying from offset `0` and blaming the very first `add` instead of reporting `need spec (reached 14 specification definition opens)` at `return`.
   - **Fix:** Always set `self.spec_fuel_proof = proof` when `spec_fuel_hit` triggers (and preserve the furthest partial proof before `prove.locate`), and raise/adjust the `need held` nested `t open` guard so non-recursive multi-layer ChaCha20 quarter-round `def` trees (`spec.qr2`) are not prematurely clipped.

2. **Bug #2 (Asymmetry in grouped `stack(<arch>)` — cost `gpt-6.2-sol` R1 on BOTH ISAs):**
   In R1 on both `arm64` and `x86_64`, `gpt-6.2-sol` immediately used the new grouped `stack(<arch>)` syntax from `docs/QUICKSTART.md` (`stack(x86_64) kn, ...`), and the compiler refused with `cannot list buffer parameter kn in stack declaration (only scalar parameters can live in a stack slot)`—even though `stack(x86_64) out: 208 bytes` in the parameter header IS valid and was literally suggested by `say_without_a_register` in R2.
   - **Fix:** Allow buffer parameters in grouped `stack(<arch>) a, b, ...` statements at the top of a function body identically to `stack(<arch>) p: N bytes` in the parameter header (TOOWTDI).

3. **Bug #3 (Local `buf` alignment proof gap — hit `gpt-6.2-sol` `x86_64` R4):**
   In R3, `gpt-6.2-sol` followed our `callB` hint to pass a local stack `buf state[64]` to a word-writing helper `transform(dst: 16 words, ...)`, and in R4 hit `refused: argument dst is not shown to be 4-byte aligned` even though `buf` lives at a 16-byte-aligned offset on the 16-byte-aligned stack frame.
   - **Fix:** Propagate known stack-frame alignment (`rsp % 16 == 0` / `sp % 16 == 0`) or emit the alignment fact for local `buf` addresses passed to word-aligned callees (or document the exact `buf ... align 16` + alignment obligation cleanly).

---

## 3. Ode Language Learnings from the cOders

- **Instant adoption of grouped `stack(<arch>) a, b, ...`:** `gpt-6.2-sol` read the updated `docs/QUICKSTART.md` and immediately used `stack(arm64) p0,p1,p2,p3,p4,p5,p6,p7,par,w` cleanly in `round_slot` (R4), proving that a one-line grouped stack declaration is far more natural than annotating 10 separate parameters.
- **Concrete refutation (`refused with a proof`) stays gold:** On `qwen4-max` `arm64` R2, `refute_conc` caught an authentic out-of-bounds read (`msg + 16` when `mn = 16, an = 16`) in `4.6 s` with an exact counterexample, which `qwen4-max` fixed cleanly in one round.
- **Zero `ODE_PROVE_MAX_FACTS` hits:** Because `gpt-6.2-sol` refactored into smaller phase helpers (`qr_pair`, `round_slot`, `make_key`, `padded_aad`, `padded_ct`), neither cell hit the `1600` linear-fact cap in this run.
- **Why neither model imported `std/chacha20.ode`:** Although `std/chacha20.ode` is now in the default store and Quickstart table, `tasks/chacha20_poly1305.json` explicitly points models only to `use poly` and `chacha20_poly1305_spec.ode` defines its own ChaCha20 `def`s rather than importing `std/chacha20.ode`'s `def`s.
