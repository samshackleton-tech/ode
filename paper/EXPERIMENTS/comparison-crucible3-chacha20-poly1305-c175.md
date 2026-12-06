# Ode Crucible Run 3 Report: `crucible3-chacha20-poly1305-selfload-c175`

Paired cold-room evaluation on `chacha20_poly1305` (RFC 8439 Section 2.8 AEAD seal, constant-time `trace depends on mn, an, knn`) comparing Commit `df9a945f` (after Commit `ffec6351` exact call-arity checks, Commit `25ca1f69` `callB` local stack `buf` symmetry + `FrameRun` dynamic byte reads in Lean + full soundness + Rust `verify2-rs`, and Commit `4b40987e` Audit 40/41 fixes) against Crucible Run 2 (`crucible2-chacha20-poly1305-selfload-c170`).

## 1. Meta (Harness, Spend, Wall Time, Self-Loaded Experience)

Each row compares headline experiment metrics across Crucible Runs 1, 2, and 3 on the same 8-cell matrix (`2 models × 2 ISAs × 2 experience arms`).

| Run | Strict passes | Rounds | Wall time | Spend (USD) | API errors | `output_token_limit` | `verify2` parity mismatches |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Crucible Run 1 (`c166`) | 0/8 | 28 | 19.6 m | $3.98 | 2 | 4 | 0 |
| Crucible Run 2 (`c170`) | 0/8 | 29 | 20.0 m | $3.54 | 0 | 6 | 0 |
| Crucible Run 3 (`c175`) | 0/8 | 28 | 11.5 m | $3.47 | 0 | 8 | 0 |

- **Speedup & zero drops:** Wall-clock duration dropped **42.5%** (`20.0 m -> 11.5 m`) with zero API errors and zero arm64 native-relay drops; all 4 `openai/gpt-6.2-sol` cells completed all 5 rounds in ~5.5 minutes (`$2.26` total), while `qwen/qwen4-max` stretched the suite to 11.5 minutes (`$1.21` burned on 8 zero-content truncation rounds).
- **Self-loaded vs. prompt-injected experience (`exp_selfload` vs. `exp_prompt`):** Both arms scored `0/4` at near-identical cost (`$1.72` vs. `$1.75`) and lower mean tool time in `exp_selfload` (`54.5s` vs. `64.6s`). Both models batched `LOAD` turns cleanly (`gpt-6.2-sol`: 1–2 turns in 1.5s–5.6s; `qwen4-max`: 1–2 turns in 2.8s–4.2s).
- **Step 4 harness bug exposed (`qwen/qwen4-max` 8/8 `output_token_limit`):** Even though the suite set `effort_by_model: {"qwen/qwen4-max": "low"}`, `_build_openrouter_payload` in `paper/EXPERIMENTS/run_suite.py` hardcoded `if model.startswith("qwen/"): reasoning_cfg = {"max_tokens": 8192}`, discarding `effort_by_model` completely. A live 3-arm probe (`$0.04`) on `qwen/qwen4-max` showed that the provider ignores both `reasoning.max_tokens` (`4096/4096` reasoning tokens, `0` content) and `reasoning.effort = "low"` (`4096/4096` reasoning tokens, `0` content), while `reasoning.effort = "none"` disables runaway thinking (`0` reasoning tokens, `4,220` chars of code, `finish_reason = "stop"`). Removing the hardcoded `qwen/` override fixes `effort_by_model` for `qwen/*` cleanly (`test_30_qwen_payload_honors_effort`, killed in clean-copy `FK2_QWEN_EFFORT_KILLED_OK`).

## 2. Ode Toolchain Behavior (Steps 1–8)

- **Steps 1–2 (Fresh-context Audits 40 & 41 on Commit `25ca1f69`, `$0.3129`, 36.7 s via `crucible.py audit`):**
  - Four zero-history reviews (`bugs_sonnet55`, `bugs_gpt62sol`, `simplicity_sonnet55`, `simplicity_gpt62sol`) verified zero soundness holes and confirmed full invalidation coverage across all 10 Lean (`Core.lean`) and 10 Rust (`verify2-rs`) frame-write sites.
  - Caught one genuine **MEDIUM** Lean-vs-Rust parity bug: `frame_arg_of` in `proof-core/verify2-rs/src/calls.rs` parsed comprehension numeric literals as `i64` instead of arbitrary-precision `Int`, dropping `FrameRun` for literals above `i64::MAX`. Fixed in Commit `4b40987e` (`parse_int`, verified on both Linux x86-64 and Apple Silicon with `test_03_bigint_comprehension_literal_lean_rust_parity` and `FK_BIGINT_I64_KILLED_OK`).
  - Hardened `lang/test_c174_frame_callb.py` `test_02` to assert `PackProofError` with the exact refusal text plus a positive control.
- **Step 6 (Verifiers):** Zero `odeverify` vs. `ode-verify2` parity mismatches across all 20 compiled rounds. Zero `callB` local-buffer refusals (`"not whole words of a run this function may write"`) occurred anywhere in Run 3.
- **Step 7 (Prover false-positive diagnostic bug caught & fixed):**
  - In `gpt-6.2-sol__arm64__exp_prompt` R5, `chacha20_poly1305_seal` called local-`buf` helpers (`keystream(ks, ...)`, `pad_aad(aad, ...)`, `encrypt_group(ct, ...)`), exercising Commit `25ca1f69` cleanly. When `keystream` failed first, `prove.py`'s secondary modular probe (`_check_extra`) ran `encrypt_group` and `chacha20_poly1305_seal` under tiny caps (`ODE_PROVE_EXTRA_MAX_ASKS=64`), hit `"search budget exceeded after 64 verifier queries"` mid-proof on valid lines, and still ran `locate()` on the incomplete proof — misreporting trivially true goals (`cannot show 4*v83 (0..63) >= 0` on `clamped[4] := (ks[4] >> 2) << 2`, and `cannot show x3(an) + 64*x6(group) >= 0`) as failures in `also, other functions in this file also fail proof`.
  - Confirmed `clamped[4] := (ks[4] >> 2) << 2` dual-verifies `shown` on both `x86_64` and `arm64`. Fixed `_check_extra` in `proof-core/prove.py` to suppress secondary-probe budget/fast-fail/resource-cap stops unless the verifier emitted a hard `refused:` line (`test_07_secondary_budget_stop_not_reported_as_false_failure`, killed in clean-copy `FK1_EXTRA_BUDGET_KILLED_OK`).
- **Step 8 (Docs gap caught & fixed):**
  - `docs/QUICKSTART.md` listed `std/chacha20.ode` and `std/poly1305.ode` digests without parameter signatures and had not yet documented Commit `25ca1f69`'s local-`buf` byte-ensuring call + dynamic `buf[i]` tracking. Updated `docs/QUICKSTART.md` (`3,491 <= 3,500` words, 0 task leakage across all presets) and `paper/quickstart.typ` (`paper/quickstart.pdf` = 5 pages), and refreshed `paper/facts.json` + `paper/ODE.pdf` (`paper/test_paper.py` 11/11 GREEN on both Linux x86-64 and Apple Silicon).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA

- **Why Commit `25ca1f69` was under-exercised on `std/chacha20.ode`:** Every `gpt-6.2-sol` cell imported `poly` (`baqsbmj...`, 20/20 rounds) because its function signatures were listed explicitly, while **0/20 rounds** imported `std/chacha20.ode` (`24yyo5...`) because `docs/QUICKSTART.md` omitted its signatures (`chacha20_block(out: 64 bytes, kn: knn bytes, knn: number, ctr: u64)` and `cc_ks_byte_fn`). Direct verification confirmed `std/chacha20.ode`'s `cc_ks_byte` unifies automatically with `chacha20_poly1305_spec.ode`'s `cc_ks_byte` via Commit `2684a39a`.
- **Residual failure root causes on `gpt-6.2-sol` (4/4 cells):** Because all 4 cells re-implemented 20-round ChaCha20 from scratch instead of calling `std/chacha20.ode`, every R5 failure landed inside hand-written ChaCha20 (`keystream`, `make_stream`, `seal_block`): two hit `spec_depth_limit` from flat 20-round expansion, and two hit `arith_need_entail` on loop/join bounds inside custom ChaCha20 loops (compounded on `arm64__exp_prompt` by the false-positive secondary-probe diagnostic on `chacha20_poly1305_seal`).
- **Next step (Crucible Run 4):** Re-run the exact 8-cell matrix on `chacha20_poly1305` with (1) `effort_by_model: {"qwen/qwen4-max": "none"}` now honored by `run_suite.py`, (2) zero false-positive secondary-probe refusals in `prove.py`, and (3) documented local-`buf` `callB` symmetry + `std/chacha20.ode` / `std/poly1305.ode` signatures in `docs/QUICKSTART.md`.
