# Ode Crucible Run 4 Report: `crucible4-chacha20-poly1305-selfload-c178`

Paired cold-room evaluation on `chacha20_poly1305` (RFC 8439 Section 2.8 AEAD seal, constant-time `trace depends on mn, an, knn`) comparing Commit `f33e64ac` (after Commit `271643c8` and Commit `9d217782`: `run_suite.py` honoring `effort_by_model: {"qwen/qwen4-max": "none"}`, `prove.py` suppressing secondary-probe budget false positives, and `docs/QUICKSTART.md` documenting local-`buf` byte-ensuring calls plus `std/chacha20.ode` and `std/poly1305.ode` signatures) against Crucible Runs 1–3.

## 1. Meta (Harness, Spend, Wall Time, Self-Loaded Experience)

Each row tracks headline experiment metrics across Crucible Runs 1 through 4 on the identical 8-cell matrix (`2 models × 2 ISAs × 2 experience arms`).

| Run | Strict passes | Rounds | Wall time | Spend (USD) | API errors | `output_token_limit` | `std/chacha20` imports | `verify2` mismatches |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Crucible Run 1 (`c166`) | 0/8 | 28 | 19.6 m | $3.98 | 2 | 4 | 0/28 | 0 |
| Crucible Run 2 (`c170`) | 0/8 | 29 | 20.0 m | $3.54 | 0 | 6 | 9/29 | 0 |
| Crucible Run 3 (`c175`) | 0/8 | 28 | 11.5 m | $3.47 | 0 | 8 | 0/20 | 0 |
| Crucible Run 4 (`c178`) | 0/8 | 40 | 4.9 m | $2.17 | 0 | 0 | 40/40 | 0 |

- **Massive wall-time and cost drop:** Completing all **40/40 rounds** took **4.9 minutes** (`-57.4%` vs. Run 3's 11.5 m; `-75.5%` vs. Run 2's 20.0 m) for **$2.17** total (`-37.5%` vs. Run 3), with **zero API errors**, **zero arm64 native-relay drops**, and **zero `output_token_limit` truncations** (down from 8/28 in Run 3).
- **`qwen/qwen4-max` with `effort="none"`:** Emitted complete `.ode` programs on **20/20 rounds** (`$0.585` total across all 4 cells, vs. `0/8` code emissions and `$1.21` in Run 3). On `arm64__exp_selfload`, `qwen4-max` compiled all helpers and reached `chacha20_poly1305_seal` line 53 (`for off in 0..an step 16`).
- **Self-loaded vs. prompt-injected experience (`exp_selfload` vs. `exp_prompt`):** Both arms scored `0/4` at near-identical cost (`$1.10` vs. `$1.07`), with every `exp_selfload` cell batching its `LOAD` turn into 1 request (`1.9s–11.1s`).

## 2. Ode Toolchain Behavior (Steps 1–8)

- **Steps 1–2 (Fresh-context Audits 42 & 43 on Commit `271643c8`, `$0.1049`, 10.3 s via `crucible.py audit`):**
  - Four zero-history reviews caught one **MEDIUM** edge case in `proof-core/prove.py` (`_check_extra` checked `"\nrefused:"` instead of `(?m)^refused:`, risking suppression of a line-1 refusal) plus two quickstart wording precisions (offset-only `buf align A` alignment and tail-call declaration order). All three shipped in Commit `9d217782`.
- **Step 6 (Verifiers):** Zero `odeverify` vs. `ode-verify2` parity mismatches across all 40 rounds.
- **Step 7 (Critical two-headed prover/diagnostic bug caught & fixed in Commit 180):**
  1. **`proof-core/ProveMain.lean` (`.retEnsures` missing `symEnsureBytesW`):** In `proof-core/Core.lean` (`symReturnBody`), an output `ensures` clause is satisfied immediately when `symEnsureBytesW ctx s e` holds (the exact state produced by a byte-ensuring `callB` callee writing directly into `out`). The incremental prover driver `ProveMain.lean` omitted `if symEnsureBytesW ctx s e then ...` before falling into `.filledBytes`. Consequently, whenever `gpt-6.2-sol` wrote a clean passthrough wrapper (`fn keystream(out, kn, knn, ctr) { cc.chacha20_block(out, kn, knn, ctr) }`), `odeverify` accepted `keystream` (`shown`, 0 proof lines) while `odeprove` refused it with `refused: a place: a byte of the run is not known written`.
  2. **`lang/ode_audit.py` (`_raise_pack_proof_error` missing `only_fn`):** After `odeprove` stopped at `h13` (`keystream`), `_raise_pack_proof_error` called `prove.locate(stmt_path, proof_path)` without `only_fn`. Because `odeverify` accepted `h13`, `prove.locate` sailed right past `h13` and stopped at instruction `pc=0`/`pc=4` of the next function `h14` (`aad_byte` / `pad_aad` / `clamp_key` / `load_aad_block`), emitting completely bogus `need branch` / `need entail` diagnostics (`cannot show x4(off) + 2^64 - 1 >= x3(an)`, `cannot show 4*v40 (0..63) >= 0`). This single two-headed bug sabotaged **12 of 20 `gpt-6.2-sol` rounds across 3 of 4 cells**.
  3. **Fixes & verification:** Added `if symEnsureBytesW ctx s e then ...` to `ProveMain.lean` (rebuilt `odeprove` on Linux x86-64 and Apple Silicon), pinned `only_fn` from `no proof of <sym> found` in `lang/ode_audit.py` (updating its BLAKE3 pin in `paper/ode.typ` and refreshing `paper/facts.json` + `paper/ODE.pdf`), and verified `test_04_callb_passthrough_wrapper_both_isas` (4/4 dual-verified on both ISAs), `test_08_raise_pack_proof_error_pins_failing_fn_never_blames_next` (8/8), `paper/test_paper.py` (11/11), and isolated clean-copy fault kills `FK1_PROVEMAIN_ENSURE_BYTESW_KILLED_OK` and `FK2_LOCATE_ONLY_FN_KILLED_OK` (`PRISTINE_AGAIN: GREEN`).
- **Step 8 (Diagnostics & docs):** Added two targeted hints in `lang/ode_tool.py` for the 4th `gpt-6.2-sol` cell (`x86_64__exp_prompt` R4–R5): passing a local stack `buf` as a read-only `bytes` input argument to a checked `fn`, and writing `writes buf[.. i] = ...` against a local `buf` rather than a writable contract `out` parameter.

## 3. Ode Language Learnings & Step 9 Residual Failure RCA

- **100% standard-library composition:** Documenting `std/chacha20.ode` and `std/poly1305.ode` signatures plus local-`buf` `callB` symmetry in `docs/QUICKSTART.md` drove `std/chacha20.ode` adoption from **0/20 (0%) in Run 3 to 40/40 (100%) in Run 4** across both `gpt-6.2-sol` and `qwen4-max`, alongside `spec` (40/40) and `poly` (40/40). Neither model re-implemented ChaCha20 from scratch on any round.
- **Deterministic offline replay of Run 4 `gpt-6.2-sol` R5 files with Commit 180 fixes (zero LLM spend):**
  - `gpt-6.2-sol__arm64__exp_prompt.r5.ode`: sailed past `keystream` and **proved 100% of all helper functions**, reaching the final entry function `chacha20_poly1305_seal` (`pc=724`) in 17.9 s.
  - `gpt-6.2-sol__x86_64__exp_selfload.r5.ode`: sailed past `keystream`, `aad_byte`, `prepare_aad`, and all 18 Poly1305 helpers — **proving 33 of 35 functions** in 23.4 s before stopping at `encrypt_tile` (`pc=61`).
  - `gpt-6.2-sol__arm64__exp_selfload.r5.ode`: sailed past `stream` and reached the true obligation in `pad_aad` (`pc=68`) in 15.9 s.
- **Remaining language/ergonomic frontier:**
  - `gpt-6.2-sol__x86_64__exp_prompt` R5 naturally tried `cc.chacha20_block(scratch, kn, knn, 1); encrypt_chunk(ct0, msg, mn, an, 0, scratch)` — passing a local stack `buf` as a read-only `bytes` input argument to a checked helper. Today Ode allows reading `buf[i]` inside the same function (or via an `inline fn`), not passing a local `buf` as a read-only `bytes` parameter to a separate checked `fn` (now explained explicitly by `ode_tool.py`'s new hint; lifting that restriction would require a separate `Core.lean` proposal if desired later).
  - With the `ProveMain.lean` + `ode_audit.py` two-headed bug eliminated, all 3 other `gpt-6.2-sol` cells already reach the final AEAD loop/entry function cleanly, making **Crucible Run 5** a direct clean shot at solving `chacha20_poly1305` (the 14th and final frontier task) in ~5 minutes / ~$2.20.
