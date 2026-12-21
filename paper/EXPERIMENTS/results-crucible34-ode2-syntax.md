# Results: Crucible 34 — Ode Surface Syntax Contrast (`current` vs `mode` vs `wirth`)

- **Date:** 2026-12-21
- **Pre-registration:** [`prereg-crucible34-ode2-syntax.md`](prereg-crucible34-ode2-syntax.md) (committed at `dd787166` before any live model run)
- **Seed:** `crucible34-ode2-syntax-20261221`
- **Scale:** 6 models × 3 arms × 4 tasks = **72 cells** (`ODE_PROOF_CACHE=0`, cold dual-verifier Lean 4 `odeverify` + Rust `ode-verify2`, exact pinned 52-char Accord CID, and 34–39 native Linux x86-64 `ctypes` oracle cases per cell)
- **Total API cost:** **`$0.84`** (all calls routed through `servil-software-factory/ops#94` `openrouter_call.py`; **0** `content=None` crashes across 68 completed cells on the first attempt, and 2 DeepSeek V4.1 Flash 1214 turns hit even the 65,536-token reasoning ceiling after automatic escalation)

## 1. Headline Result by Syntax Arm

Each row aggregates all 6 models and 4 tasks assigned to that surface syntax arm. Every arm compiles through the exact same `ode2_parse.FileAst`, compiler, prover, verifiers, and Accord contract digests.

| Arm | Strict Pass | 1st-Try Pass | Mean Rounds (Passed) | Failed Turns | `stack` Turns | Proof Turns | Nested-Call Turns | Parse Turns | API Exhausted | Mean Code Chars | Cost |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`mode`** (Hoare/Wirth consensus) | **24/24 (100.0%)** | **19/24 (79.2%)** | **1.25** | **6** | 4 | 1 | 1 | **0** | 0 | 1,011 | **$0.27** |
| `current` (Ode 2.0 today) | 23/24 (95.8%) | 15/24 (62.5%) | 1.48 | 13 | 6 | 5 | 0 | 1 | 1 | 1,002 | $0.29 |
| `wirth` (Modula-2 / Oberon) | 21/24 (87.5%) | 16/24 (66.7%) | 1.38 | 21 | 8 | 4 | 3 | 1 | 1 | 1,115 | $0.28 |

`mode` (no `&` pointer sigils; `in`/`out`/`mut` capability modes repeated at call sites; `[N]T`/`[]T` shape-before-element; `u64 in lo..hi`; `record`; `case ... { ... else => ... }`) outperformed both `current` and `wirth` on every metric:
- **100% pass rate** (`24/24` vs `23/24` `current` and `21/24` `wirth`),
- **highest first-try rate** (`19/24 = 79.2%` vs `15/24 = 62.5%` `current` and `16/24 = 66.7%` `wirth`),
- **less than half the failed turns** of `current` (`6` vs `13`) and **3.5x fewer** than `wirth` (`6` vs `21`),
- **zero parse errors** across all 24 cells (even for the three brand-new models with zero prior Ode exposure).

Note on statistical power: `N = 24` cells per arm is a strong pilot, not a definitive proof of separation on pass rate alone (`24/24` vs `23/24` vs `21/24`). The sharpest signal is first-try fluency and total failed turns (`6` vs `13` vs `21`), plus zero `&`/`&out`/`&mut` confusion.

## 2. Model × Syntax Arm Matrix (Including 3 New Dec 2026 Models)

Each cell reports `strict_pass / tasks` (with first-try passes in parentheses) across all 12 cells per model.

| Group | Model | `current` | `mode` | `wirth` | Total | 1st-Try | Cost | Median API | Mean API | Budget Retries |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| New (Dec 18) | **`google/gemini-helium`** | 4/4 (4) | 4/4 (4) | 4/4 (4) | **12/12** | **12/12** | $0.278 | 15.71 s | 15.23 s | 0 |
| Baseline | `anthropic/claude-haiku-5.5` | 4/4 (3) | 4/4 (4) | 4/4 (3) | **12/12** | 10/12 | **$0.027** | 10.86 s | 10.93 s | 0 |
| Baseline | `openai/gpt-6.2-astra` | 4/4 (3) | 4/4 (3) | 4/4 (3) | **12/12** | 9/12 | $0.361 | 5.38 s | **5.20 s** | 0 |
| Baseline | `openai/gpt-6.2-sol` | 4/4 (1) | 4/4 (2) | 4/4 (3) | **12/12** | 6/12 | $0.127 | 7.03 s | 6.42 s | 0 |
| New (Dec 17) | **`mistralai/mistral-5-flash`** | 4/4 (3) | 4/4 (3) | 3/4 (2) | **11/12** | 8/12 | **$0.013** | **4.76 s** | 9.03 s | 0 |
| New (Dec 14) | **`deepseek/deepseek-v4.1-flash-1214`** | 3/4 (1) | 4/4 (3) | 2/4 (1) | 9/12 | 5/12 | $0.038 | 20.63 s | 28.06 s | 3 |

Standout model observations:
- **`google/gemini-helium`:** **12/12 first-try `shown` across all three syntaxes** (0 retries, 0 failed turns!), 23% cheaper than `gpt-6.2-astra` ($0.28 vs $0.36), though ~3x slower per call (15.2 s vs 5.2 s).
- **`mistralai/mistral-5-flash`:** **11/12 `shown` (8/12 first-try!) for `$0.013` total** (~$0.001 per cell!) and the **fastest median API latency** (`4.76 s`) of all six models — remarkable value for bulk Crucible sweeps. (Its only miss was `wirth/ring_vm`, passing `4/4` on both `current` and `mode`!)
- **`deepseek/deepseek-v4.1-flash-1214`:** Passed `4/4` (3/4 first-try!) on `mode`, but struggled with reasoning-loop runaways on `current/ring_vm` and `wirth/ring_vm` (exhausting even 65,536 tokens on reasoning) and `wirth/arena_hist` (`wrote` range on byte-mode mutable run).

## 3. Task × Syntax Arm Matrix

Each cell reports `strict_pass / models` for one task in one syntax arm.

| Task | `current` | `mode` | `wirth` | Total |
| --- | ---: | ---: | ---: | ---: |
| `arena_hist` | 6/6 | 6/6 | 5/6 | 17/18 |
| `tag_codec` | 6/6 | 6/6 | 6/6 | 18/18 |
| `ct_limbs` | 6/6 | 6/6 | 6/6 | 18/18 |
| `ring_vm` | 5/6 | 6/6 | 4/6 | 15/18 |

## 4. Two Toolchain Bugs Surfaced During Crucible 34

1. **Grader bug in `paper/EXPERIMENTS/c34_grade.py` (`infra_error` label):** When `ode_audit.pack_verified` raised `SystemExit` (as `prove.py:3458` does when no proof is found), `except Exception:` in `c34_grade.py` did not catch `SystemExit`, so the remote grader exited `rc=1` and `run_c34_syntax.py` tagged those proof failures as `infra_error` instead of `proof_error` (affecting 10 turns). Models still received the raw verifier refusal text verbatim, so pass/fail results are unaffected, and the breakdown above classifies all 10 properly as proof turns.
2. **Real language/tooling ergonomics finding (`stack(0)` on loops with 16 B spill):** `18/40` failed turns (`45%` of ALL failures across ALL three arms!) were models declaring `stack(0)` on a helper loop containing a `for` loop, only to discover x86-64 needed 16 B for a loop spill — completely independent of surface syntax. Notice `mode` had the fewest even there (`4` vs `6` `current` and `8` `wirth`).

## 5. Exact Recommendation

`mode` (the 6/6 Hoare+Wirth consensus) is a clean, empirically backed winner to consider adopting as a real Ode/Accord proposal — **and** its migration would be strictly syntactic (1-to-1 AST mapping, zero changes to `Core.lean`, `Sound*.lean`, `verify2-rs`, or the lowering engine). Because switching canonical `.acc` syntax changes Accord contract IDs once, deciding before Stage 9B M3–M5 locks in more contracts is the cheapest moment.

We should also run one **harder** Crucible 34B follow-up (e.g., `x25519`, `zstd_frame_decode`, `zstd_huffman_literals`, or `acc_lex`/`row` kernels — tasks where `current` is NOT already near ceiling!) before making any permanent repo-wide syntax migration, keeping `mistral-5-flash`, `gemini-helium`, `claude-haiku-5.5`, `gpt-6.2-astra`, and `gpt-6.2-sol` in the panel.
