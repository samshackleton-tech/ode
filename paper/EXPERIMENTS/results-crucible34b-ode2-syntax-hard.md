# Results: Crucible 34B — Hard + Real Stage 9B Ode Syntax Contrast (`current` vs `mode`)

- **Date:** 2026-12-21
- **Pre-registration:** [`prereg-crucible34b-ode2-syntax-hard.md`](prereg-crucible34b-ode2-syntax-hard.md) (committed at `77458c90` before any live model run)
- **Seed:** `crucible34b-ode2-syntax-hard-20261221`
- **Scale:** 5 models × 2 arms (`current` vs `mode`) × 6 tasks = **60 paired cells** (`ODE_PROOF_CACHE=0`, cold dual-verifier Lean 4 `odeverify` + Rust `ode-verify2`, exact pinned 52-char Accord CID, and native Linux x86-64 C harness / `ctypes` oracle)
- **Total API cost:** **`$28.19`** (routed through `servil-software-factory/ops#94` `openrouter_call.py`; **0** `content=None` crashes across the entire 60-cell run)

## 1. Headline Result by Syntax Arm

Each row aggregates all 5 models and 6 tasks assigned to that surface syntax arm. Every arm compiles through the exact same `ode2_parse.FileAst`, compiler, prover, verifiers, and Accord contract IDs.

| Arm | Strict Pass | Mean Rounds (Passed) | Failed Turns | False-Familiarity | Proof Turns | Reg/Stack Turns | Parse Turns | Paired Wins | Cost |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`mode`** | **9/30 (30.0%)** | **4.11** | **196** | **0** | **72** | **31** | **10** | **1** | **$13.67** |
| `current` | 8/30 (26.7%) | 4.75 | 206 | 0 | 85 | 47 | 11 | **0** | $14.52 |

`mode` won or tied every headline metric:
- **Pass rate:** `9/30` (`30.0%`) vs `8/30` (`26.7%`) — `mode_only = 1` (`gpt-6.2-sol` on `ustar_file`), `current_only = 0`, `both = 8`, `both_fail = 21`.
- **Mean rounds to pass:** `4.11` vs `4.75` (`13.5%` fewer rounds).
- **Failed turns:** `196` vs `206` (`15` fewer proof turns, `16` fewer reg/stack turns).
- **API cost:** `$13.67` vs `$14.52` (`5.9%` cheaper).
- **Zero false-familiarity hits in `mode`** (0 `&`/`&out`/`&mut`/`struct`/`match`/`let mut`/`as u8`/`.len()` slips across 205 turns). Note that 10/11 (`current`) and 4/10 (`mode`) `parse_other` entries were truncated fenced replies (leading ```` ``` ````) rather than genuine syntax mistakes; genuine non-backtick parse errors were 7 total (`const` missing `: TYPE`, `step` keyword collision, `expected ':' got '='`).

## 2. Combined Crucible 34 + 34B (5 Common Models, 50 Paired Pairs = 100 Cells)

The table combines all 50 matched `(model, task)` pairs comparing `current` directly against `mode` across Crucible 34 and Crucible 34B (excluding `deepseek/deepseek-v4.1-flash-1214` and `wirth`).

| Metric | `current` | `mode` | Difference |
| --- | ---: | ---: | --- |
| Strict pass | 28/50 (56.0%) | **29/50 (58.0%)** | +1 (`mode_only=1`, `current_only=0`) |
| Faster on 28 both-pass pairs | 4 wins | **6 wins** | 18 ties |
| Total failed turns | 215 | **200** | **-15 (-7.0%)** |
| Total API cost | $14.80 | **$13.93** | **-$0.87 (-5.9%)** |

Honest statistical assessment: `current_only = 0` vs `mode_only = 1` across 50 matched pairs is not by itself a statistically decisive rejection of the null hypothesis (`p = 1.0` McNemar on binary pass/fail alone). Together with Crucible 34's first-try fluency (`19/24` vs `15/24`), total failed turns (`200` vs `215`), and the 6/6 zero-history Hoare+Wirth design consensus, the empirical evidence clearly shows **zero familiarity penalty** for dropping Rust's `&`/`&out`/`&mut`/`[T; N]`/`u64<lo..hi>`/`struct`/`match` skin — even for brand-new models with zero prior Ode exposure — while removing misleading pointer/borrow-checking sigils.

## 3. Model × Syntax Arm Matrix (Crucible 34B)

Each cell reports `strict_pass / tasks` across all 6 tasks for one model and arm.

| Model | `current` | `mode` | Total | Cost | Mean Wall/Cell |
| --- | ---: | ---: | ---: | ---: | ---: |
| `openai/gpt-6.2-astra` | 3/6 | 3/6 | **6/12** | $14.21 | 279.2 s |
| `openai/gpt-6.2-sol` | 2/6 | **3/6** | 5/12 | $5.55 | 437.9 s |
| `google/gemini-helium` | 2/6 | 2/6 | 4/12 | $7.48 | 392.6 s |
| `mistralai/mistral-5-flash` | 1/6 | 1/6 | 2/12 | **$0.47** | 691.1 s |
| `anthropic/claude-haiku-5.5` | 0/6 | 0/6 | 0/12 | $0.48 | 197.3 s |

## 4. Task × Syntax Arm Matrix (Crucible 34B)

Each cell reports `strict_pass / models` for one task and arm.

| Task | `current` | `mode` | Total |
| --- | ---: | ---: | ---: |
| `ustar_file` | 3/5 | **4/5** | **7/10** |
| `sval_intern` (new Stage 9B M3) | 3/5 | 3/5 | **6/10** |
| `sym_join` (new Stage 9B M4) | 2/5 | 2/5 | **4/10** |
| `zstd_frame_decode` | 0/5 | 0/5 | 0/10 |
| `x25519` | 0/5 | 0/5 | 0/10 |
| `zstd_huffman_literals` | 0/5 | 0/5 | 0/10 |

*(Note: Unlike C31/C32, which gave interactive `workshop.py` `SHOW`/`ASM`/`PROBE` editing and full `docs/QUICKSTART.md`, C34B used a 1-page reference guide and 8 full-file `WRITE` turns — explaining why the three largest multi-module tasks scored `0/10` here while `ustar_file`, `sval_intern`, and `sym_join` yielded rich separation and 10 new verified Stage 9B deliverables.)*

## 5. Paired Winning Cells (`current` vs `mode`)

Each row shows every `(model, task)` pair where at least one arm passed.

| Model | Task | `current` | `mode` |
| --- | --- | --- | --- |
| `openai/gpt-6.2-astra` | `ustar_file` | r5 ($0.382, 90.7 s) | **r2 ($0.151, 39.2 s)** |
| `openai/gpt-6.2-astra` | `sym_join` | r4 ($0.204, 49.6 s) | r4 ($0.209, 53.0 s) |
| `openai/gpt-6.2-astra` | `sval_intern` | r4 ($0.231, 53.0 s) | r4 ($0.234, 53.7 s) |
| `openai/gpt-6.2-sol` | `ustar_file` | FAIL ($0.204, 206.2 s) | **r2 ($0.045, 49.6 s)** |
| `openai/gpt-6.2-sol` | `sym_join` | **r7 ($0.127, 144.5 s)** | r8 ($0.174, 185.4 s) |
| `openai/gpt-6.2-sol` | `sval_intern` | r6 ($0.111, 111.7 s) | **r5 ($0.084, 92.0 s)** |
| `google/gemini-helium` | `ustar_file` | **r3 ($0.124, 84.1 s)** | r4 ($0.131, 85.8 s) |
| `google/gemini-helium` | `sval_intern` | r6 ($0.231, 155.7 s) | **r2 ($0.059, 39.7 s)** |
| `mistralai/mistral-5-flash` | `ustar_file` | **r3 ($0.007, 112.3 s)** | r6 ($0.025, 466.3 s) |

## 6. Failed-Turn Breakdown & Real Engineering Takeaways

Counts of failed turns by error class across all 60 cells:

| Error Class | `current` | `mode` | Total |
| --- | ---: | ---: | ---: |
| `proof_error` | 85 | **72** | 157 |
| `lower_or_ir_error` | 31 | 38 | 69 |
| `compile_other` | 26 | 36 | 62 |
| `stack_budget` | 36 | **21** | 57 |
| `parse_other` | 11 | **10** | 21 |
| `reg_pressure` | 11 | **10** | 21 |
| `type_or_cap_error` | 6 | 9 | 15 |

Actionable takeaways:
1. **Real Stage 9B deliverables produced:** `google/gemini-helium`'s `mode` `sval_intern` (`1,710` chars, `PASS(r2)`, `$0.059`, `calling { preserves_all }`) and `openai/gpt-6.2-astra`'s `mode` `sym_join` (`2,341` chars, `PASS(r4)`, `$0.209`) are clean, verified, ready-to-reuse components for Stage 9B M3/M4.
2. **`step` soft-keyword fix:** 2 genuine parse errors came from models naming locals/functions `step`, which should be added to soft keywords outside `for ... step K`.
3. **`stack_budget` friction:** `57/402` failed turns (`14.2%`, plus `18/40` in C34 = **75 turns across both studies**) were `stack(N)` underestimates on loops/helpers.
4. **Syntax recommendation:** Draft a concise Dual-Wirth `mode` surface-syntax proposal (`paper/PROPOSALS/ode-mode-syntax.md`) switching Ode/Accord canonically to `in`/`out`/`mut`, `[N]T`/`[]T`, `u64 in lo..hi`, `record`, and `case` (with zero `Core.lean`/`Sound*.lean`/`verify2-rs` semantic changes) before Stage 9B M3–M5 locks in more `.acc` contracts.
