# Ode Crucible Report: `crucible24-ode2-huff-x25519-zfd-c645`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 5/36 | **Verify2:** 5 | **Native:** 5 | **Spend:** `$25.7593`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible24-ode2-huff-x25519-zfd-c645 | `x25519` | 🟥🟥🟥🟥 ($0.025 · 106.5s api · 116.3s ode) | 🟥🟥🟥🟥 ($1.905 · 199.1s api · 119.0s ode) | 🟥🟥🟥🟥 ($0.717 · 591.9s api · 196.0s ode) | **0/12** ($0.882 · 299.2s api · 143.7s ode) |
| crucible24-ode2-huff-x25519-zfd-c645 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.025 · 113.5s api · 3.9s ode) | 🟩🟩🟩🟩 ($0.937 · 94.8s api · 32.3s ode) | 🟩🟥🟥🟥 ($0.429 · 338.9s api · 53.2s ode) | **5/12** ($0.464 · 182.4s api · 29.8s ode) |
| crucible24-ode2-huff-x25519-zfd-c645 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.027 · 129.8s api · 17.6s ode) | 🟥🟥🟥🟥 ($1.781 · 211.3s api · 33.3s ode) | 🟥🟥🟥🟥 ($0.593 · 482.4s api · 19.8s ode) | **0/12** ($0.801 · 274.5s api · 23.6s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.026 · 116.6s api · 45.9s ode; tot $0.31) | **4/12** ($1.541 · 168.4s api · 61.5s ode; tot $18.49) | **1/12** ($0.580 · 471.1s api · 89.7s ode; tot $6.96) | **5/36** ($0.716; tot $25.76) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible24-ode2-huff-x25519-zfd-c645 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.026 | 116.6 s | 45.9 s | **162.5 s** | $0.31 |
| crucible24-ode2-huff-x25519-zfd-c645 | `gpt-6.2-astra` | 🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 4/12 (33.3%) | $1.541 | 168.4 s | 61.5 s | **229.9 s** | $18.49 |
| crucible24-ode2-huff-x25519-zfd-c645 | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 1/12 (8.3%) | $0.580 | 471.1 s | 89.7 s | **560.7 s** | $6.96 |
| **crucible24-ode2-huff-x25519-zfd-c645** | **All models** | — | **5/36 (13.9%)** | **$0.716** | **252.0 s** | **65.7 s** | **317.7 s** | **$25.76** |

### crucible24-ode2-huff-x25519-zfd-c645 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.031 | 151.1 s | 102.5 s | **253.6 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.029 | 146.0 s | 2.1 s | **148.1 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.024 | 80.3 s | 358.5 s | **438.8 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.015 | 48.7 s | 2.0 s | **50.8 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.732 | 192.7 s | 135.7 s | **328.5 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $2.024 | 221.2 s | 111.7 s | **332.9 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.886 | 185.5 s | 138.0 s | **323.5 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.978 | 196.8 s | 90.4 s | **287.3 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.706 | 594.2 s | 88.5 s | **682.6 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.686 | 567.9 s | 171.5 s | **739.3 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.761 | 622.5 s | 351.4 s | **973.9 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.717 | 583.2 s | 172.5 s | **755.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.028 | 129.8 s | 2.9 s | **132.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.019 | 94.4 s | 4.4 s | **98.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.032 | 153.0 s | 1.9 s | **154.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.021 | 76.6 s | 6.3 s | **83.0 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.098 | 118.5 s | 63.3 s | **181.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $0.832 | 86.5 s | 21.1 s | **107.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $0.920 | 89.1 s | 21.7 s | **110.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $0.897 | 85.0 s | 23.1 s | **108.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟩 PASS | $0.436 | 356.8 s | 62.4 s | **419.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.368 | 282.6 s | 56.1 s | **338.7 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.522 | 422.8 s | 64.6 s | **487.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.391 | 293.5 s | 29.7 s | **323.2 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.019 | 79.7 s | 24.7 s | **104.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.037 | 221.3 s | 23.1 s | **244.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.026 | 104.8 s | 18.5 s | **123.3 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.025 | 113.2 s | 3.9 s | **117.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.905 | 237.2 s | 45.8 s | **282.9 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.617 | 189.0 s | 33.2 s | **222.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.770 | 208.9 s | 27.2 s | **236.1 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.832 | 210.3 s | 27.1 s | **237.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.559 | 463.0 s | 25.9 s | **489.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.558 | 449.0 s | 25.0 s | **474.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.698 | 572.1 s | 2.7 s | **574.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.559 | 445.2 s | 25.6 s | **470.8 s** |

### Paired Baseline Delta (`results-crucible23-ode2-huff-x25519-zfd-c642.json` -> `results-crucible24-ode2-huff-x25519-zfd-c645.json`)
- **Matched cells:** 36 | **Strict passes:** 5 -> **5** (+0) | **Spend:** `$25.95` -> `$25.76`
- **FAIL -> PASS flips:** `zstd_frame_decode`/gpt-6.2-sol/arm64/exp_prompt
- **PASS -> FAIL flips:**
  - `x25519` `gpt-6.2-astra` `arm64` `exp_prompt`: `['call_contract_args', 'arith_need_entail', 'passed']` -> `['compile_or_parse_error', 'place_error', 'arith_need_entail', 'arith_need_compare', 'spec_need_open']`
- **Passing in both:** `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_compare` | 34 | 15 | **-19** |
| `arith_need_entail` | 43 | 61 | **+18** |
| `trace_refusal` | 22 | 11 | **-11** |
| `place_error` | 7 | 15 | **+8** |
| `stack_budget_exceeded` | 5 | 0 | **-5** |
| `unsupported_spec_or_hl` | 7 | 2 | **-5** |
| `compile_or_parse_error` | 35 | 39 | **+4** |
| `spec_need_open` | 2 | 6 | **+4** |
| `spec_fact_form` | 0 | 2 | **+2** |
| `call_contract_args` | 2 | 3 | **+1** |
| `kept_reg_refusal` | 0 | 1 | **+1** |
| `other` | 2 | 1 | **-1** |
| `prover_fast_fail` | 0 | 1 | **+1** |
| `concrete_counterexample` | 1 | 1 | **+0** |
| `no_candidate` | 2 | 2 | **+0** |
| `passed` | 5 | 5 | **+0** |
| `reg_alloc_no_free_reg` | 8 | 8 | **+0** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 2/18 vs `exp_prompt` 3/18 | **Latency:** `exp_selfload` faster on 14/18 pairs by active wall time (API+tool mean: 285.5s vs 349.9s)
- **No LOAD turns issued:** 1/18 (`zstd_frame_decode__claude-haiku-5.5__x86_64__exp_selfload`)
- **Skipped `field_notes.md`:** 1/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** 6 zero-history bug + Two-Way Wirth audits across `09c2d76..73fe056` (`$0.5245`) landed in `f4f38da`: preserved caller `in_spec` and renamed `saw_undecided_split` in `proof-core/prove.py`, merged `_place_line`/`_place_meta` into `_last_place` with full lowered `fact`/`wrote` obligation checks in `lang/ode_hl.py`, deduplicated `_DECL_SOFT_KW` in `lang/ode2_parse.py`, and restricted local-buffer `NamedType` checks to `self.tm.structs` in `lang/ode2_lower.py`. Crucible 24 4-agent post-mortem ran across all 104 clusters and 44 required dispositions (`$2.6292`, `POSTMORTEM_GATE_OK`).
- **Steps 4–5 (Harness Bugs & Speedups):** All 6/6 `--dry-run --no-ref-cache` reference controls passed `ode pack`, `ode audit`, strict `ode-verify2` (without `direct_rows`), and real-silicon native tests (`50/50`, `26/26`, `56/56`). Live suite completed 36/36 cells (`20.3m`, `$25.76`, `-$0.19` vs. C23) with zero output-length truncations and zero API-error rounds. `5e13778` classified the lone `other` refusal (`other_8228f603` -> `return_address_refusal`) and `for`-loop bound trace refusals (`must be trace-authorized` -> `trace_refusal`).
- **Step 6 (Verifiers):** Zero `odeverify` vs. `ode-verify2` disagreements across all 5 strict passes (`verify2=5/5`, `native=5/5`) under strict `expr.rs` parity (`direct_rows` removed in `e8d4580`). `M2 = 0`; `test_sound.py` 3/3 OK; all 11 protected Lean pure theorems intact.
- **Step 7 (Compiler / Prover / Adviser):** Pre-run zero-M2 prover fixes (`73fe056`) cut `arith_need_compare` by more than half (`34 -> 15`, `-19`), enabled the first pure Ode 2.0 `gpt-6.2-sol` strict pass (`zstd_frame_decode` arm64, `$0.44`), and eliminated `stack_budget_exceeded` (`5 -> 0`). Post-run `5e13778` closed 4 real compiler/prover defects (`M1 <= 0, M2 = 0`): (1) shared `tail_call_eligible` between `lang/hl_alloc.py` and `lang/ode_hl.py` so `preserves_all` non-tail fallback saves `x30` on AArch64 and aligns stack on x86-64 (`read_fcs` -> `shown`), (2) expanded standalone void `inline fn` calls at `Block.tail_expr` via the statement path (`lang/ode2_proto.py`, 4 rounds), (3) deleted the bogus `.call` -> `rax` clobber override in `proof-core/prove.py` so void `preserves_all` loops keep `rax` on x86-64 (saved C24 `gpt-6.2-sol` x86-64 `x25519` R5 passes both Lean 4 and Rust!), and (4) normalized byte-indexed prefix bounds on `&out [u8; N]` against `le_bytes(eb, [...])` specs (`lang/ode2_lower.py`, `make_offsets` -> `shown` in both verifiers).
- **Step 8 (Docs & Error Messages):** `5e13778` fixed kept-register refusal hints in `lang/ode_tool.py` to name the exact refused register (`rax` instead of `rbp, rbx`), guarded `need compare` branch advice on `trace`-clean subjects, added clear lexer errors for `<<<` and `==>` in `lang/ode2_parse.py`, and updated `docs/QUICKSTART.md` in place (`3,474` words, below `3,500` cap). Added causal dual-ISA suite `lang/test_crucible24_fixes.py` (5/5 OK; full WH `./run-tests.sh` 347 passed, 3 skipped).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Sustained `5/36` strict passes with model broadening and major failure-mode shifts:** `gpt-6.2-astra` repeated its **4/4 (100%)** sweep on `zstd_frame_decode` (`3,640 B`, `3,781 B`, `4,368 B`, `6,072 B`, all 50/50 native) and **`gpt-6.2-sol` achieved its first pure Ode 2.0 strict pass** (`zstd_frame_decode` arm64, `6,492 B`, `$0.44`, `verify2=True`, `native=pass 50/50`), while `arith_need_compare` dropped `34 -> 15` (`-19`), `trace_refusal` dropped `22 -> 11` (`-11`), `stack_budget_exceeded` dropped `5 -> 0` (`-5`), and `unsupported_spec_or_hl` dropped `7 -> 2` (`-5`).
- **Four real compiler/prover bugs exposed and closed with zero verifier growth (`5e13778`):** Replaying the saved C24 `gpt-6.2-sol` x86-64 `x25519` R5 candidate on `5e13778` now verifies `shown` in both Lean 4 and Rust (fixing the 1-line `prove.py` `.call`/`rax` bug), and both `read_fcs` (AArch64 `x30` tail-call fallback) and `make_offsets` (`le_bytes(8)` byte-to-element prefix) verify `shown` on both verifiers. Surviving Step 9 frontier items: eliminating per-byte header recomputation in `zstd_frame_decode` passes via materialized payload contracts (`M1 = 0, M2 = 0`), and evaluating single-step bit helper contracts on `x25519` loop back-edges (`781eb5bd`) before considering any loop-arrival split proposal.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_compare_e7edec24` | `arith_need_compare` | 15 (3) | `fixed` | `5e13778` — Cut `arith_need_compare` from 34 -> 15 (-19) via `73fe056` and fixed `ode_tool.py` `need compare` trace advice in `5e137 |
| `cluster:arith_need_entail_781eb5bd` | `arith_need_entail` | 4 (2) | `deferred` | X25519 Sol arm64 loop back-edge bit decision (0/1) inside `mul51_loop`; updated Quickstart case-vs-bound guidance in `5e |
| `cluster:place_error_84632a61` | `place_error` | 2 (2) | `model_limit` | Haiku incomplete candidates: Huffman decoder omitted output-prefix invariant through conditional stores/padding, and X25 |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 9 (1) | `model_limit` | Incomplete Haiku X25519 stub and intermediate carry rounds missing limb bounds. |
| `cluster:spec_need_open_4bbceaa1` | `spec_need_open` | 6 (1) | `model_limit` | Astra arm64 `zdouble` combined four short product calls directly into `mont_z2_from_aabb` without using the intermediate |
| `cluster:arith_need_entail_e13393f8` | `arith_need_entail` | 4 (1) | `model_limit` | Intermediate frame decoder rounds omitted `spec.frame_valid(src, src.len) == 0` in the rejection loop; Astra R4 added it |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 3 (1) | `model_limit` | Huffman candidates omitted `ltype <= 1` guard before raw/RLE path. |
| `cluster:call_contract_args_0702bd22` | `call_contract_args` | 3 (1) | `deferred` | X25519 local frame struct args filled field-by-field before `end_product`; deferred to exact per-argument diagnostic ref |
| `cluster:compile_or_parse_error_b1f25cfc` | `compile_or_parse_error` | 3 (1) | `fixed` | `5e13778` — Intentional callable `ensures` rule; fixing void inline tail calls (`5e13778`) removes the alternating Haiku stall betwe |
| `cluster:place_error_0a939f31` | `place_error` | 3 (1) | `model_limit` | Haiku frame decoder kept referencing local scratch buffer `buf` on the RHS of `out[0..i] == buf[0..i]`; intentional rule |
| `cluster:arith_need_entail_0f36a604` | `arith_need_entail` | 2 (1) | `model_limit` | Frame decoder candidate had an impossible branch (`-1 >= 0`) from an inconsistent guard. |
| `cluster:arith_need_entail_2278aa4f` | `arith_need_entail` | 2 (1) | `model_limit` | Astra arm64 Huffman loop invariant omitted `n == 0` exit relation. |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 2 (1) | `model_limit` | Sol x86-64 frame decoder R5 omitted the validated header equation before checking skippable magic at return. |
| `cluster:arith_need_entail_d42abfb6` | `arith_need_entail` | 2 (1) | `model_limit` | Astra arm64 Huffman R5 tested `consumed != 0` without carrying `t < src.len` before indexing `src[t]`. |
| `cluster:spec_fact_form_ca6c0952` | `spec_fact_form` | 2 (1) | `model_limit` | Intentional verifier rule (`Core.lean:3772`): Huffman candidates placed a `spec fn` call directly inside an ordering ine |
| `cluster:trace_refusal_12f204b2` | `trace_refusal` | 2 (1) | `fixed` | `5e13778` — Valid trace refusal on non-trace local `a`; `5e13778` also classifies `for`-bound `must be trace-authorized` errors unde |
| `cluster:arith_need_entail_204474b2` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 X25519 R5 omitted `n == 0` exit relation in loop invariant. |
| `cluster:arith_need_entail_99310c28` | `arith_need_entail` | 1 (1) | `model_limit` | Astra x86-64 X25519 R5 omitted `bit <= 1` bound in ladder invariant. |
| `cluster:arith_need_entail_998796c2` | `arith_need_entail` | 1 (1) | `model_limit` | Astra x86-64 Huffman R5 omitted `t < src.len` guard before indexing `src[t]`. |
| `cluster:arith_need_entail_b014bc5c` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku arm64 frame decoder R5 omitted length guard `n >= 24` before 24-byte block read. |
| `cluster:compile_or_parse_error_25ccbe46` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional rule: Haiku omitted `ensures` on callable `fn hdr_flag`. |
| `cluster:kept_reg_refusal_8f89a213` | `kept_reg_refusal` | 1 (1) | `fixed` | `5e13778` — Removed bogus `.call` -> `rax` clobber override in `proof-core/prove.py` so void callees with `preserves(..., rax, ...)` |
| `cluster:place_error_228a07d0` | `place_error` | 1 (1) | `model_limit` | Intentional rule: Haiku frame decoder captured local buffer `pl` inside output-prefix comprehension. |
| `cluster:place_error_2b2dd32b` | `place_error` | 1 (1) | `model_limit` | Intentional constant-delta range rule: Sol Huffman joined pair-written `2*i` prefix with odd-byte cursor without proving |
| `cluster:place_error_d1b1d260` | `place_error` | 1 (1) | `fixed` | `5e13778` — Normalized byte-indexed prefix bounds on `&out [u8; N]` against `le_bytes(eb, [...])` specs to exact element counts in ` |
| `cluster:prover_fast_fail_e2f0d456` | `prover_fast_fail` | 1 (1) | `model_limit` | Sol arm64 X25519 R5 hit fast-fail `need branch` on an open control condition in a large helper. |
| `cluster:reg_alloc_no_free_reg_618d81ea` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Intentional zero-hidden-spill policy: Haiku x86-64 Huffman kept >6 call-preserved scalars live without `frame(x86_64)`. |
| `cluster:arith_need_entail_853f8da2` | `arith_need_entail` | 6 (0) | `model_limit` | Intermediate frame decoder rounds missing header case split; all four Astra cells and Sol arm64 prompt passed strictly. |
| `cluster:arith_need_entail_96704064` | `arith_need_entail` | 4 (0) | `model_limit` | Intermediate rounds missing loop bound before indexing. |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 4 (0) | `model_limit` | Intentional Ode rule: Haiku initialized `var` with `=` instead of `:=` (diagnostic already cites `:=`). |
| `cluster:compile_or_parse_error_789a6336` | `compile_or_parse_error` | 3 (0) | `model_limit` | Intentional Ode explicit call-order rule: candidate nested runtime calls inside expressions. |
| `cluster:arith_need_entail_63c4d729` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate frame decoder rounds omitted header validity relation in payload loop. |
| `cluster:compile_or_parse_error_8bdfdfd2` | `compile_or_parse_error` | 2 (0) | `fixed` | `5e13778` — Expanded standalone void `inline fn` calls at `Block.tail_expr` via the statement path in `lang/ode2_proto.py` while kee |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 2 (0) | `model_limit` | Haiku x86-64 X25519 emitted prose-only replies on R1-R2 before emitting `.ode` source. |
| `cluster:other_8228f603` | `other` | 1 (0) | `fixed` | `5e13778` — Shared `tail_call_eligible` between frame planning (`lang/hl_alloc.py`) and emission (`lang/ode_hl.py`) so `preserves_al |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `fixed` | `5e13778` — R5 spent 197.5 s in `pack` only because `prove.py:1035` dropped `rax` from loop `keep`; fixed in `5e13778` (saved R5 now |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | Dominated by `gpt-6.2-sol` API generation latency (583 s across 5 rounds); compact prompt / patch-reply arm deferred to  |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | Dominated by `gpt-6.2-sol` API generation latency (568 s across 5 rounds); compact prompt arm deferred to a dedicated pr |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Dominated by `gpt-6.2-sol` API generation latency (594 s across 5 rounds); compact prompt arm deferred to a dedicated pr |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Dominated by `gpt-6.2-sol` API generation latency (572 s across 5 rounds, 2.7 s tool time); compact prompt arm deferred  |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Dominated by `gpt-6.2-sol` API generation latency (463 s across 5 rounds); compact prompt arm deferred to a dedicated ha |
| `straggler:zstd_frame_decode__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Queued behind Wave 1 X25519 Sol/Astra cells (487 s active); model x task x target duration estimation deferred to a dedi |
| `surge:arith_need_entail` | `arith_need_entail` | 61 (0) | `fixed` | `5e13778` — Audited the +18 `arith_need_entail` shift (43 -> 61): direct downstream result of `73fe056` clearing `arith_need_compare |
| `surge:place_error` | `place_error` | 15 (0) | `fixed` | `5e13778` — Audited the +8 `place_error` shift (7 -> 15): driven by early lowering checks catching local-buffer prefix RHS (`place_e |

### Automated Smell Hits
- `framerun_join_or_multibyte`: 1 files
