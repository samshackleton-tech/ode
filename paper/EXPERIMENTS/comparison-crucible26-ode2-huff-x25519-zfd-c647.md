# Ode Crucible Report: `crucible26-ode2-huff-x25519-zfd-c647`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Cells:** 36 | **Strict passes:** 7/36 | **Verify2:** 7 | **Native:** 7 | **Spend:** `$25.9330`

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible26-ode2-huff-x25519-zfd-c647 | `x25519` | 🟥🟥🟥🟥 ($0.029 · 132.6s api · 74.5s ode) | 🟥🟥🟥🟩 ($1.962 · 222.0s api · 262.5s ode) | 🟥🟥🟥🟥 ($0.699 · 582.6s api · 359.7s ode) | **1/12** ($0.897 · 312.4s api · 232.2s ode) |
| crucible26-ode2-huff-x25519-zfd-c647 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.032 · 161.1s api · 7.2s ode) | 🟩🟥🟩🟩 ($1.073 · 128.8s api · 43.8s ode) | 🟩🟥🟩🟩 ($0.360 · 278.0s api · 25.9s ode) | **6/12** ($0.488 · 189.3s api · 25.6s ode) |
| crucible26-ode2-huff-x25519-zfd-c647 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.018 · 70.0s api · 12.5s ode) | 🟥🟥🟥🟥 ($1.715 · 207.8s api · 36.5s ode) | 🟥🟥🟥🟥 ($0.596 · 484.3s api · 12.8s ode) | **0/12** ($0.776 · 254.0s api · 20.6s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.026 · 121.2s api · 31.4s ode; tot $0.31) | **4/12** ($1.583 · 186.2s api · 114.3s ode; tot $19.00) | **3/12** ($0.552 · 448.3s api · 132.8s ode; tot $6.62) | **7/36** ($0.720; tot $25.93) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible26-ode2-huff-x25519-zfd-c647 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.026 | 121.2 s | 31.4 s | **152.6 s** | $0.31 |
| crucible26-ode2-huff-x25519-zfd-c647 | `gpt-6.2-astra` | 🟥🟩🟥🟥🟥🟥🟥🟩🟥🟩🟩🟥 | 4/12 (33.3%) | $1.583 | 186.2 s | 114.3 s | **300.5 s** | $19.00 |
| crucible26-ode2-huff-x25519-zfd-c647 | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟥🟥🟩🟥🟥🟩🟥 | 3/12 (25.0%) | $0.552 | 448.3 s | 132.8 s | **581.1 s** | $6.62 |
| **crucible26-ode2-huff-x25519-zfd-c647** | **All models** | — | **7/36 (19.4%)** | **$0.720** | **251.9 s** | **92.8 s** | **344.7 s** | **$25.93** |

### crucible26-ode2-huff-x25519-zfd-c647 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.047 | 253.6 s | 41.4 s | **295.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.018 | 63.3 s | 139.8 s | **203.1 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.036 | 159.3 s | 7.0 s | **166.4 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.015 | 54.0 s | 109.8 s | **163.8 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.788 | 196.9 s | 125.3 s | **322.2 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.867 | 207.9 s | 189.1 s | **397.0 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $2.218 | 261.0 s | 452.1 s | **713.0 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.976 | 222.4 s | 283.4 s | **505.8 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.724 | 613.9 s | 991.8 s | **1605.7 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.666 | 562.8 s | 118.0 s | **680.9 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.718 | 592.5 s | 193.4 s | **785.9 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.686 | 561.4 s | 135.5 s | **696.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.030 | 145.0 s | 5.3 s | **150.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.029 | 158.6 s | 11.7 s | **170.3 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.036 | 178.7 s | 8.3 s | **187.0 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.032 | 162.0 s | 3.4 s | **165.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $0.787 | 85.3 s | 20.0 s | **105.3 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.423 | 186.6 s | 110.9 s | **297.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.117 | 131.1 s | 26.4 s | **157.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $0.964 | 112.3 s | 18.0 s | **130.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟩 PASS | $0.298 | 235.8 s | 32.1 s | **267.9 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.409 | 327.7 s | 7.6 s | **335.3 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟩 PASS | $0.380 | 293.1 s | 33.9 s | **327.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟩 PASS | $0.354 | 255.3 s | 30.1 s | **285.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.019 | 73.5 s | 8.9 s | **82.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.014 | 62.7 s | 9.4 s | **72.1 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.025 | 92.0 s | 25.7 s | **117.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.014 | 51.7 s | 6.1 s | **57.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.606 | 200.3 s | 35.5 s | **235.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.596 | 200.2 s | 43.0 s | **243.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.781 | 207.8 s | 33.9 s | **241.7 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.877 | 222.7 s | 33.7 s | **256.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.581 | 487.1 s | 12.3 s | **499.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.529 | 424.6 s | 30.1 s | **454.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.701 | 573.3 s | 5.1 s | **578.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.573 | 452.2 s | 3.8 s | **456.0 s** |

### Paired Baseline Delta (`results-crucible25-ode2-huff-x25519-zfd-c646.json` -> `results-crucible26-ode2-huff-x25519-zfd-c647.json`)
- **Matched cells:** 36 | **Strict passes:** 8 -> **7** (-1) | **Spend:** `$27.01` -> `$25.93`
- **FAIL -> PASS flips:** `x25519`/gpt-6.2-astra/x86_64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-sol/x86_64/exp_prompt
- **PASS -> FAIL flips:**
  - `x25519` `gpt-6.2-astra` `arm64` `exp_prompt`: `['arith_need_entail', 'arith_need_compare', 'arith_need_entail', 'arith_need_entail', 'passed']` -> `['place_error', 'compile_or_parse_error', 'concrete_counterexample', 'arith_need_compare', 'arith_need_entail']`
  - `x25519` `gpt-6.2-astra` `x86_64` `exp_prompt`: `['arith_need_entail', 'unsupported_spec_or_hl', 'spec_need_open', 'arith_need_entail', 'passed']` -> `['place_error', 'arith_need_entail', 'arith_need_entail', 'arith_need_compare', 'place_error']`
  - `zstd_frame_decode` `gpt-6.2-astra` `arm64` `exp_selfload`: `['arith_need_entail', 'arith_need_entail', 'passed']` -> `['arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail', 'arith_need_entail']`
  - `zstd_frame_decode` `gpt-6.2-sol` `arm64` `exp_selfload`: `['arith_need_entail', 'arith_need_entail', 'passed']` -> `['concrete_counterexample', 'concrete_counterexample', 'concrete_counterexample', 'concrete_counterexample', 'concrete_counterexample']`
- **Passing in both:** `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload, `zstd_frame_decode`/gpt-6.2-sol/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-sol/x86_64/exp_selfload

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `concrete_counterexample` | 2 | 13 | **+11** |
| `arith_need_entail` | 66 | 57 | **-9** |
| `place_error` | 5 | 10 | **+5** |
| `call_contract_args` | 4 | 0 | **-4** |
| `reg_alloc_no_free_reg` | 15 | 11 | **-4** |
| `compile_or_parse_error` | 23 | 26 | **+3** |
| `other` | 3 | 0 | **-3** |
| `arith_need_compare` | 21 | 19 | **-2** |
| `stack_budget_exceeded` | 4 | 6 | **+2** |
| `no_candidate` | 1 | 2 | **+1** |
| `passed` | 8 | 7 | **-1** |
| `spec_fact_form` | 0 | 1 | **+1** |
| `spec_need_open` | 4 | 3 | **-1** |
| `trace_refusal` | 15 | 16 | **+1** |
| `unsupported_spec_or_hl` | 2 | 1 | **-1** |

### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)
- **Matched pairs:** 18 | **Passes:** `exp_selfload` 3/18 vs `exp_prompt` 4/18 | **Latency:** `exp_selfload` faster on 12/18 pairs by active wall time (API+tool mean: 309.5s vs 379.9s)
- **No LOAD turns issued:** 1/18 (`x25519__claude-haiku-5.5__arm64__exp_selfload`)
- **Skipped `field_notes.md`:** 1/18

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits):** Before launch, `629cd89` wrapped non-bare private `[u8; N]` comprehension `spec fn` bodies into `__ode2_elem_<sf>` so `Core.lean:frameRunOf` tracks local buffers as `FrameRun` across joins while keeping exported/imported `.ocl` Contract IDs byte-identical, and sharpened `inline fn` vs contracted `fn` call-contract hints. The 6-auditor fresh-context review (`$0.5056`, `4fd7b4d`) caught and fixed three edge cases before launch: skipping self-recursive `[u8; N]` `spec fn` lifts, unifying spec-key lookup through `self.tm.mod_maps` (fixing `use_aliases` set-vs-dict resolution and local-binding shadowing), and emitting both `0 <= v` and `v <= ub` for narrow integer locals at `join invariant`.
- **Steps 4–5 (Harness Bugs & Speedups):** `52f850f` closed a reporting-integrity gap in `paper/EXPERIMENTS/crucible_postmortem.py` by binding `validate_postmortem_gate` to `triage_dossier.json`'s exact required disposition ID set (rejecting empty lists, missing IDs, duplicates, unknown extra IDs, and stale `run_dir` provenance), and fixed `paper/EXPERIMENTS/run_suite.py` classifier priority so `call_contract_args` and `call_write_contract` run before `place_error` and ignore `hint:` lines when matching `local buffer` (recovering all 4 misclassified `place_error_50f62ae4` rounds). Total suite spend fell `$1.08` (`$27.01 -> $25.93`) with zero `other` refusals (`3 -> 0`), zero truncations, and zero API errors; wall time was dominated by `x25519__gpt-6.2-sol__arm64__exp_prompt` (`614s` API + `992s` pack across R2–R5), queued for focused prover work-budget study.
- **Step 6 (Verifiers):** Zero Lean/Rust parity mismatches (`7/7` strict passes verified identically by `odeverify` and `ode-verify2` and passed real-silicon native checks); `Core.lean` and `verify2-rs` had zero edits (`M2 = 0`).
- **Step 7 (Compiler / Prover / Adviser):** Crucible 26 confirmed `629cd89`'s private `[u8; N]` comprehension lift (zero regressions on exported contracts, `arith_need_entail` `66 -> 57`, `reg_alloc_no_free_reg` `15 -> 11`, first `exp_selfload` x86-64 `x25519` pass at `9,310 B`, and first `gpt-6.2-sol` x86-64 `exp_prompt` `zstd_frame_decode` pass at `$0.38`). Two `M2 = 0` prover search opportunities (`v79 (8..8)` singleton `need compare` in Astra x86-64 X25519 R4 and held `consume` equality matching before opening `cbit` in Sol X25519) were captured for dedicated replay.
- **Step 8 (Docs & Error Messages):** `52f850f` added a targeted runtime `.u16` diagnostic naming `std/bytes.ode` `load_u16_le` (clearing the sole `unsupported_spec_or_hl` round), removed the dead-end helper-materialization hint from local-buffer output-prefix errors (`out[0..i] == buf[0..i]`), narrowed `||` invariant advice to adjacent integers, stopped recommending `unroll` joins at function-return depth limits, updated `docs/QUICKSTART.md` in place (`3,477` words), and added causal regression coverage in `lang/test_crucible26_fixes.py` (WH `ODE_PROOF_CACHE=0 ./run-tests.sh` 355 passed, 3 skipped; `test_crucible_postmortem.py` 10/10; `test_hl_matrix.py` 6/6; `test_sound.py` 3/3; `test_cold_edit.py` 3/3).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Surviving failures across the 36 cells (`7/36`, `6/12` `zstd_frame_decode`, `1/12` `x25519`, `0/12` `zstd_huffman_literals`):**
  1. **`concrete_counterexample` (`2 -> 13`, `+11`):** Every one was a real arithmetic defect caught in `<2s` before proof search, led by Sol arm64 `zstd_frame_decode` `exp_selfload` writing `t >> 31` instead of XXH64 `t >> 33` (`8589934592 == 2^33` in `zstd_xxh64_spec.ode:21`) across all 5 rounds and Haiku X25519 field arithmetic bugs.
  2. **`x25519` (`1/12`, Astra x86-64 `exp_selfload` R5 passed):** Astra arm64 R5 missed only the loop-exit relation `n == 0`, Astra x86-64 prompt R4 stalled on a singleton `8..8` vs `8` `need compare` after 6,000 queries, and Sol X25519 hit back-edge `step51_w`/`cbit` search (`0..1`) where prioritizing held `consume` equalities can decide the step without unfolding `cbit`.
  3. **`zstd_huffman_literals` (`0/12`):** Candidate final rounds split cleanly across missing packed source-interval bounds (`p + 1 + (i >> 1) < src.len`), missing helper postconditions (`cap > s` from `maxbits`), `var x: u64` instead of `u8` across a join, intentional zero-hidden-spill register pressure without `frame(...)`, and `call_contract_args` refusals (previously masked as `place_error`).
  4. **All 47/47 required dispositions resolved** under the tightened exact-ID-set `POSTMORTEM_GATE_OK` (`M1 = 0, M2 = 0`; zero new language proposals required).

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_compare_e7edec24` | `arith_need_compare` | 19 (3) | `deferred` | 13/19 rounds are incomplete Haiku placeholders; remaining Astra x86-64 R4 ladder singleton comparison (`8..8` vs `8` aft |
| `cluster:arith_need_entail_781eb5bd` | `arith_need_entail` | 5 (2) | `deferred` | Sol X25519 loop back-edge `step51_w`/`cbit` bit decision (`0..1`); prioritizing held `consume` equality before opening ` |
| `cluster:place_error_50f62ae4` | `place_error` | 4 (2) | `fixed` | `52f850f` — Fixed classifier priority in `paper/EXPERIMENTS/run_suite.py` (check `call_contract_args` before `place_error` and ignor |
| `cluster:concrete_counterexample_e928e41d` | `concrete_counterexample` | 6 (1) | `model_limit` | Verified real candidate bug: Sol arm64 self-load wrote `t >> 31` instead of XXH64 `t >> 33` (`8589934592 == 2^33` in `zs |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 4 (1) | `deferred` | X25519 R4 byte-level carry search before R5 word-contract factoring (Astra x86-64 self-load factored on R5 and passed st |
| `cluster:arith_need_entail_28d412c8` | `arith_need_entail` | 2 (1) | `model_limit` | Astra x86-64 Huffman self-load R5 omitted the packed source interval bound `p + 1 + (i >> 1) < src.len` in its loop inva |
| `cluster:compile_or_parse_error_33eb9b85` | `compile_or_parse_error` | 2 (1) | `model_limit` | Intentional Ode explicit call-order rule: candidates placed runtime calls inside store values instead of binding sequent |
| `cluster:compile_or_parse_error_69ff6161` | `compile_or_parse_error` | 2 (1) | `model_limit` | Intentional Ode syntax rule: Haiku initialized `var` with `=` instead of `:=`. |
| `cluster:concrete_counterexample_06f71cc5` | `concrete_counterexample` | 2 (1) | `model_limit` | Haiku x86-64 X25519 R4-R5 had wrong field arithmetic (expected 149) caught by concrete counterexample prefilter. |
| `cluster:reg_alloc_no_free_reg_eeb180a1` | `reg_alloc_no_free_reg` | 2 (1) | `model_limit` | Intentional zero-hidden-spill policy: Sol arm64 Huffman R5 kept 10 call-preserved values live across `stream` calls with |
| `cluster:arith_need_entail_0f36a604` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku x86-64 frame decoder R5 used a stop-flag iteration that did not decrease `sn - p`. |
| `cluster:arith_need_entail_17550a27` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 Huffman R5 omitted the packed source interval bound before indexing `src`. |
| `cluster:arith_need_entail_204474b2` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 X25519 R5 omitted `n == 0` exit relation in loop invariant. |
| `cluster:arith_need_entail_23826313` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku arm64 frame decoder R5 omitted `n >= 16` loop-exit relation. |
| `cluster:arith_need_entail_458ae147` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 frame decoder self-load R5 combined two `spec.u32_le` calls against `xxh.u64_le` without aligning the helper |
| `cluster:arith_need_entail_99a360c2` | `arith_need_entail` | 1 (1) | `model_limit` | Haiku arm64 X25519 R5 left a field-reduction carry relation missing. |
| `cluster:arith_need_entail_b5c0dbc2` | `arith_need_entail` | 1 (1) | `model_limit` | Sol arm64 Huffman self-load R5 used `var x: u64` instead of `u8` across a join without stating `x <= 255`. |
| `cluster:arith_need_entail_be577394` | `arith_need_entail` | 1 (1) | `model_limit` | Astra arm64 Huffman self-load R5 checked `cap > s` inside `maxbits` without exporting that relation before subtracting i |
| `cluster:compile_or_parse_error_3f615f47` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional measure rule: Sol x86-64 Huffman self-load R5 updated loop measure `s` before `join invariant` instead of co |
| `cluster:compile_or_parse_error_7cf8e669` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional explicit call-order rule: Haiku placed a runtime call directly inside an `if` condition. |
| `cluster:compile_or_parse_error_98b4056d` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional struct-contract rule: Haiku omitted fields `l1..l4` from `Fe5` postcondition. |
| `cluster:place_error_0e2f73d3` | `place_error` | 1 (1) | `model_limit` | Intentional memory rule: Haiku wrote to local scratch array `tmp[i]` at a symbolic index. |
| `cluster:reg_alloc_no_free_reg_5306ad88` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Intentional zero-hidden-spill policy: Haiku x86-64 Huffman kept >13 live values without `frame(x86_64)`. |
| `cluster:reg_alloc_no_free_reg_bbf4db39` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Intentional zero-hidden-spill policy: Sol x86-64 Huffman kept all 6 call-preserved registers occupied at `for i` without |
| `cluster:spec_need_open_39789a8e` | `spec_need_open` | 1 (1) | `fixed` | `52f850f` — Astra x86-64 Huffman R5 did not name the completed sum/validity at a contracted boundary; `52f850f` also fixed `ode_tool |
| `cluster:arith_need_entail_853f8da2` | `arith_need_entail` | 7 (0) | `model_limit` | Intermediate frame decoder rounds missing header case split; 6/8 Astra+Sol frame decoder cells passed strictly. |
| `cluster:trace_refusal_9c3b083e` | `trace_refusal` | 3 (0) | `model_limit` | Valid trace refusal on intermediate Huffman rounds branching on non-trace locals. |
| `cluster:arith_need_entail_48d288d1` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate Huffman rounds omitted `ltype <= 1` guard before raw/RLE path. |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate frame decoder rounds omitted magic/header equation. |
| `cluster:arith_need_entail_63c4d729` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate frame decoder rounds omitted header validity relation in payload loop. |
| `cluster:arith_need_entail_6538c6cf` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate rounds missing range bound. |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 2 (0) | `model_limit` | Intermediate Haiku rounds emitted prose without a `.ode` code block. |
| `cluster:place_error_979e0b71` | `place_error` | 2 (0) | `fixed` | `52f850f` — Intentional local-buffer prefix restriction; `52f850f` removed the dead-end helper-materialization hint in `lang/ode2_lo |
| `cluster:stack_budget_exceeded_d566ae5f` | `stack_budget_exceeded` | 2 (0) | `model_limit` | Intermediate Haiku rounds declared `stack(0)` for helpers requiring stack storage. |
| `cluster:trace_refusal_6eb93d9a` | `trace_refusal` | 2 (0) | `model_limit` | Valid trace refusal on intermediate rounds branching on non-trace locals. |
| `cluster:trace_refusal_b3b7dc9f` | `trace_refusal` | 2 (0) | `model_limit` | Valid trace refusal on intermediate rounds indexing with non-trace values. |
| `cluster:trace_refusal_c4c18375` | `trace_refusal` | 2 (0) | `model_limit` | Valid trace refusal on intermediate rounds with non-trace loop bounds. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Critical-path tail (614 s API + 992 s pack across R2-R5); piloting a lower first-tier deterministic work budget and comp |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 592 s Sol API latency + 193 s pack; compact repair prompt and API/pack queue separation deferred to dedicated harness st |
| `straggler:x25519__gpt-6.2-astra__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 261 s API + 452 s pack (278 s in R4 ladder); deterministic first-tier prover work budget study deferred. |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | 561 s Sol API latency + 136 s pack; compact repair prompt study deferred. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | 563 s Sol API latency + 118 s pack; compact repair prompt study deferred. |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 573 s Sol API latency (5.1 s tool); compact repair prompt study deferred. |
| `straggler:x25519__gpt-6.2-astra__x86_64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | Passed strictly on R5 (9,310 B, 26/26 native); R4 spent 195 s in pack before R5 factored word contracts. |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 487 s Sol API latency (12.3 s tool); compact repair prompt study deferred. |
| `surge:concrete_counterexample` | `concrete_counterexample` | 13 (0) | `model_limit` | Audited the +11 `concrete_counterexample` shift (2 -> 13): 5 rounds were Sol arm64 frame decoder repeating `t >> 31` ins |
| `surge:place_error` | `place_error` | 10 (0) | `fixed` | `52f850f` — Audited the +5 `place_error` shift (5 -> 10): 4 of the 5 were `call_contract_args` misclassified because our new hint te |

### Automated Smell Hits
- `call_arity_mismatch`: 1 files
