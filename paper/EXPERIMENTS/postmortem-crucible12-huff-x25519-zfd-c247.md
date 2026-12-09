# Crucible 12 Automated Post-Mortem Archive (`crucible12-huff-x25519-zfd-c247`)

- **Date (UTC):** 2026-12-09 06:33 UTC
- **Run ID:** `crucible12-huff-x25519-zfd-c247` (pre-registration Commit 248 `b2ebe0de8373ba855169f7dd0c5609775ad01eb1`)
- **Baseline:** `paper/EXPERIMENTS/results-crucible11-huff-x25519-zfd-c239.json`
- **Post-Mortem Pipeline:** `crucible.py postmortem --baseline ...` (4 parallel zero-history read-only tool-using sub-agents, `openai/gpt-6.2-sol`, `$2.7648` total)
- **Outer-Loop Sub-Agent Telemetry:**
  - `pm_step45_meta_speedup`: 14/14 (`HIT_TURN_CAP`), 80 calls (0 errs), 123.3s API, 130.0s wall, `$0.7005`
  - `pm_step7_prover_compiler`: 14/14 (`HIT_TURN_CAP`), 113 calls (10 errs — disabled `run_ode_repro` still advertised in `TOOL_SCHEMAS`, fixed in `9b7e8b83`), 223.8s API, 225.3s wall, `$0.6768`
  - `pm_step8_docs_diagnostics`: 14/14 (`HIT_TURN_CAP`), 66 calls (7 errs, same root cause), 115.1s API, 116.6s wall, `$0.5493`
  - `pm_step9_language_design`: 14/14 (`HIT_TURN_CAP`), 109 calls (6 errs, same root cause), 197.3s API, 198.8s wall, `$0.8382`
- **Gate Verdict:** `POSTMORTEM_GATE_OK` (**43/43** required failure clusters, surges, and stragglers resolved; **0 open**)

## Landed Closure Commits

- **Commit 249 (`9b7e8b83`):** Steps 4–5 harness, LPT, classifier, and post-mortem toolset fixes (`also, in fn` stripping, all 5 `other_6302a75e` rounds reclassified to `place_error`/`write_permission_error`, `lt or ge` reclassified to `proof_step_mismatch`, truncation `.diag.txt`, Haiku LPT weight `30 -> 46`, `TOOL_SCHEMAS` omitting disabled `run_ode_repro`, `prereg` pinning `native_harness` + `history_mode`, aligned `triage_run` parity check; 45/45 tests + 4/4 AssertionError fault kills).
- **Commit 250 (`0c107e52`):** Steps 7–8 prover probe pollution fix (`prove.py` recording only `need ` replies in `deepest_said` and starting `t split` at `len(proof)-1` — confirmed on saved C12 artifacts), `hl_ast.py` comparison/assignment guard in `is_hl_body` and `instruction_word` (Sol x25519 R5 parses all 23 fns), `:=` and `writes` diagnostics, accurate `ode_tool.py` hints, and `docs/QUICKSTART.md` (`3,497` words) + `paper/quickstart.pdf` (5p, 0 layout flags; 36/36 + 11/11 tests + 4/4 AssertionError fault kills).

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:spec_unsupported_op_7e388948` | `spec_unsupported_op` | 7 (2) | `fixed` | `0c107e52` — Speculative `t split` probes overwrote `Prover.deepest_said` with `refused: lt or ge is expected` and aborted Pass 2; re |
| `cluster:other_6302a75e` | `other` | 5 (2) | `fixed` | `9b7e8b83` — All 5 saved `other` rounds were Haiku dynamic-index writes into local stack `buf`; classified into `place_error` (local  |
| `cluster:place_error_84632a61` | `place_error` | 4 (2) | `model_limit` | Haiku loops omitted `writes` invariant altogether and wrote placeholder zeros (`TODO`); genuine incomplete candidate cod |
| `cluster:output_token_limit_12148469` | `output_token_limit` | 7 (1) | `fixed` | `9b7e8b83` — Saved 1-line `.rN.diag.txt` on truncation turns and raised Haiku LPT scheduling weight from 30 to 46 so Haiku no longer  |
| `cluster:spec_depth_limit_b4753884` | `spec_depth_limit` | 6 (1) | `model_limit` | Candidate opened nested XXH64 stripe definitions past DEEP=8 instead of factoring contracted lane/stripe helpers; all 3  |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 5 (1) | `model_limit` | Haiku R5 copied zero-filled placeholder to x25519 output; genuine incomplete candidate. |
| `cluster:arith_need_entail_463fc73e` | `arith_need_entail` | 3 (1) | `proposal` | `paper/PROPOSALS/prefix-plus-tail-ensures.md` — Loop certified [0,255) prefix with explicit byte 255 store after loop; tracked in existing prefix-plus-tail ensures prop |
| `cluster:arith_need_entail_21b80418` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate omitted `sn >= 8` header-size relation before entering frame output loop; source invariant omission. |
| `cluster:arith_need_entail_920aa9cf` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate Huffman helper omitted non-empty weight count bound (`nw > 0`) on loop entry; source invariant omission. |
| `cluster:arith_need_compare_1a8608ed` | `arith_need_compare` | 1 (1) | `model_limit` | Astra x25519 arm64 exp_prompt R5 exported inline conditional `invpick` without splitting word selector at caller boundar |
| `cluster:arith_need_compare_2339d950` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate Huffman helper lacked branch comparison fact in 138-inequality context; source proof gap. |
| `cluster:arith_need_compare_3d9e5e20` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate x25519 helper lacked comparison guard in 217-inequality context; source proof gap. |
| `cluster:arith_need_compare_88ddf75c` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate lacked branch comparison fact in 51-inequality context; source invariant omission. |
| `cluster:arith_need_compare_ceb69b87` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate `treepart` delayed testing `which` selector past early returns while spec tests `which` first; splitting helpe |
| `cluster:arith_need_compare_f3a793a2` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate `payload_hash` reparsed frame header losing exact block-tag relation (`0..3` range only); passing Sol self-loa |
| `cluster:arith_need_compare_f6a41684` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate lacked comparison guard in 245-inequality context; source proof gap. |
| `cluster:arith_need_entail_8e7253b2` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate x25519 limb reduction omitted intermediate bound on scaled carry term; passing Astra self-load twins verify cl |
| `cluster:arith_need_entail_b64a0693` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate helper omitted loop bound in `maintains`; source invariant omission. |
| `cluster:arith_need_entail_b9b82dfa` | `arith_need_entail` | 1 (1) | `proposal` | `paper/PROPOSALS/packed-return-projection-bound.md` — Candidate lost tight bound across packed scalar return; tracked in return-projection bound proposal and fixed-buffer pil |
| `cluster:arith_need_entail_d54d94b6` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate omitted input-length guard before buffer access; source bounds omission. |
| `cluster:compile_or_parse_error_4bd7d574` | `compile_or_parse_error` | 1 (1) | `fixed` | `0c107e52` — Haiku wrote `bl = bl - len` which `instruction_word` misread as AArch64 `bl`; excluded `=` from `instruction_word` and a |
| `cluster:compile_or_parse_error_6198e3b4` | `compile_or_parse_error` | 1 (1) | `model_limit` | Intentional inline expansion guard flagged repeated branching wrapping `inline fn` without contract; compiler already di |
| `cluster:compile_or_parse_error_c8f5d2b1` | `compile_or_parse_error` | 1 (1) | `fixed` | `0c107e52` — Sol x25519 R5 multiline `join maintains` line `b == spec.ladder_out(...)` matched `_RAW_ASM_RE` AArch64 `b` branch; guar |
| `cluster:concrete_counterexample_802ff8f2` | `concrete_counterexample` | 1 (1) | `model_limit` | Genuine source bug caught by concrete probe: Haiku frame helper omitted raw-block extent guard before indexed read. |
| `cluster:concrete_counterexample_e928e41d` | `concrete_counterexample` | 1 (1) | `model_limit` | Genuine source bug caught by concrete probe: Haiku x25519 helper returned wrong word value on probe input. |
| `cluster:reg_alloc_no_free_reg_ac6f2235` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Real register pressure in x25519 ladder on x86_64; compiler already tested and suggested 4 exact `stack(x86_64)` placeme |
| `cluster:spec_name_scope_c3138ce0` | `spec_name_scope` | 1 (1) | `model_limit` | Candidate referenced local buffer name `p` inside spec expression where only contract arguments and scalar locals are in |
| `cluster:stack_budget_exceeded_c56d9686` | `stack_budget_exceeded` | 1 (1) | `fixed` | `9b7e8b83` — Haiku arm64 R5 had real helper stack overrun followed by secondary `also, in fn` reg-alloc error; stripped ` also, in fn |
| `cluster:arith_need_entail_dcd6530b` | `arith_need_entail` | 7 (0) | `model_limit` | Intermediate round carry bound `18*v0` in x25519 limb reduction; passing Astra self-load solutions discharged on both IS |
| `cluster:arith_need_entail_d7adf2bb` | `arith_need_entail` | 5 (0) | `model_limit` | Intermediate round exact addition bound `2*v0 + v1 <= 2^64-1`; resolved in later rounds on passing twins. |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate round subtraction guard `v0 >= v1`; source invariant omission. |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 3 (0) | `model_limit` | Haiku submitted pure Markdown prose declining to submit code; `no_candidate` gate cleanly caught all 3 before `pack` (0s |
| `cluster:arith_need_compare_c77d7078` | `arith_need_compare` | 2 (0) | `model_limit` | Intermediate round missing comparison guard in 110-inequality context; source proof gap. |
| `cluster:arith_need_entail_1b324c2b` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate round arithmetic equality gap; source invariant omission. |
| `cluster:arith_need_entail_99310c28` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate round missing 0/1 flag bound in loop `maintains`; source omission. |
| `cluster:compile_or_parse_error_049ab0de` | `compile_or_parse_error` | 2 (0) | `model_limit` | Candidate wrote runtime variable-by-variable scalar `*`; compiler already explains constant-factor rule and finite dispa |
| `cluster:compile_or_parse_error_cd820233` | `compile_or_parse_error` | 2 (0) | `model_limit` | Intentional inline expansion guard on repeated branching helper; compiler directs contracted `fn`. |
| `cluster:reg_alloc_no_free_reg_79c2ed2d` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Intermediate round held `tail` live across 3 decode calls on arm64; compiler already suggested exact 1-line `stack(arm64 |
| `cluster:reg_alloc_no_free_reg_bbf4db39` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Intermediate round exhausted x86_64 call-preserved registers; compiler already printed tested explicit stack placements. |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | R3-R4 x25519 carry proof took 312s (684 inequalities, 32M solver steps) before R5 hit `is_hl_body` bug (fixed in 0c107e5 |
| `surge:reg_alloc_no_free_reg` | `reg_alloc_no_free_reg` | 24 (0) | `fixed` | `9b7e8b83` — Secondary `also, in fn` reg-alloc blocks masked primary compile/stack errors (fixed by stripping secondary blocks in `9b |
| `surge:spec_unsupported_op` | `spec_unsupported_op` | 8 (0) | `fixed` | `0c107e52` — 7 of 8 rounds were `prove.py` speculative probe pollution (`refused: lt or ge is expected`) aborting Pass 2; fixed in `0 |
| `surge:arith_need_compare` | `arith_need_compare` | 20 (0) | `model_limit` | Expected downstream progression as earlier `compile_or_parse_error` (`-10`) and `place_error` (`-10`) dropped sharply; c |

### Automated Smell Hits
- `spec_depth_limit`: 8 files
