# Ode Crucible Report: `crucible16-huff-x25519-zfd-c273`

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)
- **Pre-registration:** Commit 274 `4cfb959880b1769c49848dc30f7f1ab77a5ff401` (`paper/EXPERIMENTS/prereg-crucible16-huff-x25519-zfd-c273.md`, **6/6** dry-run reference controls dual-verified + `NATIVE_PASS` on Linux x86-64 and Apple Silicon `MAP_JIT`).
- **Cells:** 36 (`172` rounds) | **Strict passes:** **7/36** (`+2` vs Crucible 15's `5/36`, `+5` vs Crucible 14's `2/36`, `+6` vs Crucible 13's `1/36`; **zero `PASS -> FAIL` flips**) | **Verify2:** **7/7** (`0` parity divergences) | **Native:** **7/7** (`NATIVE_PASS` 26/26 on all four `x25519` passes and 50/50 on all three `zstd_frame_decode` passes; `0` transport errors) | **Wall:** **`15.6 min`** (`936 s`, down **`4.9 min` / `-24%`** vs Crucible 15 `20.5 min`) | **Spend:** **`$23.5270`** (down **`$2.13`** vs Crucible 15 `$25.66`).
- **Passing cells (7/36, including 4/4 Astra `x25519` sweep and 3/4 Astra `zstd_frame_decode`):**
  - `x25519__gpt-6.2-astra__x86_64__exp_prompt` (R2): `23` fns, `2,549` insns, `13,861 B`, proof `1,134,349 B`, pack `35.46 s`, audit `1.55 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`19.57 s`), `$0.841`.
  - `x25519__gpt-6.2-astra__x86_64__exp_selfload` (R3): `23` fns, `2,586` insns, `13,833 B`, proof `1,154,496 B`, pack `32.09 s`, audit `1.37 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`17.63 s`), `$1.187`.
  - `x25519__gpt-6.2-astra__arm64__exp_selfload` (R4): `24` fns, `2,462` insns, `9,992 B`, proof `987,735 B`, pack `13.58 s`, audit `1.49 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`14.08 s`), `$1.480`.
  - `x25519__gpt-6.2-astra__arm64__exp_prompt` (R5 — **FAIL -> PASS flip**): `24` fns, `2,518` insns, `10,200 B`, proof `2,018,984 B`, pack `13.36 s`, audit `2.05 s`, `verify2=shown`, `NATIVE_PASS 26/26` (`15.79 s`), `$1.675`.
  - `zstd_frame_decode__gpt-6.2-astra__x86_64__exp_prompt` (R3 — **FAIL -> PASS flip**): `25` fns, `1,438` insns, `4,796 B`, proof `116,352 B`, pack `4.97 s`, audit `0.57 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.11 s`), `$0.894`.
  - `zstd_frame_decode__gpt-6.2-astra__arm64__exp_selfload` (R5): `25` fns, `1,203` insns, `4,916 B`, proof `168,746 B`, pack `3.88 s`, audit `0.48 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.76 s`), `$1.340`.
  - `zstd_frame_decode__gpt-6.2-astra__x86_64__exp_selfload` (R5): `29` fns, `1,491` insns, `4,924 B`, proof `114,749 B`, pack `5.50 s`, audit `0.58 s`, `verify2=shown`, `NATIVE_PASS 50/50` (`0.11 s`), `$1.439`.
- **Self-loaded experience audit (key causal finding):** `exp_selfload` scored **4/18** (`$11.90`, `273.0 s` mean, faster on `10/18` pairs) versus `exp_prompt` **3/18** (`$11.63`, `284.4 s` mean). However, **14/18** `exp_selfload` cells loaded `[]` (skipping `field_notes.md`, up from `4/18` in Crucible 15). Root cause: Commit 270's `SYSTEM_PROMPT` sentence instructing models always to emit `.ode` code directly contradicted the user prompt's optional `LOAD` turn. Commit 275 (`0e87c64f`) explicitly exempts optional `LOAD` turns in `SYSTEM_PROMPT` so the self-load delivery arm measures actual experience uptake rather than prompt-size reduction alone.
- **Straggler profile:** Raising `gpt-6.2-sol`'s LPT weight to `55` cut total suite wall time by **`24%`** (`20.5 min -> 15.6 min`) with zero queue wait on the slowest rounds. The two remaining stragglers were both `gpt-6.2-sol` on `x25519` `exp_prompt`: `x86_64` (`568.2 s` = `375.3 s` API across `44.5k` prompt tokens + `192.8 s` local tool including a `116.8 s` R5 proof search) and `arm64` (`527.0 s` = `371.3 s` API + `155.7 s` tool). `claude-haiku-5.5` hit `output_token_limit` twice on R1 (`32,768/32,768` reasoning tokens at `medium` effort); automatic step-down to `low` recovered candidates on R2 in both cells.

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| crucible16-huff-x25519-zfd-c273 | `x25519` | 🟥🟥🟥🟥 ($0.022 · 94.0s api · 50.0s ode) | 🟩🟩🟩🟩 ($1.296 · 115.9s api · 178.4s ode) | 🟥🟥🟥🟥 ($0.579 · 335.0s api · 139.3s ode) | **4/12** ($0.632 · 181.6s api · 122.6s ode) |
| crucible16-huff-x25519-zfd-c273 | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.043 · 257.6s api · 11.4s ode) | 🟥🟩🟩🟩 ($1.245 · 142.3s api · 28.1s ode) | 🟥🟥🟥🟥 ($0.442 · 257.7s api · 30.8s ode) | **3/12** ($0.577 · 219.2s api · 23.4s ode) |
| crucible16-huff-x25519-zfd-c273 | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.043 · 247.5s api · 20.5s ode) | 🟥🟥🟥🟥 ($1.689 · 187.5s api · 57.5s ode) | 🟥🟥🟥🟥 ($0.524 · 303.2s api · 51.6s ode) | **0/12** ($0.752 · 246.1s api · 43.2s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.036 · 199.7s api · 27.3s ode; tot $0.43) | **7/12** ($1.410 · 148.5s api · 88.0s ode; tot $16.92) | **0/12** ($0.515 · 298.6s api · 73.9s ode; tot $6.18) | **7/36** ($0.654; tot $23.53) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| crucible16-huff-x25519-zfd-c273 | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.036 | 199.7 s | 27.3 s | **227.0 s** | $0.43 |
| crucible16-huff-x25519-zfd-c273 | `gpt-6.2-astra` | 🟩🟥🟥🟩🟩🟥🟩🟩🟥🟩🟩🟥 | 7/12 (58.3%) | $1.410 | 148.5 s | 88.0 s | **236.5 s** | $16.92 |
| crucible16-huff-x25519-zfd-c273 | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.515 | 298.6 s | 73.9 s | **372.5 s** | $6.18 |
| **crucible16-huff-x25519-zfd-c273** | **All models** | — | **7/36 (19.4%)** | **$0.654** | **215.6 s** | **63.1 s** | **278.7 s** | **$23.53** |

### crucible16-huff-x25519-zfd-c273 — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.031 | 155.9 s | 3.8 s | **159.7 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.016 | 55.8 s | 79.6 s | **135.3 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.025 | 119.8 s | 59.5 s | **179.4 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.016 | 44.4 s | 57.1 s | **101.6 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.675 | 162.6 s | 252.7 s | **415.3 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.480 | 134.1 s | 208.5 s | **342.6 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $0.841 | 66.2 s | 92.1 s | **158.2 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.187 | 100.8 s | 160.3 s | **261.1 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.628 | 371.3 s | 155.7 s | **527.0 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.473 | 271.6 s | 93.6 s | **365.2 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.630 | 375.3 s | 192.8 s | **568.1 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.584 | 321.7 s | 115.2 s | **436.9 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.045 | 259.6 s | 11.5 s | **271.1 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.045 | 285.9 s | 17.6 s | **303.6 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.031 | 175.6 s | 2.1 s | **177.7 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.050 | 309.1 s | 14.1 s | **323.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.307 | 151.0 s | 34.9 s | **185.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.340 | 175.0 s | 31.7 s | **206.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $0.894 | 80.7 s | 15.4 s | **96.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.439 | 162.5 s | 30.4 s | **193.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.492 | 303.2 s | 29.9 s | **333.1 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.349 | 197.1 s | 29.6 s | **226.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.544 | 313.9 s | 32.4 s | **346.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.383 | 216.6 s | 31.4 s | **248.0 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.047 | 287.1 s | 9.7 s | **296.7 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.047 | 298.6 s | 20.3 s | **318.9 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.039 | 212.8 s | 20.7 s | **233.5 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.036 | 191.7 s | 31.2 s | **223.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.663 | 184.7 s | 40.5 s | **225.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.677 | 202.5 s | 59.2 s | **261.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.671 | 177.5 s | 58.0 s | **235.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.746 | 185.2 s | 72.4 s | **257.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.530 | 316.3 s | 44.9 s | **361.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.514 | 295.6 s | 64.2 s | **359.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.533 | 307.7 s | 41.7 s | **349.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.517 | 293.2 s | 55.6 s | **348.8 s** |

### Paired Baseline Delta (`results-crucible15-huff-x25519-zfd-c268.json` -> `results-crucible16-huff-x25519-zfd-c273.json`)
- **Matched cells:** 36 | **Strict passes:** 5 -> **7** (+2) | **Spend:** `$25.66` -> `$23.53`
- **FAIL -> PASS flips:** `x25519`/gpt-6.2-astra/arm64/exp_prompt, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_prompt
- **Passing in both:** `x25519`/gpt-6.2-astra/arm64/exp_selfload, `x25519`/gpt-6.2-astra/x86_64/exp_prompt, `x25519`/gpt-6.2-astra/x86_64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/arm64/exp_selfload, `zstd_frame_decode`/gpt-6.2-astra/x86_64/exp_selfload

| Failure / Round Category | Baseline | Current | Delta |
| --- | ---: | ---: | ---: |
| `arith_need_compare` | 37 | 24 | **-13** |
| `arith_need_entail` | 66 | 70 | **+4** |
| `no_candidate` | 7 | 4 | **-3** |
| `place_error` | 11 | 14 | **+3** |
| `call_write_contract` | 0 | 2 | **+2** |
| `entry_missing` | 0 | 2 | **+2** |
| `output_token_limit` | 4 | 2 | **-2** |
| `passed` | 5 | 7 | **+2** |
| `spec_need_open` | 2 | 0 | **-2** |
| `calling_syntax_error` | 1 | 0 | **-1** |
| `concrete_counterexample` | 1 | 2 | **+1** |
| `other` | 1 | 2 | **+1** |
| `unsupported_spec_or_hl` | 0 | 1 | **+1** |
| `compile_or_parse_error` | 22 | 22 | **+0** |
| `reg_alloc_no_free_reg` | 14 | 14 | **+0** |
| `spec_fact_form` | 4 | 4 | **+0** |

## 2. Ode Toolchain Behavior (Steps 1–8)
- **Steps 1–2 (Fresh-Context Audits & Preflight Catch):** 6 parallel zero-history audits over `a575de9..2f29c0d` (`$0.6946`) surfaced 6 genuine bugs closed before launch in **Commit 272 (`b52a2154`)**: propagate `inferred_ret_below` to both targets' `hl_meta`, conservative standalone non-`fn` call tracking in `_infer_fn_ret_below`, shared `_fmt_write_clause` in `lang/ode_hl.py`, operator-boundary check in `_matching_spec_comparisons`, exact integer `_is_heavy_reasoning` requiring `rtok > 0`, and `normalize_diag_signature` empty-fallback handling (`114/114` tests, `4/4` causal kills). Fresh reference preflight then caught a latent AST field typo (`StoreStmt.val` -> `StoreStmt.expr`) on `zstd_huffman_literals_reference.ode`, fixed in **Commit 273 (`2bf5f3be`)** (`1/1` causal kill + **6/6** reference controls dual-verified + `NATIVE_PASS`).
- **Steps 4–5 (Harness Bugs & Speedups):** 4 parallel zero-history post-mortem agents (`$2.3211`, `344` tool calls, `0` errors) triaged all `165` failing rounds and `53` required dispositions (`POSTMORTEM_GATE_OK`). **Commit 275 (`0e87c64f`)** closed every actionable harness defect: eliminated both Crucible 16 `other` clusters (`a called function is given to write what is not whole words` -> `call_write_contract`; `bytes at a place of a run that is no number` -> `word_vector_rule`; **`0/165` `other`** on Crucible 16 diagnostics), fixed the `SYSTEM_PROMPT` contradiction with optional `LOAD` turns, serialized concurrent worker log lines under `_LOG_LOCK`, persisted `api_attempts` and `api_last_attempt_s` on round JSON records, and preferred measured `wall_elapsed_s` for cell straggler ranking in `crucible_postmortem.py`.
- **Step 6 (Verifiers):** **Zero** parity divergences between Lean 4 `odeverify` and standalone Rust `ode-verify2` (`7/7` strict passes dual-verified; `7/7` native CPU runs passed). Discipline meters stayed completely flat across Commit 275 (`Core.lean`: `7,723` lines, `+0`; `Sound*.lean`: `49,449` lines across `20` files, `+0`; `verify2-rs`: `13,830` lines across `10` files, `+0`; `ODE.pdf`: `21` pages; `quickstart.pdf`: `5` pages, `3,491/3,500` words).
- **Step 7 (Compiler / Prover / Adviser):** Crucible 15's `_infer_fn_ret_below` and diagnostic fixes drove clear live gains in Crucible 16: `arith_need_compare` fell **`37 -> 24` (`-13`)**, `no_candidate` fell **`7 -> 4`**, `output_token_limit` fell **`4 -> 2`**, `spec_need_open` fell **`2 -> 0`**, `calling_syntax_error` fell **`1 -> 0`**, `spec_depth_limit` held at **`0`**, and `x25519` Astra achieved a **4/4 (100%)** sweep across both ISAs and both arms. Post-mortem replay exposed one real parser bug closed in **Commit 275 (`0e87c64f`)**: `lang/ode_unified.py` omitted `"ret_ty": fn_rec.get("ret_ty")` when merging multi-module `use` files into `merged_fns`, causing scalar `fn shl_var(...) -> u64` without `returns` to miss the scalar postcondition error. No soundness or allocator bug appeared across all 17 replayed failures.
- **Step 8 (Docs & Error Messages):** Closed seven diagnostic and documentation defects in **Commit 275 (`0e87c64f`)**: (1) **deleted** the misleading `== 0`/`== 1` `"input is always valid"` loop-entry regex guess in `lang/ode_tool.py` (which misdescribed `(i % 8) == 0` and `frame_valid(...) == 0`); (2) added `writes` to loop back-edge headings and pointed `ensures-return` missing-byte diagnostics at later loops omitting `writes`; (3) fixed the symbolic vector-offset hint (`bytes at a place of a run that is no number`) so byte-run authors are advised to use scalar stores or `unroll`, and clarified multiple-of-8 callee extent padding (`pad both`); (4) clarified `a product of two unknowns` as specification `*` evaluation with literal-factor piecewise remedies; (5) detected `let`/`var`/`stack var x: N bytes` in `lang/hl_ast.py` to suggest `buf x[N]` and clarified whole-list `def` on inline-list `writes`; (6) flagged `.u32(`/`.u64(` code accessors inside `maintains` in `lang/ode_hl.py`; (7) listed available functions `(have: ...)` on missing entry in `lang/ode_audit.py`. Refreshed `docs/QUICKSTART.md` (`3,491/3,500` words), `paper/quickstart.{typ,pdf}` (`5` pages), `paper/ode.typ`, `paper/facts.json`, and `paper/ODE.pdf` (`21` pages). Verified with `123/123` build-host tests (`ODE_PROOF_CACHE=0`, `11/11` `paper/test_paper.py`) and `7/7` isolated clean-`/tmp` causal fault kills (`PRISTINE_AGAIN: GREEN`).

## 3. Ode Language Learnings & Step 9 Residual Failure RCA
- **Trajectory across four identical 36-cell runs (`C13 -> C14 -> C15 -> C16`):** Strict dual-verified + native passes rose monotonically **`1/36 -> 2/36 -> 5/36 -> 7/36`** while spend fell **`$27.27 -> $25.92 -> $25.66 -> $23.53`** and wall time dropped **`22.6 min -> 22.0 min -> 20.5 min -> 15.6 min`**, with **zero** verifier growth (`Core.lean +0`, `verify2-rs +0`) and **zero** `PASS -> FAIL` regressions between Crucible 15 and Crucible 16.
- **Root causes of surviving failures (`zstd_huffman_literals` `0/12`, `gpt-6.2-sol` `0/12`, `claude-haiku-5.5` `0/12`):**
  1. **Huffman table-to-spec boundary (`arith_need_entail_920aa9cf`, `2278aa4f`, `65daad4f`, `de59c504`):** Both Huffman references pass (`56/56`), confirming expressiveness. Generated candidates read serialized rank/offset tables while the specification reconstructs counts recursively (`zhl_cnt_w`, `zhl_find_w`, `zhl_sorted_sym`, `zhl_hs_step`), combining histogram scans, table lookups, and stream output in monolithic loops. Isolating a contracted count helper (`zhl_cnt_w`) and single-step bridge (`zhl_hs_step`) requires zero verifier growth (`M1=0, M2=0`).
  2. **Loop-obligation clause identification (`arith_need_entail_21b80418`):** Deleting the bogus `"input is always valid"` hint removes active misdirection immediately; reporting the exact failing clause and entry vs back-edge phase from verifier metadata remains the highest-leverage next diagnostic improvement.
  3. **X25519 word-to-byte exit boundary (`arith_need_entail_ec3721c9`, `6e7b6712`):** All four Astra X25519 cells pass cleanly via word-level helper contracts (`fold2_w`), whereas Sol wrote six raw machine words before byte serialization and used `field_add` inside `decode_u`. Deferred until an isolated row set proves a certificate exists that current search misses.
  4. **Literal comprehension bounds in `writes` (`place_error_b37963c9`):** `zeros(512)` with parameter `n` is rejected by both Lean `Core.lean:3696` and Rust `verify2-rs` before argument substitution; deferred to a formal Dual-Wirth proposal only if it recurs in otherwise passing cells.
  5. **Static code-efficiency findings in passing artifacts:** Passing `zstd_frame_decode` cells revisit earlier blocks per output byte rather than holding a forward block cursor, and passing `x25519` cells re-evaluate branchless reduction per projected output word via indexed scalar helpers rather than a shared buffer summary. Both are candidate-architecture optimizations testable with zero verifier growth.

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_ec3721c9` | `arith_need_entail` | 7 (2) | `deferred` | Reproduced on X25519 Sol ARM64 R2-R5 (`fold2_w` word-to-byte exit boundary); all 4 Astra X25519 cells and both reference |
| `cluster:arith_need_entail_920aa9cf` | `arith_need_entail` | 2 (2) | `deferred` | Reproduced on Huffman Astra/Sol x86-64 R5 (`nw <= 0` at `rank_planes` nested loop); both Huffman references pass. Deferr |
| `cluster:place_error_84632a61` | `place_error` | 7 (1) | `fixed` | `0e87c64f` — Fixed `ensures-return` diagnostic in `lang/ode_tool.py` (`0e87c64f`) to inspect and name later loops omitting `writes` a |
| `cluster:arith_need_entail_21b80418` | `arith_need_entail` | 5 (1) | `fixed` | `0e87c64f` — Fixed misleading loop-entry hint in `lang/ode_tool.py` (`0e87c64f`): deleted the bogus `== 0`/`== 1` input-validity rege |
| `cluster:arith_need_entail_c0a3dccc` | `arith_need_entail` | 3 (1) | `deferred` | Reproduced on Frame Haiku ARM64 self-load R3-R5 (`xxh_low32` byte-tail loop `n >= 8` after joining stripe and short-inpu |
| `cluster:compile_or_parse_error_a9ce1ea4` | `compile_or_parse_error` | 3 (1) | `model_limit` | Haiku omitted `= f(args)` after `writes out[.. i]` on 3 rounds despite parser error already stating exact `writes out[.. |
| `cluster:arith_need_compare_2fa82ff1` | `arith_need_compare` | 2 (1) | `fixed` | `0e87c64f` — Fixed loop back-edge heading in `lang/ode_tool.py` (`0e87c64f`) to include `writes` alongside `maintains`/`decreases`; u |
| `cluster:arith_need_compare_a13f5e7a` | `arith_need_compare` | 2 (1) | `deferred` | Reproduced on Frame Sol x86-64 self-load R5 (block loop return comparing byte reads at symbolic offset against `blks_pac |
| `cluster:arith_need_entail_2278aa4f` | `arith_need_entail` | 2 (1) | `deferred` | Reproduced on Huffman Astra ARM64 R4-R5 (`n <= 0` at symbol scan loop); both Huffman references pass. Deferred to explic |
| `cluster:place_error_b37963c9` | `place_error` | 2 (1) | `deferred` | Reproduced on Huffman Sol prompt R2/R5 (`zeros(n)` parameter bound in `writes` comprehension); both Lean `Core.lean:3696 |
| `cluster:arith_need_compare_0cc32d78` | `arith_need_compare` | 1 (1) | `model_limit` | Single Haiku x86-64 Huffman R5 round left an open specification comparison across 318 linear facts without factori |
| `cluster:arith_need_compare_6e7b6712` | `arith_need_compare` | 1 (1) | `deferred` | Reproduced on X25519 Sol x86-64 prompt R5 (`decode_u` invoking generic `field_add` instead of `decode_u_w`, with probe m |
| `cluster:arith_need_compare_a2083088` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round open specification comparison across 317 facts in a non-passing candidate; both references and  |
| `cluster:arith_need_compare_c7f3a017` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round open specification comparison across 191 facts in a candidate whose control flow diverged from  |
| `cluster:arith_need_compare_c827680f` | `arith_need_compare` | 1 (1) | `model_limit` | Single final-round open specification comparison across 207 facts in a candidate missing an intermediate helper co |
| `cluster:arith_need_entail_57838b58` | `arith_need_entail` | 1 (1) | `model_limit` | Single final-round candidate arithmetic obligation (`v0 (12..255) <= 12`) where the candidate lacked a tighter branch gu |
| `cluster:arith_need_entail_65daad4f` | `arith_need_entail` | 1 (1) | `deferred` | Reproduced on Huffman Astra ARM64 self-load R5 (`kth` join/store boundary lacking relation between loop index and `zhl_s |
| `cluster:arith_need_entail_781eb5bd` | `arith_need_entail` | 1 (1) | `model_limit` | Single final-round Huffman Sol ARM64 R5 candidate obligation (`bit >= 1`) from an bare path in a candidate decoder  |
| `cluster:arith_need_entail_de59c504` | `arith_need_entail` | 1 (1) | `deferred` | Reproduced on Huffman Astra x86-64 self-load R5 (`n <= 0` in monolithic stream-decode loop combining table search, range |
| `cluster:arith_need_entail_eb3b7d54` | `arith_need_entail` | 1 (1) | `deferred` | Single X25519 Sol ARM64 prompt R5 linear sum inequality (`v0 + v1 >= v2 + v3`) in `field_add`; all 4 Astra X25519 cells  |
| `cluster:arith_need_entail_ec85253f` | `arith_need_entail` | 1 (1) | `model_limit` | Single Frame Sol x86-64 prompt R5 candidate missing a frame-length guard (`sn >= v0 + v1 + 6`) before block reads; passi |
| `cluster:compile_or_parse_error_83706811` | `compile_or_parse_error` | 1 (1) | `fixed` | `0e87c64f` — Fixed real parser bug in `lang/ode_unified.py` (`0e87c64f`): `merged_fns` dropped `ret_ty` on multi-module `use` files,  |
| `cluster:compile_or_parse_error_858467eb` | `compile_or_parse_error` | 1 (1) | `fixed` | `0e87c64f` — Fixed inline-list `writes` diagnostic in `lang/hl_ast.py` (`0e87c64f`) and `docs/QUICKSTART.md` to explicitly explain th |
| `cluster:compile_or_parse_error_f8fee500` | `compile_or_parse_error` | 1 (1) | `fixed` | `0e87c64f` — Fixed local buffer declaration diagnostic in `lang/hl_ast.py` (`0e87c64f`): detects `let`/`var`/`stack var x: N bytes` b |
| `cluster:reg_alloc_no_free_reg_848be748` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Verified no allocator bug on Frame Haiku ARM64 prompt R5: all 10 eligible call-preserved registers were live across call |
| `cluster:stack_budget_exceeded_55a19942` | `stack_budget_exceeded` | 1 (1) | `model_limit` | Verified no accounting bug on Frame Haiku x86-64 self-load R5: private helper declared explicit `stack 0` while needing  |
| `cluster:unsupported_spec_or_hl_6f24751a` | `unsupported_spec_or_hl` | 1 (1) | `fixed` | `0e87c64f` — Fixed misleading location/wording via `lang/ode_tool.py` (`0e87c64f`) and `docs/QUICKSTART.md`: clarifies `a product of  |
| `cluster:arith_need_entail_4946cef3` | `arith_need_entail` | 4 (0) | `model_limit` | Early-round frame header-value bound inequalities (`R1`/`R3`/`R4`) resolved by candidates in later rounds (Astra x86-64  |
| `cluster:arith_need_entail_93060ad9` | `arith_need_entail` | 4 (0) | `deferred` | Early-round X25519 Sol carry-reduction inequalities (`v0 + v1 >= v2 + 19*v3`); all 4 Astra X25519 cells pass cleanly. De |
| `cluster:no_candidate_1bb6891c` | `no_candidate` | 4 (0) | `fixed` | `0e87c64f` — Reduced 7 -> 4 in C16 via C15 prompt fix; Commit `0e87c64f` refines `SYSTEM_PROMPT` to keep no-withholding while preserv |
| `cluster:compile_or_parse_error_049ab0de` | `compile_or_parse_error` | 3 (0) | `model_limit` | Haiku wrote variable*variable scalar `*` on 3 Huffman rounds; `lang/ode_hl.py` and `docs/QUICKSTART.md` already explain  |
| `cluster:spec_fact_form_82e97c5c` | `spec_fact_form` | 3 (0) | `deferred` | Reproduced on X25519 Astra ARM64 R4 (forwarding list contract to callee output); Astra fixed it and PASSED in R5. Deferr |
| `cluster:arith_need_compare_89845d2f` | `arith_need_compare` | 2 (0) | `model_limit` | Early-round Sol R2 open specification comparisons across 87 facts where candidate code branched before matching th |
| `cluster:arith_need_compare_b1aa814a` | `arith_need_compare` | 2 (0) | `model_limit` | Early-round Sol Frame x86-64 R2/R3 open specification comparisons across 94 facts; Astra passed the identical task |
| `cluster:arith_need_entail_263292ff` | `arith_need_entail` | 2 (0) | `model_limit` | Early-round Astra X25519 x86-64 R1 carry-bound inequality (`v0 + 1 >= n`); both Astra x86-64 cells fixed it and PASSED i |
| `cluster:arith_need_entail_5af86c9b` | `arith_need_entail` | 2 (0) | `model_limit` | Early-round Astra X25519 ARM64 R1 `19*v1` reduction inequality; both Astra ARM64 cells fixed it and PASSED in R4 and R5. |
| `cluster:arith_need_entail_63f0aa49` | `arith_need_entail` | 2 (0) | `model_limit` | Mid-round Sol Frame x86-64 self-load R3/R4 frame-size bound (`sn >= v0 + v1 + 6`) missing an explicit guard against bloc |
| `cluster:arith_need_entail_68989015` | `arith_need_entail` | 2 (0) | `model_limit` | Early-round Astra Huffman ARM64 R1/R3 pointer addition overflow guard (`src + p <= 2^64 - 1`); resolved in later rounds  |
| `cluster:arith_need_entail_8975c11e` | `arith_need_entail` | 2 (0) | `model_limit` | Early-round Astra Huffman x86-64 R1 pointer addition overflow guard (`p + src <= 2^64 - 1`); resolved in R2+ via standar |
| `cluster:arith_need_entail_9a150e0a` | `arith_need_entail` | 2 (0) | `model_limit` | Mid-round Astra X25519 R2/R3 reduction equality (`2*v0 + 2*v1 + v2 >= 2*v3 + v4`); both Astra cells fixed it and PASSED  |
| `cluster:arith_need_entail_f52d8c14` | `arith_need_entail` | 2 (0) | `model_limit` | Mid-round Huffman R3/R4 byte-threshold bound (`v0 >= 128`) where candidate branched inconsistently with the Huffman head |
| `cluster:call_write_contract_de48f3b4` | `call_write_contract` | 2 (0) | `fixed` | `0e87c64f` — Clarified in `lang/ode_tool.py` (`0e87c64f`) and `docs/QUICKSTART.md` (`Calls & tail calls` row) that byte-writing calle |
| `cluster:compile_or_parse_error_51e10d4f` | `compile_or_parse_error` | 2 (0) | `fixed` | `0e87c64f` — Clarified inline-list `writes` diagnostic in `lang/hl_ast.py` (`0e87c64f`) and `docs/QUICKSTART.md` to explain that RHS  |
| `cluster:compile_or_parse_error_ed0ab95f` | `compile_or_parse_error` | 2 (0) | `model_limit` | Haiku wrote a duplicate `[.. i]` slice on the right-hand side of `writes out[.. i] = spec.x25519_spec(...)[.. i]`; parse |
| `cluster:output_token_limit_625e8a61` | `output_token_limit` | 2 (0) | `deferred` | Two Haiku R1 prompt cells spent all 32,768 completion tokens on reasoning at `medium` effort before emitting source; exi |
| `cluster:place_error_0e2f73d3` | `place_error` | 2 (0) | `model_limit` | Haiku Frame R4 candidates wrote to read-only input or other memory (`refused: a write to a run given only to read`) |
| `cluster:place_error_b8872801` | `place_error` | 2 (0) | `fixed` | `0e87c64f` — Improved `ensures-return` missing-byte diagnostic in `lang/ode_tool.py` (`0e87c64f`) to inspect and name later loops o |
| `cluster:reg_alloc_no_free_reg_14450219` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Haiku Huffman x86-64 R1/R2 exceeded 6 call-preserved registers; explicit `stack(x86_64)` placement suggestions already p |
| `cluster:reg_alloc_no_free_reg_f68c5310` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Haiku Huffman ARM64 R2/R3 exceeded 14 scalar registers; explicit `stack(arm64)` placement suggestions already provided a |
| `cluster:other_1d00bced` | `other` | 1 (0) | `fixed` | `0e87c64f` — Fixed classifier in `paper/EXPERIMENTS/run_suite.py` (`0e87c64f`) to classify as `call_write_contract` (0 `other` across |
| `cluster:other_b26baa6e` | `other` | 1 (0) | `fixed` | `0e87c64f` — Fixed classifier in `paper/EXPERIMENTS/run_suite.py` (`0e87c64f`) to classify as `word_vector_rule` (0 `other` across al |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Slowest C16 cell (wall 568.2s: 375.3s API across 5 rounds with 44.5k prompt tokens + 192.8s tool including 116.8s R5 pro |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | Second slowest C16 cell (wall 527.0s: 371.3s API + 155.7s tool); suite wall dropped 20.5m -> 15.6m (-24%) via C15 Sol LP |
