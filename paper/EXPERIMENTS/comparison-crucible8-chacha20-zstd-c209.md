# Ode Crucible Run 8 Report: `crucible8-chacha20-zstd-c209`

- **Date (UTC):** 2026-12-07 19:37 UTC
- **Run ID:** `crucible8-chacha20-zstd-c209`
- **Pre-registration:** `paper/EXPERIMENTS/prereg-crucible8-chacha20-zstd-c209.md` (commit `13ffb991c1f1fb770a3deb060bfcb6b0367ace7e`)
- **Official results (verbatim, zero edits):** `paper/EXPERIMENTS/results-crucible8-chacha20-zstd-c209.{json,md}`
- **Baseline:** `paper/EXPERIMENTS/results-crucible7-chacha20-zstd-selfload-c203.json` (Crucible 7: 0/24 strict passes, `$15.53`)
- **Toolchain changes validated:** Commit 208 (`dc8b68ae`: `FrameRun` join preservation, multi-byte 1/2/4/8 `FrameRun` loads, and `t open_eq K` in Lean 4 + Rust `verify2-rs` + `prove.py`) and Commit 209 (`633b6cd0`: Steps 1–2 zero-history fresh-context bug + Two-Way Wirth audit fixes, net -79 lines)
- **Steps 4–8 fixes shipped:** Commit 211 (`a6507c23`: `crucible.py` triage fixes, `prove.py` inner `open_eq` + primary blocker preservation, `ode_tool.py`/`ode_hl.py`/`hl_inline.py` diagnostic fixes, 7/7 dual-ISA causal tests + 5/5 isolated fault kills)

---

## Executive Summary

Crucible Run 8 evaluated 36 cold-room cells across 3 frontier tasks (`chacha20_poly1305`, `zstd_frame_decode`, and the brand-new real-world RFC 8878 compressed-block decoder `zstd_compressed_block`), 3 models (`openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`, `qwen/qwen4-max`), 2 architectures (`x86_64`, `arm64`), and 2 experience arms (`exp_prompt`, `exp_selfload`) in **7.8 minutes** for **$23.45** (`$0.651/task`):

- **Strict dual-verified + real-silicon pass rate:** **11/36 (30.6%)** — **11/11** `odeverify` (Lean 4) `shown`, **11/11** `ode-verify2` (Rust) `shown`, **11/11** real-silicon `NATIVE_PASS`, **0** verifier parity mismatches, **0** API errors, **0** arm64 relay drops.
- **Paired Crucible 7 -> Crucible 8 causal jump (24 paired cells):** **0/24 (0.0%) -> 5/24 (20.8%)**:
  - `chacha20_poly1305`: **0/12 -> 3/12 (25.0%)** — `gpt-6.2-astra` scored **3/4 (75.0%)** across both `arm64` (R4, R5) and `x86_64` (R4), directly confirming H1 (`FrameRun` join + multi-byte loads + `t open_eq K`).
  - `zstd_frame_decode`: **0/12 -> 2/12 (16.7%)** — first-ever fast-model passes on RFC 8878 Zstandard frame decoding on both `x86_64` (`gpt-6.2-astra` R5, `2.00 cyc/B`, 1,170 insns, 4,192 B) and `arm64` (`gpt-6.2-sol` R5, `$0.422`, 1,468 insns, 6,024 B).
- **New real-world RFC 8878 Zstandard compressed block breakthrough (`zstd_compressed_block`):** **6/12 (50.0%)** overall and **6/8 (75.0%)** for `gpt-6.2-*` (**4/4 = 100%** on `arm64`, **2/4** on `x86_64`), validating every passing binary natively against 15 genuine `/usr/bin/zstd` (`-1`, `-3`, `-1 -D` raw dictionary) compressed blocks plus 38 edge and malformed error tests (`NATIVE_PASS 53/53`). `gpt-6.2-astra` passed on `arm64` in Round 3 (`$1.177`), `gpt-6.2-sol` passed on `arm64` in Round 4 for `$0.470`, and `gpt-6.2-astra`'s `x86_64` pass compiled to **13,000 B** (smaller than the 13,099 B hand-written reference).
- **All 16 benchmark tasks in Ode's suite** (all 14 prior tasks plus `zstd_frame_decode` and `zstd_compressed_block`) have now been solved by fast models with full dual verification and real-silicon execution.

---

## Layer 1 — Meta: Suite Metrics, Cost, Latency, and Arms

Each row summarizes one task across all 12 cells (3 models × 2 targets × 2 arms):

| Task | Strict Passes | Total Cost (USD) | Mean API s / task | Mean Ode Tool s / task | Paired Delta vs Crucible 7 |
| --- | ---: | ---: | ---: | ---: | --- |
| `chacha20_poly1305` | **3/12 (25.0%)** | $6.80 | 204.9 s | 48.7 s | **+3** (`0/12 -> 3/12`) |
| `zstd_frame_decode` | **2/12 (16.7%)** | $7.11 | 184.0 s | 16.8 s | **+2** (`0/12 -> 2/12`) |
| `zstd_compressed_block` | **6/12 (50.0%)** | $9.54 | 271.9 s | 33.3 s | *(new task)* |
| **Total (36 cells)** | **11/36 (30.6%)** | **$23.45** | **220.3 s** | **32.9 s** | **+5 on paired 24** (`0/24 -> 5/24`) |

Each row summarizes one model across all 12 cells (3 tasks × 2 targets × 2 arms):

| Model | Strict Passes | Total Cost (USD) | Cost / Pass | Mean API s / task | Mean Ode Tool s / task |
| --- | ---: | ---: | ---: | ---: | ---: |
| `openai/gpt-6.2-astra` | **7/12 (58.3%)** | $15.61 | $2.23 | 228.2 s | 51.3 s |
| `openai/gpt-6.2-sol` | **4/12 (33.3%)** | $5.98 | $1.50 | 279.4 s | 36.8 s |
| `qwen/qwen4-max` | **0/12 (0.0%)** | $1.85 | — | 153.2 s | 10.6 s |

- **By architecture:** `arm64` achieved **7/18 (38.9%)** vs `x86_64` **4/18 (22.2%)**. The 3-cell gap (`chacha20_poly1305` `astra` selfload, `zstd_compressed_block` `astra` selfload, `zstd_compressed_block` `sol` selfload) reflects x86-64's tighter 6-register call-preserved pool spending 1–2 rounds on explicit `stack(x86_64)` placement before reaching the final proof round.
- **By experience arm:** `exp_prompt` achieved **6/18** (`$11.61`, mean 4.17 rounds to pass) vs `exp_selfload` **5/18** (`$11.84`, mean 4.60 rounds to pass). Notably, BOTH `zstd_frame_decode` passes came from `exp_selfload` (where models explicitly loaded `field_notes.md` and `examples/der_valid__x86_64.ode`), while `exp_prompt` won the `x86_64` tie-breakers on `chacha20_poly1305` and `zstd_compressed_block`.
- **Tool latency improved:** Mean Ode tool time per task dropped from **40.4 s** in Crucible 7 to **32.9 s** in Crucible 8 (`-18.6%`), with API wait (`220.3 s`) accounting for 87% of total wall-clock time.

### Passing Implementations Verified on Real Silicon

Each row gives the exact verified artifact metrics for one passing cell (all 11 verified `shown` by both `odeverify` and `ode-verify2`):

| Task | Model | Target | Arm | Round | Cost | Fns | Insns | Code Bytes | Native Silicon |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| `chacha20_poly1305` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | R4 | $0.965 | 36 | 2,452 | 10,048 B | `NATIVE_PASS 54/54` |
| `chacha20_poly1305` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | R5 | $1.045 | 36 | 2,381 | 9,764 B | `NATIVE_PASS 54/54` |
| `chacha20_poly1305` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | R4 | $1.080 | 36 | 2,453 | 10,657 B | `NATIVE_PASS 54/54` |
| `zstd_compressed_block` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | R3 | $1.177 | 54 | 3,796 | 15,500 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | R4 | $1.456 | 55 | 3,785 | 15,516 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | R5 | $1.878 | 53 | 3,770 | 13,000 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | R4 | $0.499 | 49 | 3,735 | 15,292 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | R4 | $0.470 | 53 | 3,769 | 15,444 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | R5 | $0.610 | 57 | 3,723 | 13,151 B | `NATIVE_PASS 53/53` |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | R5 | $1.268 | 20 | 1,170 | 4,192 B | `NATIVE_PASS 50/50` |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | R5 | $0.422 | 28 | 1,468 | 6,024 B | `NATIVE_PASS 50/50` |

---

## Layer 2 — Ode Toolchain Behavior (Steps 1–8 Audit & Fixes)

### Steps 1–2 (Pre-run fresh-context audits, Commit 209 `633b6cd0`)
Six zero-history jobs (2 adversarial bug audits + 4 Two-Way Wirth 2A/2B audits, `$0.7625`) reviewed `63cbfe03..dc8b68ae` plus `paper/PROPOSALS/framerun-join-and-multibyte.md`:
- **Zero soundness holes** found in Lean 4 `Core.lean` / `Sound*.lean` or Rust `verify2-rs`.
- Fixed every actionable finding before Run 8: unified `open` and `open_eq` in `Core.lean` & `SoundSpec.lean`, deleted duplicate `equiv_calls` in `verify2-rs/src/expr.rs`, added width-aware `coversFrameRun`/`pickFrameRun` dispatch (fixing a 4-byte stack load hijack when a separate `FrameRun` exists), and made `svalScoped`/`spec_val_scoped` exhaustive (net **-79 lines** across Lean + Rust).

### Step 4 (Harness/process bugs found & fixed in Commit 211 `a6507c23`)
1. `paper/EXPERIMENTS/crucible.py`: `triage_run()` previously returned an empty map silently on a nonexistent path and skipped sibling cell artifacts (dropping `loads`, `use_hashes`, and `smell_hits`) when passed a `results-*.json` file. Fixed to raise `FileNotFoundError` and automatically scan sibling artifacts.
2. Remote fetch script (`run_suite_wh.py fetch`): previously downloaded `out/` and `run.log` but skipped `results-{run_id}.{json,md}` from the remote run checkout. Fixed locally to fetch both.

### Step 5 (Harness/process speedups)
- `crucible8` completed 36 cells across 173 rounds in **7.8 minutes** (12 workers, zero relay stalls). Mean tool time fell to **32.9 s/task** (`zstd_frame_decode`: `16.8 s/task`, `zstd_compressed_block`: `33.3 s/task`). No harness bottleneck exceeded API wait time.

### Step 6 (Verifier parity & bug audit)
- **Zero verifier parity mismatches** across all 173 rounds and all 11 passing cells (`11/11` `odeverify` + `11/11` `ode-verify2`, including 36–57 functions and up to 3,796 instructions per binary).
- No Lean 4 `Core.lean` or Rust `verify2-rs` bugs were triggered in Run 8.

### Step 7 (Prover & compiler bug audit — fixed in Commit 211 `a6507c23`)
1. **Primary blocker clobbered by dead-end entry-call churn (`proof-core/prove.py`):** In `zstd_compressed_block__gpt-6.2-sol__x86_64__exp_selfload` R5 (`block_length:521`), `if bl > 4096 { return 513 }` failed because `i + 1 < nc` was tested one line later in the code while `spec.run_seqs_step` tested `i + 1 < nseq` first. `prove.py` discarded the primary frontier candidate's `need below` (`i + 1 < nc`) inside the `opened >= 1` inner loop without recording it, then fell back to a dead-end `init_fs` search that churned to 2,500 steps and reported `cannot show: bl(init_fs) <= 4096`. Fixed by recording `first_inner_arith_fail` on the primary frontier candidate before dead-end churn; live replay of `sol_zcb_r5.ode` now reports the exact `i + 1 >= seq_nseq_raw` blocker.
2. **`opened >= 1` inner `nw == "held"` parity (`proof-core/prove.py`):** Added `t open_eq` (`held_eqs`) and full nested `t hold` retry parity inside the `opened >= 1` inner loop (closing an oversight from Commit 208).

### Step 8 (Diagnostics & docs audit — fixed in Commit 211 `a6507c23`)
1. **Lookup-table drowning in `_matching_spec_comparisons` (`lang/ode_tool.py`):** In `zstd_compressed_block__gpt-6.2-astra__x86_64__exp_selfload` R5 (`nextrs:458`), `cannot show: v75 (0..3) <= 1` matched 400-char single-line FSE lookup trees (`ll_predef_q0`, `of_predef_q0`, `ml_predef_q0`) on `st < 2`, hiding the real guard `lit_type(src, sn) > 1`. Fixed by demoting dense single-line tables (`>= 6` `if ` per line) and truncating lines to `<= 110` chars.
2. **Stale/over-broad diagnostic hints (`lang/ode_tool.py`):** Restricted `_local_wrapper_def_hint` to callees reached at or before the failing `pc` (stopping line-22 loop-entry failures from blaming line-170 callees), restricted `_local_buf_unroll_hint` to loops actually enclosing the failing line (instead of listing all 14 loops in the function), and added direct branch-order guidance on loop early returns hitting `need compare` / `need below`.
3. **Syntax error guidance (`lang/ode_hl.py`, `lang/hl_inline.py`):** Added 0/1 flag guidance (`== 0` instead of `!= 1`, `>= 1` instead of `!= 0`) to `maintains !=` errors (which blocked `zstd_frame_decode__gpt-6.2-astra__arm64__exp_prompt` R5), and added concrete example `const k: number` to `inline fn` parameter errors (which cost all 4 `gpt-6.2-astra` `zstd_frame_decode` cells Round 1).

---

## Layer 3 — Ode Language Learnings from the cOders (Step 9 Residual RCA)

Inspecting all 25 failing cells reveals four crisp language-design and task-design lessons:

1. **Hash-pinned library composition works cleanly at scale:** Models imported `zstd_seq_tables.ode` (61 rounds), `zstd_xxh64_256.ode` (62 rounds), `std/poly1305.ode` (56 rounds), and `std/chacha20.ode` (52 rounds) by 52-char BLAKE3 digest with zero import confusion, cutting a 50-function RFC 8878 compressed-block decoder down to Round-3/Round-4 convergence for both `gpt-6.2-astra` and `gpt-6.2-sol`.
2. **Total helper contracts beat precondition-heavy specs:** Designing `zstd_compressed_block_spec.ode` so every helper (`lit_byte`, `step_decode`, `step_next_fs`, `step_next_rs`, `map_seq_byte`) is total over simple linear bounds let models hit **6/12 (75% for `gpt-6.2-*`)** on their very first encounter with a 105-definition real-world compression spec — higher than `zstd_frame_decode` (2/12)!
3. **Why `zstd_frame_decode` scored lower (2/12) than the harder `zstd_compressed_block` (6/12):** Two specific friction points in `zstd_frame_decode`:
   - `zstd_frame_decode.json` advertised `xxh_lib.zstd_xxh64_low32_256(buf, n)` even though `zstd_frame_decode_spec.ode` calls `pl_xxh_low32(src, sn, n)` (over `mul64`/`xxh64_round`/`xxh64_merge`/`xxh64_avalanche`), NOT `xxh64_low32_spec(buf, n)`. Several models spent 2–3 rounds either calling `zstd_xxh64_low32_256` (hitting a def-name mismatch) or manually filling a `buf payload[256]` and reading `payload[p]` dynamically (which requires a callee-filled `FrameRun` rather than manual byte-by-byte filling).
   - Several models checked `if length > 256 { return 0 }` in `scan_blocks` before branching on `kind == 0` / `kind == 1`, tripping `spec.blks_pack`'s branch order. Commit 211's early-return branch-order diagnostic now pinpoints this directly.
4. **Remaining `qwen4-max` gap (`0/12`):** `qwen4-max` (`effort="none"`) spent most rounds on syntax and register/stack mechanics (`compile_or_parse_error`, `reg_alloc_no_free_reg`, `stack_budget_exceeded`), averaging only `10.6 s` of Ode prover time per task. On tasks exceeding ~200 lines of High-Level Ode, `effort="none"` lacks the planning horizon needed to track x86-64 `stack(x86_64)` placements and loop invariants simultaneously.

---

## Step 11 — Automated 2D Scoreboard Matrices (`crucible.py summary --all-crucibles`)

Generated verbatim by `pypy3 paper/EXPERIMENTS/crucible.py summary --all-crucibles`:

### 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

| Crucible | Task | `gpt-6.2-astra` | `gpt-6.2-sol` | `qwen4-max` | All models |
| --- | --- | :---: | :---: | :---: | ---: |
| Crucible 1 (c166) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($0.388 · 169.5s api · 26.5s ode) | 🟥🟥🟥🟥 ($0.327 · 625.4s api · 0.0s ode) | **0/8** ($0.357 · 397.5s api · 13.2s ode) |
| Crucible 2 (c170) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($0.502 · 229.6s api · 91.5s ode) | 🟥🟥🟥🟥 ($0.383 · 779.4s api · 4.4s ode) | **0/8** ($0.442 · 504.5s api · 48.0s ode) |
| Crucible 3 (c175) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($0.566 · 260.9s api · 119.2s ode) | 🟥🟥🟥🟥 ($0.302 · 654.7s api · 0.0s ode) | **0/8** ($0.434 · 457.8s api · 59.6s ode) |
| Crucible 4 (c178) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($0.396 · 188.5s api · 41.0s ode) | 🟥🟥🟥🟥 ($0.146 · 125.4s api · 19.7s ode) | **0/8** ($0.271 · 157.0s api · 30.3s ode) |
| Crucible 5 (c183) | `chacha20_poly1305` | 🟥🟥🟥🟥 ($1.318 · 204.7s api · 171.4s ode) | 🟥🟥🟥🟥 ($0.468 · 275.6s api · 66.2s ode) | 🟥🟥🟥🟥 ($0.157 · 147.7s api · 43.8s ode) | **0/12** ($0.647 · 209.3s api · 93.8s ode) |
| Crucible 6 (c196) | `chacha20_poly1305` | 🟩🟥🟩🟩 ($1.217 · 168.6s api · 105.6s ode) | 🟥🟥🟥🟥 ($0.364 · 185.4s api · 62.1s ode) | 🟥🟥🟥🟥 ($0.135 · 93.2s api · 33.2s ode) | **3/12** ($0.572 · 149.1s api · 67.0s ode) |
| Crucible 7 (c203) | `chacha20_poly1305` | 🟥🟥🟥🟥 ($1.497 · 169.3s api · 75.2s ode) | 🟥🟥🟥🟥 ($0.393 · 211.9s api · 59.2s ode) | 🟥🟥🟥🟥 ($0.133 · 113.2s api · 52.1s ode) | **0/12** ($0.674 · 164.8s api · 62.1s ode) |
| Crucible 7 (c203) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($1.325 · 151.0s api · 28.3s ode) | 🟥🟥🟥🟥 ($0.433 · 216.6s api · 25.1s ode) | 🟥🟥🟥🟥 ($0.103 · 83.9s api · 2.5s ode) | **0/12** ($0.620 · 150.5s api · 18.6s ode) |
| Crucible 8 (c209) | `chacha20_poly1305` | 🟩🟩🟩🟥 ($1.061 · 173.2s api · 96.2s ode) | 🟥🟥🟥🟥 ($0.523 · 338.5s api · 39.4s ode) | 🟥🟥🟥🟥 ($0.116 · 102.9s api · 10.4s ode) | **3/12** ($0.567 · 204.9s api · 48.7s ode) |
| Crucible 8 (c209) | `zstd_compressed_block` | 🟩🟩🟩🟥 ($1.601 · 289.5s api · 41.4s ode) | 🟩🟩🟩🟥 ($0.546 · 272.9s api · 49.0s ode) | 🟥🟥🟥🟥 ($0.236 · 253.3s api · 9.4s ode) | **6/12** ($0.795 · 271.9s api · 33.3s ode) |
| Crucible 8 (c209) | `zstd_frame_decode` | 🟥🟥🟥🟩 ($1.241 · 222.0s api · 16.3s ode) | 🟥🟩🟥🟥 ($0.426 · 226.8s api · 22.1s ode) | 🟥🟥🟥🟥 ($0.110 · 103.3s api · 12.1s ode) | **2/12** ($0.593 · 184.0s api · 16.8s ode) |
| **All Crucibles** | **All tasks** | **10/28** ($1.323 · 196.9s api · 76.3s ode; tot $37.04) | **4/44** ($0.455 · 234.2s api · 54.7s ode; tot $20.02) | **0/44** ($0.195 · 280.2s api · 17.1s ode; tot $8.59) | **14/116** ($0.566; tot $65.65) |

### Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Crucible 1 (c166) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.388 | 169.5 s | 26.5 s | **196.0 s** | $1.55 |
| Crucible 1 (c166) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.327 | 625.4 s | 0.0 s | **625.4 s** | $1.31 |
| **Crucible 1 (c166)** | **All models** | — | **0/8 (0.0%)** | **$0.357** | **397.5 s** | **13.2 s** | **410.7 s** | **$2.86** |
| Crucible 2 (c170) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.502 | 229.6 s | 91.5 s | **321.1 s** | $2.01 |
| Crucible 2 (c170) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.383 | 779.4 s | 4.4 s | **783.8 s** | $1.53 |
| **Crucible 2 (c170)** | **All models** | — | **0/8 (0.0%)** | **$0.442** | **504.5 s** | **48.0 s** | **552.5 s** | **$3.54** |
| Crucible 3 (c175) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.566 | 260.9 s | 119.2 s | **380.1 s** | $2.26 |
| Crucible 3 (c175) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.302 | 654.7 s | 0.0 s | **654.7 s** | $1.21 |
| **Crucible 3 (c175)** | **All models** | — | **0/8 (0.0%)** | **$0.434** | **457.8 s** | **59.6 s** | **517.4 s** | **$3.47** |
| Crucible 4 (c178) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.396 | 188.5 s | 41.0 s | **229.5 s** | $1.59 |
| Crucible 4 (c178) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.146 | 125.4 s | 19.7 s | **145.1 s** | $0.59 |
| **Crucible 4 (c178)** | **All models** | — | **0/8 (0.0%)** | **$0.271** | **157.0 s** | **30.3 s** | **187.3 s** | **$2.17** |
| Crucible 5 (c183) | `gpt-6.2-astra` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $1.318 | 204.7 s | 171.4 s | **376.1 s** | $5.27 |
| Crucible 5 (c183) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.468 | 275.6 s | 66.2 s | **341.8 s** | $1.87 |
| Crucible 5 (c183) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.157 | 147.7 s | 43.8 s | **191.6 s** | $0.63 |
| **Crucible 5 (c183)** | **All models** | — | **0/12 (0.0%)** | **$0.647** | **209.3 s** | **93.8 s** | **303.1 s** | **$7.77** |
| Crucible 6 (c196) | `gpt-6.2-astra` | 🟩🟥🟩🟩 | 3/4 (75.0%) | $1.217 | 168.6 s | 105.6 s | **274.2 s** | $4.87 |
| Crucible 6 (c196) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.364 | 185.4 s | 62.1 s | **247.4 s** | $1.46 |
| Crucible 6 (c196) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.135 | 93.2 s | 33.2 s | **126.4 s** | $0.54 |
| **Crucible 6 (c196)** | **All models** | — | **3/12 (25.0%)** | **$0.572** | **149.1 s** | **67.0 s** | **216.0 s** | **$6.87** |
| Crucible 7 (c203) | `gpt-6.2-astra` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $1.411 | 160.1 s | 51.7 s | **211.8 s** | $11.29 |
| Crucible 7 (c203) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $0.413 | 214.3 s | 42.2 s | **256.4 s** | $3.30 |
| Crucible 7 (c203) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥 | 0/8 (0.0%) | $0.118 | 98.6 s | 27.3 s | **125.9 s** | $0.94 |
| **Crucible 7 (c203)** | **All models** | — | **0/24 (0.0%)** | **$0.647** | **157.7 s** | **40.4 s** | **198.1 s** | **$15.53** |
| Crucible 8 (c209) | `gpt-6.2-astra` | 🟩🟩🟥🟩🟩🟥🟩🟩🟥🟥🟥🟩 | 7/12 (58.3%) | $1.301 | 228.2 s | 51.3 s | **279.6 s** | $15.61 |
| Crucible 8 (c209) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟩🟩🟥🟩🟥🟥🟥🟥 | 4/12 (33.3%) | $0.498 | 279.4 s | 36.8 s | **316.2 s** | $5.98 |
| Crucible 8 (c209) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.154 | 153.2 s | 10.6 s | **163.8 s** | $1.85 |
| **Crucible 8 (c209)** | **All models** | — | **11/36 (30.6%)** | **$0.651** | **220.3 s** | **32.9 s** | **253.2 s** | **$23.45** |
