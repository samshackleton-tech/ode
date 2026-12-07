# Ode Crucible Run 9 Report: `crucible9-zstd-x25519-c214`

- **Date (UTC):** 2026-12-07 23:04 UTC
- **Run ID:** `crucible9-zstd-x25519-c214`
- **Pre-registration:** `paper/EXPERIMENTS/prereg-crucible9-zstd-x25519-c214.md` (commit `8279ec90a6e6f546b50e3dff486554673436d584`)
- **Official results (verbatim, zero edits):** `paper/EXPERIMENTS/results-crucible9-zstd-x25519-c214.{json,md}`
- **Baseline:** `paper/EXPERIMENTS/results-crucible8-chacha20-zstd-c209.json` (Crucible 8: 11/36 strict passes, `$23.45`; paired tasks: `zstd_compressed_block` 6/12, `zstd_frame_decode` 2/12)
- **Toolchain changes validated:** Commit 211 (`a6507c23`: prover primary inner blocker fidelity, `open_eq` inner parity, lookup-table demotion, scoped loop/wrapper hints, `maintains !=` & `inline fn` diagnostics) and Commit 214 (`c433c838`: Steps 1–2 zero-history bug + Two-Way Wirth 2A/2B audit fixes: `open_first_hold` reset, `seen_open_eq` cycle guard, `spec_fuel_hit` propagation, centered 110-char comparison windows, `triage_run` file/dir fix, `QUICKSTART.md` `maintains` docs)
- **Steps 4–8 fixes shipped:** Commit 216 (`33de0bbc`: `prove.py` `deepest_proof` persistence across `GaveUp`, `hl_ast.py` `instruction_word` infix-comparison exclusion + `stack(...)` body-colon error, `ode_tool.py` hints for byte-writing value-returning callees & `spec.def` inequalities in `maintains`; 5/5 dual-ISA causal tests + 5/5 isolated fault kills)

---

## Executive Summary

Crucible Run 9 evaluated 36 cold-room cells across 3 real-world tasks (`zstd_compressed_block`, `zstd_frame_decode`, and the first-ever Crucible evaluation of constant-time RFC 7748 `x25519`), 3 fast models (`openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`, `qwen/qwen4-max`), 2 architectures (`x86_64`, `arm64`), and 2 experience arms (`exp_prompt`, `exp_selfload`) in **8.4 minutes** for **$25.56** (`$0.710/task`):

- **Strict dual-verified + real-silicon pass rate:** **6/36 (16.7%)** — **6/6** `odeverify` (Lean 4) `shown`, **6/6** `ode-verify2` (Rust) `shown`, **6/6** real-silicon `NATIVE_PASS`, **0** verifier parity mismatches, **0** API errors, **0** arm64 relay drops.
- **`gpt-6.2-astra` swept `zstd_compressed_block` 4/4 (100% across both ISAs and both arms!):** Up from `3/4` (mean 4.00 rounds, `$1.601/task`, `289.5 s` API) in Crucible 8 to **`4/4`** (mean **3.25 rounds**, **`$1.282/task`** [`-19.9%` cost], **`221.5 s`** API [`-23.5%` time]). Both `x86_64` passes compiled smaller than the `13,099 B` hand-written reference (**`12,814 B`** in R3 and **`12,473 B`** in R4), and every passing binary passed all `53/53` genuine `/usr/bin/zstd` + dictionary + malformed tests natively.
- **Hypothesis outcomes (honest scoring):**
  - **H1 (`zstd_compressed_block` >= 7/12):** **Not met overall** (`6/12 -> 5/12`), split cleanly by model: `gpt-6.2-astra` jumped `3/4 -> 4/4 (100%)` and converged a full round faster, whereas `gpt-6.2-sol` dropped `3/4 -> 1/4` due to single-run sampling variance and a missing `maintains` inequality hint (`refused: a use of a definition can only be said to be equal to a number`, now fixed in Commit 216).
  - **H2 (`zstd_frame_decode` >= 4/12):** **Not met** (`2/12 -> 1/12`). `gpt-6.2-sol` (`arm64`, `exp_selfload`) improved from R5 `$0.422` (28 fns, 6,024 B) in Crucible 8 to **R4 `$0.331` (18 fns, 1,093 insns, 4,472 B, `1.00 cyc/B`)** in Crucible 9, while `gpt-6.2-astra` hit two toolchain traps lacking hints (byte-writing + value-returning helper refusal and `stack(arm64) src: sn bytes` inside a body, both fixed in Commit 216).
  - **H3 (`x25519` >= 1/12):** **Not met** (`0/12`), **but all 8/8 `gpt-6.2-*` cells reached the prover** on full 255-step constant-time RFC 7748 Montgomery-ladder implementations — immediately exposing **two high-impact toolchain bugs** (`GaveUp` writing an empty `.proof` file that made `--locate` blame line 1 with bogus `b + v33 >= 0` across 3 `sol` cells, and `instruction_word` misclassifying `b == spec.fold2_w(...)` as an AArch64 `b` instruction on `sol` arm64 R5; both fixed in Commit 216) plus two clear prover/spec improvement targets (Step 9 RCA).

---

## Layer 1 — Meta: Suite Metrics, Cost, Latency, and Arms

Each row summarizes one task across all 12 cells (3 models × 2 targets × 2 arms):

| Task | Strict Passes | Total Cost (USD) | Mean API s / task | Mean Ode Tool s / task | Paired Delta vs Crucible 8 |
| --- | ---: | ---: | ---: | ---: | --- |
| `zstd_compressed_block` | **5/12 (41.7%)** | $8.47 | 235.7 s | 33.2 s | `-1` (`6/12 -> 5/12`; `astra` `3/4 -> 4/4`) |
| `zstd_frame_decode` | **1/12 (8.3%)** | $7.00 | 171.3 s | 21.3 s | `-1` (`2/12 -> 1/12`) |
| `x25519` | **0/12 (0.0%)** | $10.08 | 321.8 s | 47.1 s | *(first Crucible run)* |
| **Total (36 cells)** | **6/36 (16.7%)** | **$25.56** | **242.9 s** | **33.9 s** | **`-2` on paired 24** (`8/24 -> 6/24`) |

Each row summarizes one model across all 12 cells (3 tasks × 2 targets × 2 arms):

| Model | Strict Passes | Total Cost (USD) | Cost / Pass | Mean API s / task | Mean Ode Tool s / task |
| --- | ---: | ---: | ---: | ---: | ---: |
| `openai/gpt-6.2-astra` | **4/12 (33.3%)** | $17.07 | $4.27 | 239.2 s | 42.7 s |
| `openai/gpt-6.2-sol` | **2/12 (16.7%)** | $6.25 | $3.13 | 312.0 s | 52.4 s |
| `qwen/qwen4-max` | **0/12 (0.0%)** | $2.24 | — | 177.5 s | 6.5 s |

- **By architecture:** `arm64` achieved **4/18 (22.2%)** vs `x86_64` **2/18 (11.1%)**.
- **By experience arm:** `exp_prompt` achieved **3/18** (`$12.36`, mean `3.67` rounds to pass) vs `exp_selfload` **3/18** (`$13.20`, mean `3.67` rounds to pass) — exact tie in pass count and convergence speed.
- **Budget accounting (exact after Crucible 9):**
  - **Standing experiment spend:** `$743.69 + $25.56 = $769.25 / $800.00` (**`$30.75` remaining**).
  - **Standing fresh-context audit spend:** `$53.51 + $0.4525 = $53.96 / $100.00` (**`$46.04` remaining**).

### Passing Implementations Verified on Real Silicon

Each row gives the exact verified artifact metrics for one passing cell (all 6 verified `shown` by both `odeverify` and `ode-verify2`):

| Task | Model | Target | Arm | Round | Cost | Fns | Insns | Code Bytes | Native Silicon |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| `zstd_compressed_block` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | R3 | $1.187 | 51 | 3,767 | 15,420 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | R3 | $1.112 | 48 | 3,793 | 15,508 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | R3 | $1.265 | 51 | 3,767 | 12,814 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | R4 | $1.563 | 47 | 3,707 | 12,473 B | `NATIVE_PASS 53/53` |
| `zstd_compressed_block` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | R5 | $0.624 | 53 | 3,697 | 15,116 B | `NATIVE_PASS 53/53` |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | R4 | $0.331 | 18 | 1,093 | 4,472 B | `NATIVE_PASS 50/50` (`1.00 cyc/B`) |

---

## Layer 2 — Ode Toolchain Behavior (Steps 1–8 Audit & Fixes)

### Steps 1–2 (Pre-run fresh-context audits, Commit 214 `c433c838`)
Six zero-history jobs (2 adversarial bug audits + 4 Two-Way Wirth 2A/2B audits, `$0.4525`) reviewed `633b6cd0..bb03dbc1` plus `docs/QUICKSTART.md` and `paper/ode.typ`:
- **Zero verifier soundness holes or Lean-vs-Rust parity issues** found.
- Fixed every actionable bug and Wirth finding before Run 9 (6/6 RED on `bb03dbc1`, 6/6 GREEN on head, 4/4 fault kills): restored `open_first_hold = False` when consumed on `t open`, added `seen_open_eq` cycle guard, fixed `spec_fuel_hit` propagation before diagnostic selection, prevented `triage_run()` from mistaking a non-`results-` summary JSON for a sibling cell artifact, centered 110-char comparison windows around the matched token, required `row` in `_local_wrapper_def_hint`, omitted `enclosing loop` labels outside loops, updated `inline fn` error example to `const k: u64`, and documented `maintains` comparison operators in `docs/QUICKSTART.md`.

### Step 4 (Harness/process bug audit)
- **Zero harness, relay, or grading bugs** triggered across all 36 cells / 172 rounds (`0` API errors, `0` arm64 relay drops, `0` malformed artifacts). All fetched files matched pre-registered BLAKE3 digests.

### Step 5 (Harness/process speedup audit)
- Crucible 9 completed 36 frontier cells (172 rounds, including 40-fn `x25519` and 53-fn `zstd_compressed_block`) in **8.4 minutes** (12 workers). Mean Ode tool time was **33.9 s/task** (`zstd_frame_decode`: `21.3 s`, `zstd_compressed_block`: `33.2 s`, `x25519`: `47.1 s`), while API wait was **242.9 s/task** (**87.8%** of total wall-clock latency). No harness bottleneck exceeded API latency.

### Step 6 (Ode verifier bug & parity audit)
- **Zero `odeverify` (Lean 4) vs `ode-verify2` (Rust) parity mismatches** across all 172 rounds and all 6 passing binaries (18–53 functions, up to 3,793 instructions). No soundness issues were triggered.

### Step 7 (Prover & compiler bug audit — fixed in Commit 216 `33de0bbc`)
1. **`GaveUp` wrote an empty `.proof` file, making `--locate` blame instruction 0 (`proof-core/prove.py`):** On 3 separate `x25519` cells (`gpt-6.2-sol` `arm64` R4 and `x86_64` R4 × 2), `normalize` passed 329 obligations and exhausted its `20M` fast-fail solver budget at the final `unroll` `ret` (line 145, 634 facts), without ever calling `fail()`. Because `Prover.ask()` did not record `deepest_proof` / `deepest_said`, `except GaveUp:` wrote an empty proof prefix `[]`, causing `odeprove --locate` to replay from PC 0 and report a bogus `cannot show: x2(b) + v33 (0..3) >= 0` at line 136 (`pc +0x3c`)! Fixed by tracking `deepest_proof` / `deepest_said` in `Prover.ask()` and writing it on `GaveUp` when deeper than `best_last`. Live replay of `sol` `arm64` R4 now pinpoints the exact real failure at line 145 (`ret`, `need same`, 634 inequalities).
2. **HL-vs-asm sniffer misclassified multi-line `join maintains` starting with `b == ...` as AArch64 `b` (`lang/hl_ast.py`):** In `x25519__gpt-6.2-sol__arm64__exp_selfload` R5, `instruction_word()` saw `b == spec.fold2_w(x0,x1,x2,x3,x4,h,1),` and classified it as an AArch64 branch instruction `b`, aborting compilation of valid High-Level Ode code. Fixed by excluding lines whose operand begins with a comparison/logical operator (`==`, `!=`, `<=`, `>=`, `<`, `>`, `&&`, `||`) from `instruction_word()`.

### Step 8 (Diagnostics & docs audit — fixed in Commit 216 `33de0bbc`)
1. **Cryptic `:` token parse error on `stack(arm64) src: sn bytes` inside a body (`lang/hl_ast.py`):** Blocked `zstd_frame_decode__gpt-6.2-astra__arm64__exp_prompt` R5 across 4 functions. Fixed in `StackDeclStmt` parsing to explain that grouped `stack(...) a, b` inside a function body omits `: type` (put `stack(...) p: n bytes` in the `fn(...)` parameter list).
2. **Missing hint for byte-writing + value-returning helper (`lang/ode_tool.py`):** Blocked 2 `zstd_frame_decode` cells (`astra` `x86_64` selfload R3, `sol` `arm64` prompt R3) with raw `refused: a called function that writes a run of bytes for its caller and does more: not here yet`. Added a direct hint explaining that byte-writing helpers (`ensures out = ...`) must return `void`.
3. **Missing hint for `spec.def(...)` inequalities in `maintains` (`lang/ode_tool.py`):** Blocked `zstd_compressed_block__gpt-6.2-sol__x86_64__exp_prompt` R5 with raw `refused: a use of a definition can only be said to be equal to a number`. Added a direct hint explaining `let v := ...`, `v == spec.f(...)`, and `v < bound`.

---

## Layer 3 — Ode Language Learnings from the cOders (Step 9 Residual RCA)

After factoring out the 5 toolchain bugs fixed in Commit 216, three concrete residual patterns explain the remaining failures:

1. **Why `x25519` reached `0/12` despite all 8 `gpt-6.2-*` cells reaching deep proof rounds:**
   - **Carry-folding `fold2_w` / `red_pack` DAG explosion (4 cells: `astra` arm64 R4 & x86_64 R4, `sol` arm64 R4 & x86_64 R5):** In `x25519_spec.ode`, `norm_step` passes 6 nested calls of `fold2_w(fold2_w(...), ...)` into `red_pack`, where `red_pack` branches on `c51(y4 + ...)` (a kept-out-of-trace value). Models naturally split `norm_step` into a `fold2` helper calling `canonical_word` (returning `spec.red_pack(...)`), but the prover opened `red_pack` before collapsing the 6 `fold2_w` arguments, hitting `cannot decide: is v275 equal to 1` (`need compare`). **High-leverage future win:** matching held calls inside `norm_step` by factoring `fold2_w` helpers or preferring outer `fold2_w` unfolds before opening a callee-matched `red_pack` (zero Meter 1/2 cost — pure prover ordering!).
   - **`k[i]` loaded before `if i == 0` vs `clamp_byte(k, 0)` reading `k[0]` (2 cells: `astra` arm64 R5 `scalarbit` & x86_64 R4 `keybit`):** Writing `var b := k[i]; if i == 0 { b := (b >> 3) << 3 }` creates `v35 = k[v33]` in code vs `v40 = k[0]` in spec under `v33 == 0`, buried under `((v35 / 8) % 2) == ((v40 / 8) % 2)`. Loading `k[0]` directly inside `if i == 0` (or auto-equating `k[idx] == k[0]` when `idx == 0` is provable at the load site) closes `scalarbit` immediately.
   - **2x overflow in `prod` / `timesword` (`2*v45 + v105 <= 2^64 - 1`, 2 cells: `astra` arm64 R4 & x86_64 R5):** Models computed `2 * limb` inside 255-bit doubling loops without putting `limb < 2^52` in the loop's `maintains` clause.
2. **Why `zstd_frame_decode` remained harder (`1/12`) than `zstd_compressed_block` (`5/12`):**
   - Two `gpt-6.2-astra` cells (`arm64` R3, `x86_64` R5) manually filled a local `buf tmp[256]` and then tried dynamic `tmp[p]` indexing inside the XXH64 checksum loop (hitting `framerun_join_or_multibyte`), whereas `zstd_frame_decode_spec.ode` defines `pl_xxh_low32(src, sn, n)` directly over `src` without a `tmp` buffer. Meanwhile `zstd_frame_decode.json` still advertises `xxh_lib.zstd_xxh64_low32_256(buf, n)`, tempting models to materialize a `buf[256]`.
   - `gpt-6.2-astra`'s `zstd_compressed_block` **4/4 sweep** (`3.25` rounds mean, `12,473 B` on x86-64) confirms again that **total helper specs + composable hash-pinned libraries (`zstd_seq_tables.ode`)** give fast models effortless multi-ISA convergence.
3. **Recommended next Crucible target:**
   - Re-run `x25519` + `zstd_frame_decode` after Commit 216 (plus a small prover improvement to avoid opening a held-matched `red_pack` before matching its `fold2_w` arguments and auto-equating provably-equal-index byte loads), and add `mlkem_ntt` (FIPS 203 post-quantum NTT) as the next frontier task once `x25519` cracks!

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
| Crucible 9 (c214) | `x25519` | 🟥🟥🟥🟥 ($1.746 · 330.6s api · 63.4s ode) | 🟥🟥🟥🟥 ($0.545 · 402.9s api · 73.3s ode) | 🟥🟥🟥🟥 ($0.230 · 231.9s api · 4.6s ode) | **0/12** ($0.840 · 321.8s api · 47.1s ode) |
| Crucible 9 (c214) | `zstd_compressed_block` | 🟩🟩🟩🟩 ($1.282 · 221.5s api · 43.5s ode) | 🟩🟥🟥🟥 ($0.628 · 289.6s api · 49.3s ode) | 🟥🟥🟥🟥 ($0.208 · 195.9s api · 6.9s ode) | **5/12** ($0.706 · 235.7s api · 33.2s ode) |
| Crucible 9 (c214) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($1.239 · 165.5s api · 21.3s ode) | 🟥🟩🟥🟥 ($0.390 · 243.5s api · 34.6s ode) | 🟥🟥🟥🟥 ($0.122 · 104.8s api · 8.0s ode) | **1/12** ($0.584 · 171.3s api · 21.3s ode) |
| **All Crucibles** | **All tasks** | **14/40** ($1.353 · 209.6s api · 66.3s ode; tot $54.11) | **6/56** ($0.469 · 250.9s api · 54.2s ode; tot $26.27) | **0/56** ($0.194 · 258.2s api · 14.8s ode; tot $10.84) | **20/152** ($0.600; tot $91.22) |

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
| Crucible 9 (c214) | `gpt-6.2-astra` | 🟥🟩🟥🟥🟩🟥🟥🟩🟥🟥🟩🟥 | 4/12 (33.3%) | $1.422 | 239.2 s | 42.7 s | **281.9 s** | $17.07 |
| Crucible 9 (c214) | `gpt-6.2-sol` | 🟥🟩🟥🟥🟥🟩🟥🟥🟥🟥🟥🟥 | 2/12 (16.7%) | $0.521 | 312.0 s | 52.4 s | **364.4 s** | $6.25 |
| Crucible 9 (c214) | `qwen4-max` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.187 | 177.5 s | 6.5 s | **184.0 s** | $2.24 |
| **Crucible 9 (c214)** | **All models** | — | **6/36 (16.7%)** | **$0.710** | **242.9 s** | **33.9 s** | **276.8 s** | **$25.56** |

### Crucible 9 (c214) — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.648 | 319.0 s | 68.5 s | **387.4 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.790 | 369.9 s | 90.2 s | **460.1 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.763 | 315.0 s | 51.5 s | **366.4 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.782 | 318.4 s | 43.5 s | **361.8 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.526 | 324.2 s | 87.9 s | **412.2 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.551 | 393.7 s | 95.1 s | **488.8 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.546 | 454.4 s | 50.5 s | **504.8 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.558 | 439.1 s | 59.9 s | **499.0 s** |
| `x25519` | `qwen4-max` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.183 | 187.5 s | 3.7 s | **191.2 s** |
| `x25519` | `qwen4-max` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.226 | 212.9 s | 5.0 s | **217.9 s** |
| `x25519` | `qwen4-max` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.244 | 272.1 s | 2.8 s | **274.9 s** |
| `x25519` | `qwen4-max` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.268 | 255.2 s | 6.8 s | **262.0 s** |
| `zstd_compressed_block` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $1.187 | 204.8 s | 38.9 s | **243.7 s** |
| `zstd_compressed_block` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟩 PASS | $1.112 | 197.5 s | 49.1 s | **246.6 s** |
| `zstd_compressed_block` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.265 | 210.2 s | 37.7 s | **247.9 s** |
| `zstd_compressed_block` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟩 PASS | $1.563 | 273.6 s | 48.4 s | **322.0 s** |
| `zstd_compressed_block` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟩 PASS | $0.624 | 296.0 s | 70.7 s | **366.6 s** |
| `zstd_compressed_block` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.636 | 296.2 s | 40.9 s | **337.1 s** |
| `zstd_compressed_block` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.646 | 312.4 s | 41.8 s | **354.2 s** |
| `zstd_compressed_block` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.608 | 253.8 s | 43.7 s | **297.5 s** |
| `zstd_compressed_block` | `qwen4-max` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.119 | 115.5 s | 5.3 s | **120.8 s** |
| `zstd_compressed_block` | `qwen4-max` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.372 | 374.6 s | 12.1 s | **386.7 s** |
| `zstd_compressed_block` | `qwen4-max` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.179 | 136.7 s | 5.3 s | **142.0 s** |
| `zstd_compressed_block` | `qwen4-max` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.164 | 156.8 s | 5.0 s | **161.8 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.209 | 185.0 s | 14.8 s | **199.9 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.421 | 199.4 s | 19.7 s | **219.1 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.160 | 140.0 s | 36.4 s | **176.4 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.166 | 137.5 s | 14.2 s | **151.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.424 | 279.8 s | 36.4 s | **316.2 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟩 PASS | $0.331 | 207.5 s | 26.9 s | **234.5 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.422 | 243.5 s | 27.2 s | **270.6 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.381 | 243.3 s | 47.9 s | **291.1 s** |
| `zstd_frame_decode` | `qwen4-max` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.118 | 78.5 s | 9.0 s | **87.5 s** |
| `zstd_frame_decode` | `qwen4-max` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.128 | 137.2 s | 12.2 s | **149.4 s** |
| `zstd_frame_decode` | `qwen4-max` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.098 | 85.4 s | 5.7 s | **91.1 s** |
| `zstd_frame_decode` | `qwen4-max` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.145 | 117.9 s | 5.2 s | **123.1 s** |
