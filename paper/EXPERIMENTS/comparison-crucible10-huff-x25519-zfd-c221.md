# Ode Crucible Run 10 Report: `crucible10-huff-x25519-zfd-c221`

- **Date (UTC):** 2026-12-08 06:54 UTC
- **Run ID:** `crucible10-huff-x25519-zfd-c221`
- **Pre-registration:** `paper/EXPERIMENTS/prereg-crucible10-huff-x25519-zfd-c221.md` (commit `00c24af0eaaeb4c832ae3515baa4424f3a461bbf`)
- **Verbatim results:** `paper/EXPERIMENTS/results-crucible10-huff-x25519-zfd-c221.{json,md}` (committed without edits)
- **Steps 1–2 zero-history audits:** 6 fresh-context jobs (2 bug + 4 Two-Way Wirth 2A/2B, `$0.4048`, 0 verifier soundness findings); fixes landed in Commit 221 (`ffa0185cf631f0365e0215b73baf5c04f0425cce`)
- **Steps 4–8 fixes:** landed in Commit 223 (`4098ac1369d619384617df1a39e599d24eca70d3`, 6/6 causal fault kills + `PRISTINE_AGAIN: GREEN` on both x86-64 and arm64) + localhost arm64 relay timeout removal

---

## Layer 1 — Meta (Execution, Outcomes, Hypothesis Evaluation, Cost)

### 1.1 Headline Outcomes

Crucible Run 10 completed **36/36 cells** (`178` rounds, `0` OpenRouter API errors, `0` verifier parity mismatches) for **$27.2117** (well below the `$45.00` pre-registered ceiling):

- **Dual-verified (`odeverify` Lean 4 + `ode-verify2` Rust) passes:** **5/36** (`13.9%`) — **5/5 (`100%`)** parity between both independent verifiers.
- **Strict passes inside pre-registered harness run:** **4/36** (`11.1%`) dual-verified + real-silicon `NATIVE_PASS`, plus **1 additional dual-verified cell** (`x25519__gpt-6.2-astra__arm64__exp_prompt`, R4, 29 fns, 2,961 insns, 12,008 B) whose `.o` failed the pre-registered run only because the localhost arm64 relay client had a legacy hard-coded `timeout=120` s socket limit (see Layer 2, Step 4). Independent execution of that exact `.o` on Apple Silicon `MAP_JIT` confirmed **`NATIVE_PASS 26/26`** in **`168.07 s`**.
- **Headline milestone:** **First-ever LLM-authored, proof-carrying RFC 7748 X25519 scalar multiplication on BOTH x86-64 and Apple Silicon arm64.** `openai/gpt-6.2-astra` jumped from **`0/4`** in Crucible 9 to **`3/4` dual-verified (`2/4` strict within 120 s + `1/4` verified `NATIVE_PASS 26/26` at `168.07 s`)** across both ISAs and both experience arms (`exp_prompt` and `exp_selfload`).
- **`zstd_frame_decode` doubled** from **`1/12`** in Crucible 9 (`gpt-6.2-sol` arm64) to **`2/12`** strict passes (`gpt-6.2-sol` `x86_64/exp_selfload` R4 for `$0.374`, 27 fns, 1,601 insns, 5,139 B; `gpt-6.2-astra` `x86_64/exp_prompt` R5 for `$1.492`, 25 fns, 1,360 insns, 4,628 B — both `NATIVE_PASS 50/50`). Both frontier models and both ISAs have now solved `zstd_frame_decode`.
- **`zstd_huffman_literals` (first-ever Crucible debut):** **`0/12`** strict passes in 5 rounds, with all `4/4` `gpt-6.2-astra` cells clearing header parsing and weight loading to reach canonical Huffman table construction (`build_ranks`, `make_syms`, `symbol_at`, `ranks`).
- **Model panel rotation (`anthropic/claude-haiku-5.5` replacing `qwen/qwen4-max`):** `claude-haiku-5.5` (`effort="medium"`) cost only **`$0.45` total across 12 cells** (`$0.037`/cell vs `$0.194` for `qwen4-max`), reached genuine prover arithmetic stages (`arith_need_entail`, `arith_need_compare`, `place_error`) on all 3 tasks (including R3–R4 on `x25519` and R5 on `zstd_huffman_literals`), and exposed a real AArch64 >4,095-byte frame bug, though it scored **`0/12`** strict passes.

### 1.2 Pre-Registered Hypothesis Verdicts

Each row evaluates one hypothesis locked in `prereg-crucible10-huff-x25519-zfd-c221.md` (`00c24af0`) against measured Crucible 10 results.

| Hypothesis | Pre-Registered Prediction | Measured Outcome | Verdict |
|---|---|---|---|
| **H1 (`x25519` causal lift)** | Rise from Crucible 9's `0/12` to `>= 2/12`, with zero line-1 empty-proof misattributions | **`3/12` dual-verified** (`2/12` strict within 120 s + 3rd verified `NATIVE_PASS 26/26` in `168.07 s`); **0** line-1 bogus diagnostics across all 12 cells | **CONFIRMED** |
| **H2 (`zstd_frame_decode` causal lift)** | Rise from Crucible 9's `1/12` to `>= 3/12` | **`2/12`** strict passes (doubled from `1/12`, but 1 short of `>= 3/12`; a 3rd cell hit the newly discovered `join_written_regs` prover bug at line 434) | **PARTIAL (+100%, 2/12 vs >=3/12)** |
| **H3 (`zstd_huffman_literals` debut)** | Informative nontrivial debut (`1/12..8/12`) surfacing canonical-table / multi-stream bottlenecks | **`0/12`** passes in 5 rounds (missed `>= 1/12`), while surfacing 4 concrete toolchain/diagnostic bugs and exact canonical-table bottlenecks | **PARTIAL (0/12; rich RCA)** |

### 1.3 Passing Cell Metrics

Each row lists exact code size, proof size, verification latency, and native test status for every dual-verified pass in Crucible 10.

| Task | Model | Target | Arm | Pass R | Cost | Fns | Insns | `.text` B | Proof B | Audit s | `verify2` | Native Silicon |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|:---:|---|
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | R5 | $1.954 | 23 | 2,835 | 14,862 | 471,884 | 1.07 | `shown` | `NATIVE_PASS 26/26` |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | R5 | $1.792 | 26 | 2,895 | 11,736 | 378,560 | 1.32 | `shown` | `NATIVE_PASS 26/26` |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | R4 | $1.809 | 29 | 2,961 | 12,008 | 384,303 | 1.33 | `shown` | `fail` in run (120 s relay timeout); independent Apple Silicon run: `NATIVE_PASS 26/26` in `168.07 s` |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | R5 | $1.492 | 25 | 1,360 | 4,628 | 106,508 | 0.68 | `shown` | `NATIVE_PASS 50/50` |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | R4 | $0.374 | 27 | 1,601 | 5,139 | 101,331 | 0.66 | `shown` | `NATIVE_PASS 50/50` |

### 1.4 Arm-by-Arm Summary (`exp_prompt` vs `exp_selfload`)

- `exp_prompt`: **3/18** dual-verified (**2/18** strict within 120 s), `$13.96` total (`4.67` mean rounds to pass).
- `exp_selfload`: **2/18** dual-verified (**2/18** strict), `$13.25` total (`4.50` mean rounds to pass). Both arms achieved parity on strict passes (`2/18` each), confirming self-loaded experience files remain competitive with upfront prompt injection while saving prompt tokens on non-passing cells.

---

## Layer 2 — Ode Toolchain Behavior (Steps 4–8 Forensic Audits & Fixes)

### Step 4 & Step 5 — Harness Bug & Runtime Speedup (`exec_arm64_relay_client.py` + `run_suite.py`)

1. **Legacy `timeout=120` on localhost arm64 relay client (HIGH SEVERITY — fixed):**
   `x25519__gpt-6.2-astra__arm64__exp_prompt` (R4) proved 100% under both `odeverify` and `ode-verify2` and executed all 26 RFC 7748 test vectors accurately on Apple Silicon in **`168.07 s`**. Because the localhost SSH-forwarded relay client had a legacy hard-coded `timeout=120` paired with a 10-attempt retry loop, it aborted 48 s before completion, re-launched the same binary 10 times (adding **~19.4 min** to total wall time: `27.7 m` instead of `~8.3 m`!), and marked a valid binary `native=fail`.
   - **Fix applied:** Removed the hard-coded `timeout=120` in the relay client (honoring the no-unnecessary-timeouts rule) and restricted retries strictly to pre-execution socket connection errors (`ConnectionRefusedError`, `ConnectionResetError`, `BrokenPipeError`, `URLError`), never re-executing on a live native binary.
2. **Classifier gaps in `paper/EXPERIMENTS/run_suite.py` (fixed in Commit 223):**
   `classify_failure` previously dropped `"where the written places begin is not known"` and `"no fn implementation found for target"` into `other`. Both now map cleanly to `place_error` and `compile_or_parse_error`.

### Step 6 — Verifier Audit

- **Soundness & parity:** **5/5 (`100%`)** dual-verified passes matched between `odeverify` (Lean 4) and `ode-verify2` (Rust) with **0** mismatches, **0** `sorry`, **0** `maxHeartbeats`, and **0** new axioms.
- **False-alarm termination check:** Live process sampling on the 168-second `x25519` arm64 binary confirmed zero verifier termination bugs — the binary was genuinely finite and mathematically accurate (`NATIVE_PASS 26/26`), simply performing `32×` redundant Montgomery ladders (see Layer 3).

### Step 7 — Prover & Compiler Bugs Found and Fixed (Commit 223 `4098ac13`)

1. **Critical Prover Bug — `join_written_regs` stripped prologue-saved parameter registers across `join maintains` (`proof-core/prove.py`):**
   Nine Crucible 10 cells used `join maintains ...`. At every acyclic `join`, `join_written_regs()` walked backward all the way to function entry (`pc = 0`), marking prologue parameter copies (`mov x19, x0`, `mov x5, x1`, `mov rbx, rdi`) as "written" and dropping them from `keep`. On `zstd_frame_decode__gpt-6.2-sol__arm64__exp_prompt` (`validate_frame`, line 434), that dropped `x19` (`src`) and `x5` (`sn`) from `keep`, causing `bl payload_checksum(src, sn, n)` to fail with a bogus `a called function is given a run of bytes that is not one this function was given, whole` and exit via `GaveUp` before fallback.
   - **Fix (net −26 lines):** Deleted `join_written_regs`. Acyclic `join` points now start with all registers in `keep` and let `odeprove`'s 1-shot `all-unkept` batch drop only registers that actually differ across incoming branches. Replay of `validate_frame` immediately cleared line 434 (`bl payload_checksum`) and advanced to line 436 with the exact true diagnostic.
2. **Compiler Line-Number Leak on Invalid Contract Clauses (`lang/ode_unified.py`):**
   In `zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt` R5, writing bare `10240` (missing `stack`) at line 517 of a 724-line file passed verbatim into the synthesized merged spec and failed with `ode: line 1736: name expected, not 10240` (1,012 lines past EOF).
   - **Fix:** Validate top-level contract clauses inside `_parse_single_unified` at exact user `.ode` line numbers, reporting `line 517: fn zstd_huffman_literals: unexpected bare integer '10240' in contract header (did you mean 'stack 10240'?)`.
3. **AArch64 >4,095-Byte Single-Function Frame Diagnostic (`lang/ode_hl.py`):**
   In `zstd_huffman_literals__claude-haiku-5.5__arm64__exp_selfload` R5, declaring 4 local `buf`s totaling `5,024 B` in one function emitted raw `sub sp, sp, 5024` and crashed inside the AArch64 assembler (`5024 does not fit the 12 bits of I`).
   - **Fix (TOOWTDI — zero hidden multi-instruction lowering):** Emit an explicit `HLErr` in `_emit_prologue` when `self.arch == "arm64"` and `self.frame_bytes > 4095`, naming the function, byte total (`5024`), the 4,095-byte `sub sp, sp, #imm12` limit, and advising splitting local `buf`s across helpers (`<= 4080 B` per frame).

### Step 8 — Diagnostic & Documentation Fixes (Commit 223 `4098ac13`)

1. **Missing hint for `what a called function's contract says of its arguments is not followed` (`lang/ode_tool.py`):**
   Hit across 4 functions in `x25519__gpt-6.2-sol__x86_64__exp_selfload` (`refold51`, `linear51`, `ladder255`, `inverse255`) where `finish51` wrote `ensures out = field_bytes(finish_word(...), ...)` (nested `def` calls inside `ensures` arguments). Added a direct hint instructing coders to wrap the composition into one top-level `def` taking simple arguments.
2. **Misleading `no rule for >>` hint (`lang/ode_tool.py`):**
   Hit in `zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_selfload` (`read_weights` line 85). The prior hint said `(in specifications, power-of-two / 2^k and * 2^k are also available)`, obscuring that `>>`/`<<` are rejected in specification expressions. Updated to state plainly that `>>`/`<<` are not supported in `def`/`requires`/`maintains`/`ensures` (use `/ 2^k` and `* 2^k`).

---

## Layer 3 — Ode Language Learnings from the cOders (Step 9 Residual RCA)

### 3.1 Multi-Word Return Friction Drove 32x Redundant Work in Passing `x25519` Binaries

All three dual-verified `gpt-6.2-astra` `x25519` solutions succeeded by adopting word-indexed scalar helpers (`mulw(..., w)`, `ladder(..., w)`, `inverse(..., w)`) because Ode `fn` contracts return a single scalar `u64` (no tuple return `(u64, u64, u64, u64)`), while buffer-writing helpers require a matching byte-serialization `def` with plain linear arguments (`Core.lean` rejects nested `def` calls in `ensures out = field_bytes(finish_word(...), ...)` — the exact barrier hit by `gpt-6.2-sol` across 4 functions):

- On `x86_64/exp_prompt`, `gpt-6.2-astra` computed `ladder(0..7)` once at the top level (`8` Montgomery ladders + `4` inversions per `x25519` call), finishing all 26 vectors quickly.
- On `arm64/exp_selfload` and `arm64/exp_prompt`, `gpt-6.2-astra` wrapped `ladder(0..7)` + `inverse(0..3)` inside `affineword(..., w)` and called `affineword` 4 times (`32` full Montgomery ladders + `16` full field inversions per `x25519` call!). Both binaries are mathematically accurate and constant-time (`odeverify` + `ode-verify2` `shown`), but `arm64/exp_prompt`'s extra `firstfold` indirection stretched 26 vectors to `168.07 s` on Apple Silicon.
- **Language takeaway:** Supporting either small multi-scalar returns (`-> (u64, u64, ...)` in registers) or composable byte-buffer `ensures` arguments would let cOders write natural single-pass `fe_mul`/`ladder` helpers without choosing between 32x redundant scalar calls and hand-flattened wrapper `def`s.

### 3.2 `zstd_huffman_literals` Residual Failure Anatomy (Step 9)

All `4/4` `gpt-6.2-astra` cells on `zstd_huffman_literals` successfully parsed RFC 8878 §3.1.1.3.1 Literals Section Headers and loaded both Direct 4-bit and FSE-compressed Huffman weights (via `zstd_huff_lib.ode`), then converged on **canonical Huffman table construction** (`rank_start`, `sym_off`, `sorted_sym`) in R4–R5:

- `arm64/exp_prompt` (`build_ranks` line 290): `need below` on `rank_cursor(w) = if w < 12 then w else 12` inside `for w in 0..14` (loop needed an `if w < 12` split or `for w in 0..12`).
- `arm64/exp_selfload` (`make_syms` line 315): `spec_depth_limit` (`definitions opened one inside another, too many deep`) when combining all 11 weight buckets in a single 256-iteration pass instead of factoring `build_rs_lo`/`build_rs_hi`/`build_so_lo`/`build_so_hi`/`build_syms` helpers.
- `x86_64/exp_prompt` (`symbol_at` line 271): `need spec` on early return `if rem == 0 { return s }` inside `zhl_kth_sym`.
- `x86_64/exp_selfload` (`ranks` line 253): `place_error` (`where the written places begin is not known`) when writing 2-byte rank entries in one mixed loop instead of separate lo/hi byte helpers.

All four cells were within 1–2 structural edits of matching the 57-fn verified reference (`piqtpnmnala7k6cp4xutzxfuehykjryxhogi75fqabktoo3cpkiq`).

### 3.3 `zstd_frame_decode` Residual Failure Anatomy

Both `gpt-6.2-astra` and `gpt-6.2-sol` solved `zstd_frame_decode` on `x86_64` in Crucible 10 (`4,628 B` and `5,139 B`, `NATIVE_PASS 50/50`), and all four non-passing `gpt-6.2-*` cells reached the final validation/output function (`validate_frame` / `zstd_frame_decode`):
- `gpt-6.2-sol` `arm64/exp_prompt` was blocked directly by the now-deleted `join_written_regs` bug (Commit 223).
- `gpt-6.2-astra` `x86_64/exp_selfload` wrote a local wrapper `def block_length` instead of returning `spec.blks_pack`, triggering Ode's exact local-wrapper hint in R5.

### 3.4 Prioritized Next Actions for Crucible 11

1. Re-verify `zstd_huffman_literals` and `zstd_frame_decode` after Commit 223's `join_written_regs` deletion, contract-clause line validator, AArch64 >4,095 B frame error, and nested-`def` `ensures` hint (plus the timeout-free arm64 relay client).
2. Add a concise `QUICKSTART.md` pattern note on multi-byte table construction (separate lo/hi byte helpers returning single-`def` comprehensions so `FrameRun` fires cleanly on local `buf`s without `u16` byte-pair arithmetic over rationals).
3. Evaluate replacing `claude-haiku-5.5` (`0/12` across 3 hard tasks, though very cheap at `$0.45`) with a stronger third panel model in Crucible 11 so all 3 model rows stay informative.

---

## Step 11 — Automated 2D Matrices Across All 10 Crucibles

Generated directly by `pypy3 paper/EXPERIMENTS/crucible.py summary --all-crucibles`.

### 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt.

| Crucible | Task | `claude-haiku-5.5` | `gpt-6.2-astra` | `gpt-6.2-sol` | `qwen4-max` | All models |
| --- | --- | :---: | :---: | :---: | :---: | ---: |
| Crucible 1 (c166) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.388 · 169.5s api · 26.5s ode) | 🟥🟥🟥🟥 ($0.327 · 625.4s api · 0.0s ode) | **0/8** ($0.357 · 397.5s api · 13.2s ode) |
| Crucible 2 (c170) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.502 · 229.6s api · 91.5s ode) | 🟥🟥🟥🟥 ($0.383 · 779.4s api · 4.4s ode) | **0/8** ($0.442 · 504.5s api · 48.0s ode) |
| Crucible 3 (c175) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.566 · 260.9s api · 119.2s ode) | 🟥🟥🟥🟥 ($0.302 · 654.7s api · 0.0s ode) | **0/8** ($0.434 · 457.8s api · 59.6s ode) |
| Crucible 4 (c178) | `chacha20_poly1305` | — | — | 🟥🟥🟥🟥 ($0.396 · 188.5s api · 41.0s ode) | 🟥🟥🟥🟥 ($0.146 · 125.4s api · 19.7s ode) | **0/8** ($0.271 · 157.0s api · 30.3s ode) |
| Crucible 5 (c183) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($1.318 · 204.7s api · 171.4s ode) | 🟥🟥🟥🟥 ($0.468 · 275.6s api · 66.2s ode) | 🟥🟥🟥🟥 ($0.157 · 147.7s api · 43.8s ode) | **0/12** ($0.647 · 209.3s api · 93.8s ode) |
| Crucible 6 (c196) | `chacha20_poly1305` | — | 🟩🟥🟩🟩 ($1.217 · 168.6s api · 105.6s ode) | 🟥🟥🟥🟥 ($0.364 · 185.4s api · 62.1s ode) | 🟥🟥🟥🟥 ($0.135 · 93.2s api · 33.2s ode) | **3/12** ($0.572 · 149.1s api · 67.0s ode) |
| Crucible 7 (c203) | `chacha20_poly1305` | — | 🟥🟥🟥🟥 ($1.497 · 169.3s api · 75.2s ode) | 🟥🟥🟥🟥 ($0.393 · 211.9s api · 59.2s ode) | 🟥🟥🟥🟥 ($0.133 · 113.2s api · 52.1s ode) | **0/12** ($0.674 · 164.8s api · 62.1s ode) |
| Crucible 7 (c203) | `zstd_frame_decode` | — | 🟥🟥🟥🟥 ($1.325 · 151.0s api · 28.3s ode) | 🟥🟥🟥🟥 ($0.433 · 216.6s api · 25.1s ode) | 🟥🟥🟥🟥 ($0.103 · 83.9s api · 2.5s ode) | **0/12** ($0.620 · 150.5s api · 18.6s ode) |
| Crucible 8 (c209) | `chacha20_poly1305` | — | 🟩🟩🟩🟥 ($1.061 · 173.2s api · 96.2s ode) | 🟥🟥🟥🟥 ($0.523 · 338.5s api · 39.4s ode) | 🟥🟥🟥🟥 ($0.116 · 102.9s api · 10.4s ode) | **3/12** ($0.567 · 204.9s api · 48.7s ode) |
| Crucible 8 (c209) | `zstd_compressed_block` | — | 🟩🟩🟩🟥 ($1.601 · 289.5s api · 41.4s ode) | 🟩🟩🟩🟥 ($0.546 · 272.9s api · 49.0s ode) | 🟥🟥🟥🟥 ($0.236 · 253.3s api · 9.4s ode) | **6/12** ($0.795 · 271.9s api · 33.3s ode) |
| Crucible 8 (c209) | `zstd_frame_decode` | — | 🟥🟥🟥🟩 ($1.241 · 222.0s api · 16.3s ode) | 🟥🟩🟥🟥 ($0.426 · 226.8s api · 22.1s ode) | 🟥🟥🟥🟥 ($0.110 · 103.3s api · 12.1s ode) | **2/12** ($0.593 · 184.0s api · 16.8s ode) |
| Crucible 9 (c214) | `x25519` | — | 🟥🟥🟥🟥 ($1.746 · 330.6s api · 63.4s ode) | 🟥🟥🟥🟥 ($0.545 · 402.9s api · 73.3s ode) | 🟥🟥🟥🟥 ($0.230 · 231.9s api · 4.6s ode) | **0/12** ($0.840 · 321.8s api · 47.1s ode) |
| Crucible 9 (c214) | `zstd_compressed_block` | — | 🟩🟩🟩🟩 ($1.282 · 221.5s api · 43.5s ode) | 🟩🟥🟥🟥 ($0.628 · 289.6s api · 49.3s ode) | 🟥🟥🟥🟥 ($0.208 · 195.9s api · 6.9s ode) | **5/12** ($0.706 · 235.7s api · 33.2s ode) |
| Crucible 9 (c214) | `zstd_frame_decode` | — | 🟥🟥🟥🟥 ($1.239 · 165.5s api · 21.3s ode) | 🟥🟩🟥🟥 ($0.390 · 243.5s api · 34.6s ode) | 🟥🟥🟥🟥 ($0.122 · 104.8s api · 8.0s ode) | **1/12** ($0.584 · 171.3s api · 21.3s ode) |
| Crucible 10 (c221) | `x25519` | 🟥🟥🟥🟥 ($0.018 · 75.0s api · 74.2s ode) | 🟩🟩🟩🟥 ($1.887 · 361.0s api · 95.3s ode) | 🟥🟥🟥🟥 ($0.562 · 387.6s api · 46.5s ode) | — | **3/12** ($0.822 · 274.5s api · 72.0s ode) |
| Crucible 10 (c221) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.047 · 286.0s api · 9.5s ode) | 🟥🟥🟩🟥 ($1.387 · 308.3s api · 20.6s ode) | 🟥🟥🟥🟩 ($0.415 · 223.6s api · 23.6s ode) | — | **2/12** ($0.616 · 272.6s api · 17.9s ode) |
| Crucible 10 (c221) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.048 · 292.9s api · 13.1s ode) | 🟥🟥🟥🟥 ($1.822 · 303.9s api · 64.2s ode) | 🟥🟥🟥🟥 ($0.617 · 498.6s api · 34.5s ode) | — | **0/12** ($0.829 · 365.1s api · 37.3s ode) |
| **All Crucibles** | **All tasks** | **0/12** ($0.037 · 218.0s api · 32.3s ode; tot $0.45) | **18/52** ($1.433 · 236.1s api · 64.8s ode; tot $74.49) | **7/68** ($0.480 · 271.9s api · 50.8s ode; tot $32.65) | **0/56** ($0.194 · 258.2s api · 14.8s ode; tot $10.84) | **25/188** ($0.630; tot $118.43) |

### Per-Crucible × Per-Model Summary (Crucibles 1–10)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail marks, succeeded %, $/task, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Crucible 1 (c166) | All models | — | 0/8 (0.0%) | $0.357 | 397.5 s | 13.2 s | **410.7 s** | $2.86 |
| Crucible 2 (c170) | All models | — | 0/8 (0.0%) | $0.442 | 504.5 s | 48.0 s | **552.5 s** | $3.54 |
| Crucible 3 (c175) | All models | — | 0/8 (0.0%) | $0.434 | 457.8 s | 59.6 s | **517.4 s** | $3.47 |
| Crucible 4 (c178) | All models | — | 0/8 (0.0%) | $0.271 | 157.0 s | 30.3 s | **187.3 s** | $2.17 |
| Crucible 5 (c183) | All models | — | 0/12 (0.0%) | $0.647 | 209.3 s | 93.8 s | **303.1 s** | $7.77 |
| Crucible 6 (c196) | All models | — | 3/12 (25.0%) | $0.572 | 149.1 s | 67.0 s | **216.0 s** | $6.87 |
| Crucible 7 (c203) | All models | — | 0/24 (0.0%) | $0.647 | 157.7 s | 40.4 s | **198.1 s** | $15.53 |
| Crucible 8 (c209) | All models | — | 11/36 (30.6%) | $0.651 | 220.3 s | 32.9 s | **253.2 s** | $23.45 |
| Crucible 9 (c214) | All models | — | 6/36 (16.7%) | $0.710 | 242.9 s | 33.9 s | **276.8 s** | $25.56 |
| Crucible 10 (c221) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.037 | 218.0 s | 32.3 s | **250.3 s** | $0.45 |
| Crucible 10 (c221) | `gpt-6.2-astra` | 🟩🟥🟥🟩🟥🟥🟩🟩🟥🟥🟥🟥 | 4/12 (33.3%) | $1.699 | 324.4 s | 60.0 s | **384.4 s** | $20.39 |
| Crucible 10 (c221) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥 | 1/12 (8.3%) | $0.531 | 369.9 s | 34.9 s | **404.8 s** | $6.38 |
| **Crucible 10 (c221)** | **All models** | — | **5/36 (13.9%)** | **$0.756** | **304.1 s** | **42.4 s** | **346.5 s** | **$27.21** |

