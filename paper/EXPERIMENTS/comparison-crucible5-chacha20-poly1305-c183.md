# Ode Crucible Run 5 Report: `crucible5-chacha20-poly1305-selfload-c183`

## 1. Meta

- **Run ID:** `crucible5-chacha20-poly1305-selfload-c183`
- **Pre-registration:** `paper/EXPERIMENTS/prereg-crucible5-chacha20-poly1305-selfload-c183.md` (Commit `265c9756`)
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible5-chacha20-poly1305-selfload-c183.json`
- **Results:** `paper/EXPERIMENTS/results-crucible5-chacha20-poly1305-selfload-c183.{json,md}`
- **Baseline:** `paper/EXPERIMENTS/results-crucible4-chacha20-poly1305-selfload-c178.json` (`0/8`, `$2.17`)
- **Matrix (12 cells):** `chacha20_poly1305` × 3 models (`openai/gpt-6.2-astra` `effort=medium`, `openai/gpt-6.2-sol` `effort=medium`, `qwen/qwen4-max` `effort=none`) × 2 targets (`x86_64`, `arm64`) × 2 zero-leakage `experience/v3/` arms (`exp_prompt`, `exp_selfload`).
- **Headline outcome:** `12/12` cells completed cleanly in **`8.5 m`** (`526.4 s` wall clock), **`$7.77`** total (`$0.647/task`), **`0/12`** strict passes, **0 API errors**, **0 relay drops**, **0 `odeverify` vs `ode-verify2` parity mismatches**.
- **Reference controls (pre-run & live):** `chacha20_poly1305` passed `odeverify` + `ode-verify2` (`52 functions`) + `NATIVE_PASS 54/54` on both `x86_64` and Apple Silicon `arm64`.
- **Self-load experience behavior:** `gpt-6.2-sol` and `qwen4-max` each loaded `field_notes.md` + `blake3_compress_4way__x86_64.ode` once on every `exp_selfload` cell (`4/4` loads); `gpt-6.2-astra` made `0` extra loads and proceeded straight into coding using `QUICKSTART.md`.

### Per-Model Outcomes (Crucible 5 vs Crucible 1–4)

Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, `$/task`, and API wait + tool = total seconds per task.

| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |
| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Crucible 1 (c166) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.388 | 169.5 s | 26.5 s | **196.0 s** | $1.55 |
| Crucible 1 (c166) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.327 | 625.4 s | 0.0 s | **625.4 s** | $1.31 |
| Crucible 2 (c170) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.502 | 229.6 s | 91.5 s | **321.1 s** | $2.01 |
| Crucible 2 (c170) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.383 | 779.4 s | 4.4 s | **783.8 s** | $1.53 |
| Crucible 3 (c175) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.566 | 260.9 s | 119.2 s | **380.1 s** | $2.26 |
| Crucible 3 (c175) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.302 | 654.7 s | 0.0 s | **654.7 s** | $1.21 |
| Crucible 4 (c178) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.396 | 188.5 s | 41.0 s | **229.5 s** | $1.59 |
| Crucible 4 (c178) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.146 | 125.4 s | 19.7 s | **145.1 s** | $0.59 |
| Crucible 5 (c183) | `gpt-6.2-astra` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $1.318 | 204.7 s | 171.4 s | **376.1 s** | $5.27 |
| Crucible 5 (c183) | `gpt-6.2-sol` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.468 | 275.6 s | 66.2 s | **341.8 s** | $1.87 |
| Crucible 5 (c183) | `qwen4-max` | 🟥🟥🟥🟥 | 0/4 (0.0%) | $0.157 | 147.7 s | 43.8 s | **191.6 s** | $0.63 |
| **Crucible 5 (c183)** | **All models** | — | **0/12 (0.0%)** | **$0.647** | **209.3 s** | **93.8 s** | **303.1 s** | **$7.77** |

### Crucible 5 Cell-by-Cell Outcomes

Each row shows one task attempt in Crucible Run 5 with its verdict, `$/task`, and API wait + tool time.

| Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.256 | 213.0 s | 294.5 s | **507.5 s** |
| `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.163 | 205.8 s | 65.8 s | **271.6 s** |
| `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.352 | 226.4 s | 161.2 s | **387.6 s** |
| `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.500 | 173.6 s | 164.1 s | **337.6 s** |
| `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.493 | 273.3 s | 37.8 s | **311.1 s** |
| `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.403 | 350.7 s | 36.5 s | **387.2 s** |
| `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.595 | 286.5 s | 132.7 s | **419.2 s** |
| `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.380 | 191.8 s | 57.8 s | **249.5 s** |
| `qwen4-max` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.111 | 75.3 s | 82.2 s | **157.4 s** |
| `qwen4-max` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.127 | 128.6 s | 76.1 s | **204.7 s** |
| `qwen4-max` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.263 | 259.9 s | 10.8 s | **270.7 s** |
| `qwen4-max` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.128 | 127.2 s | 6.3 s | **133.5 s** |

## 2. Ode Toolchain Behavior

- **Major breakthrough — `frame-call-read-arg` (Commit `263cf0b1`) worked live on first try:**
  - `std/chacha20.ode` was imported in **`55/60`** rounds (`91.7%`) and the verified Poly1305 helper module in **`52/60`** rounds (`86.7%`).
  - `gpt-6.2-sol` (`x86_64__exp_selfload` R5) chained `seal_block(key, kn, knn, 0)` → `clamp_key(rk, key)` (`callB` → `callB` with local `buf` read arg) → `read_l0(rk)` / `read_l1(rk)` (`symCallPlain` with local `buf` read arg), and both `read_l0(rk)` and `read_l1(rk)` verified cleanly!
  - `gpt-6.2-astra` (`x86_64__exp_selfload` R5) verified **every single stage of RFC 8439 ChaCha20-Poly1305** — keygen, AAD Poly1305 loop, ciphertext Poly1305 loop, length block, `chacha20_block(key, kn, knn, 0)` + `s0/s1/s2`, final tag limbs `f0/f1/f2`, AND the ciphertext output loop `for i in 0..pn` — reaching **line 245 of 257** (`for i in pn..pn + 16`)!
- **Real verifier limitation uncovered & fixed (Step 6/7, Commit `d2c54682`):**
  - `rangeShown` (`Core.lean:7007`, `ProveMain.lean:112`, `verify2-rs/src/expr.rs:2958`) required `Lin.isConst diff` (syntactic constant) instead of `constOf s.facts diff` (linearly constant under `s.facts`). That refused sequential multi-phase `for` loops sharing `writes out[.. i]` (`0..pn` → `pn..pn + 16` → `pn + 16..208`) at the very boundary where Loop 1 exited with `i == pn` — directly blocking `gpt-6.2-astra` at line 245/257 and `gpt-6.2-sol` in `load_aad_block` R3!
  - Generalizing `rangeShown` / `range_shown` to `constOf s.facts diff` / `st.facts.const_of(&diff)` (with full Lean soundness proof via `constOf_sound` in `SoundLoop.lean`) makes `for i in 0..n` → `n..n+8` → `n+8..32` verify `shown` on both verifiers and both ISAs (`test_10_sequential_symbolic_writes_loops_both_isas`) and moves `gpt-6.2-astra`'s R5 solution straight past line 245.
- **Real diagnostic & doc gaps uncovered & fixed (Step 8, Commit `d2c54682`):**
  - **#1 failure in Run 5 (`12/60` rounds across all 3 models):** `stack_budget_exceeded` (`1680 B > 1536 B`) because `docs/QUICKSTART.md` did not state that `std/chacha20.ode::chacha20_block` uses `stack 1024` (vs `cc_ks_byte_fn` `stack 512`) and `std/poly1305.ode::poly1305_mac` uses `stack 1024`. Added exact stack costs to `docs/QUICKSTART.md` (`3,495` words).
  - **`spec_depth_limit` (`3` hits on `gpt-6.2-sol`):** `read_r2(rk)` had a compound `returns spec.u32_le(b, 11) + 4294967296 * (b[15] % 16)` wrapping `b[11]`/`b[15]`, causing `symCallPlain` to eagerly unfold `rk -> key -> cc_ks_byte` past `DEEP = 8`. Wired `_compound_returns_call_hint` into the `definitions opened one inside another, too many deep` hint in `lang/ode_tool.py` so the tool tells cOders immediately to return one bare named `def` call (just like `read_l0`/`read_l1`).
- **Zero verifier soundness/parity bugs:** `odeverify` and `ode-verify2` agreed on 100% of checks across all 60 rounds.

## 3. Ode Language Learnings from the cOders

1. **Sequential output loops are the natural idiom for AEAD / framing:** Both `gpt-6.2-astra` and `gpt-6.2-sol` naturally wrote `for i in 0..pn` → `for i in pn..pn + 16` → `for i in pn + 16..208` with `writes out[.. i] = spec.aead_seal(...)`. Fixing `rangeShown` with `constOf` aligns the verifier with how coders naturally write multi-phase writers, instead of forcing them to document a gotcha.
2. **Compound `returns` on `SVal.seq` readers causes eager unfolding:** `gpt-6.2-sol`'s `read_l0(rk)` and `read_l1(rk)` (single named `def` in `returns`) verified immediately, while `read_r2(rk)` (arithmetic expression in `returns`) tripped `DEEP = 8`. One bare `def` call per helper `returns` keeps symbolic call sites lazy.
3. **Invariant linkage across loops:** On `arm64`, `gpt-6.2-astra` computed `r0, r1, r2` inline from `keyblk[0..16]` without naming `maintains r0 == spec.otk_r_limb(kn, 0)` (etc.) in Loop 1, forcing Loop 2 to try opening `aead_acc_aad` (`an <= 0`). On `x86_64`, extracting `r01`/`rtop` helpers whose `returns` matched `spec.otk_r_limb` solved both Poly1305 loops cleanly.
4. **Failure category tally (60 rounds):** `stack_budget_exceeded: 12`, `compile_or_parse_error: 11`, `arith_need_entail: 11`, `reg_alloc_no_free_reg: 7`, `arith_need_compare: 6`, `other: 3`, `spec_depth_limit: 3`, `place_error: 2`, `unsupported_spec_or_hl: 2`, `spec_need_open: 2`, `prover_fast_fail: 1`.

## 9-Step Crucible Run 5 Checklist

1. **Step 1 (Fresh-context tool bug audit + fix):** Ran `crucible.py audit` (`bugs_gpt62sol`, `bugs_sonnet55`, `$0.1832`) on Commit 182 (`263cf0b1`). Found real MEDIUM DoS bug: `callFrameTouchB` / `call_frame_touch_b` iterated `cnt / 4` words before checking live-frame bounds `sp <= k && k + cnt <= 0`. Fixed in Lean + `SoundCallW`/`SoundTail` + Rust, added `test_08` (stale overwrite) and `test_09` (`2^40` fast rejection), and fault-killed both Lean and Rust guards in Commit 183 (`5f274861`).
2. **Step 2 (Fresh-context Wirth simplicity audit + fix):** Ran `crucible.py audit` (`simplicity_sonnet55`, `simplicity_gpt62sol`, `$0.1384`; total Steps 1–2 `$0.3216`). Deduplicated Rust `find_frame_run`, aligned `same_spec_val` on `SpecVal::Seq` with Lean `sameArgs` (`-11` lines), and added dynamic loop `ct[i]` read (`chain_loop_caller`) in `test_06` (Commit 183 `5f274861`).
3. **Step 3 (Pre-register & run):** Pre-registered in Commit 184 (`265c9756`) with passing `--dry-run` controls on both ISAs. Ran 12 cells (`$7.77`, `8.5 m`, 0 API/relay errors).
4. **Step 4 (Experiment setup/tools bug audit):** Zero harness or relay failures; Apple Silicon `arm64` native relay passed reference `54/54` cleanly.
5. **Step 5 (Experiment setup/tools speedup audit):** Total wall time `8.5 m` for 12 parallel cells (`workers=12`); `qwen4-max` with `effort=none` averaged `147.7 s` API/task (down from `655–779 s` in Runs 1–3).
6. **Step 6 (Ode verifier bug audit + fix):** Zero Lean/Rust parity mismatches across all 60 rounds; generalized `rangeShown` / `range_shown` from `Lin.isConst diff` to `constOf s.facts diff` / `st.facts.const_of(&diff)` with Lean soundness proof and isolated fault kills on both verifiers (Commit 185 `d2c54682`).
7. **Step 7 (Ode compiler/prover/adviser bug audit + fix):** Updated `ProveMain.lean:112` in lockstep with `Core.lean:7007` (`constOf s3.facts diff`), verified `three_phase` on both ISAs (`0.11 s`) and unblocked `gpt-6.2-astra` R5 line 245 (Commit 185 `d2c54682`).
8. **Step 8 (Ode docs & error-message audit + fix):** Added `stack 1024`/`stack 512` budgets to `std/chacha20.ode` and `std/poly1305.ode` in `docs/QUICKSTART.md` (`3,495` words) and wired `_compound_returns_call_hint` into `definitions opened one inside another, too many deep` in `lang/ode_tool.py` (Commit 185 `d2c54682`).
9. **Step 9 (Residual failure RCA):** After fixing `rangeShown`, `gpt-6.2-astra`'s R5 `x86_64` code passed line 245 and only missed stating `maintains f0 == spec.aead_fin_limb(..., 0)` (and `f1`/`f2`) on the tag loop (`pn..pn + 16`); `qwen4-max` still tried to pass variable-length `mac_buf` (`mac_len`) to `poly.poly1305_mac` (`stack_budget_exceeded` + `reg_alloc_no_free_reg`). With `rangeShown`, `QUICKSTART` `stack` docs, and the `read_r2` compound-`returns` hint all landed in Commit 185, Crucible Run 6 is primed for the first strict `chacha20_poly1305` pass.
