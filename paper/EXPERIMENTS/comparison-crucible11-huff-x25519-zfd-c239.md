# Ode Crucible Run 11 — Full 11-Step Report (`crucible11-huff-x25519-zfd-c239`)

- **Date (UTC):** 2026-12-09 03:34 UTC
- **Run ID:** `crucible11-huff-x25519-zfd-c239`
- **Pre-Registration:** `paper/EXPERIMENTS/prereg-crucible11-huff-x25519-zfd-c239.md` (Commit 240 `21eb3a4fe214c19ba1fa06c168a71677e9fa2f74`)
- **Verbatim Results:** `paper/EXPERIMENTS/results-crucible11-huff-x25519-zfd-c239.json` & `.md`
- **Post-Mortem Archive:** `paper/EXPERIMENTS/postmortem-crucible11-huff-x25519-zfd-c239.md` (`POSTMORTEM_GATE_OK`, **53/53 resolved**, 0 open)
- **Baseline:** Crucible 10 (`crucible10-huff-x25519-zfd-c221`, 5/36 strict passes = 13.9%, `$27.21`, 29.0 min)

## Executive Summary & Pre-Registered Hypothesis Verdicts

Crucible 11 ran the exact paired 36-cell matrix (`zstd_huffman_literals`, `x25519`, `zstd_frame_decode` × 3 models × 2 targets × 2 experience arms) after landing Crucible 10's entire learning-loop closure (Commits 229–233), the cold-room rendered-page PDF/Quickstart pass (Commit 236), the `verify2-rs` factoring pass (Commit 238), and Crucible 11's Steps 1–2 fresh-context audit fixes (Commit 239).

| Metric | Crucible 10 (`c221`) | Crucible 11 (`c239`) | Delta | Hypothesis Verdict |
| --- | ---: | ---: | ---: | --- |
| Strict dual-verified + native passes | **5/36 (13.9%)** | **2/36 (5.6%)** | -3 | **H1 & H2 falsified** (`zstd_huffman_literals` 0/12; `x25519` 1/12; `zstd_frame_decode` 1/12) |
| Suite wall-clock time | 29.0 min | **19.1 min** | **-34.1%** | **H3 confirmed** (faster concurrency + zero redundant `advise`) |
| `native_transport_error` stops | 1 | **0** | **-1** | **H3 confirmed** |
| Lean `odeverify` vs Rust `ode-verify2` divergences | 0 | **0** | 0 | **H3 confirmed** (`2/2` dual-verified + `2/2` `NATIVE_PASS`) |
| Suite API spend | `$27.21` | `$27.00` | `-$0.21` | Within `$45.00` pre-registered cap |

Both strict passes came from `openai/gpt-6.2-astra` on round 5 under `exp_prompt`:
- `x25519` (`arm64`): dual-verified (`odeverify` + `ode-verify2`) + `NATIVE_PASS 26/26` on Apple Silicon `MAP_JIT` (`$2.09`).
- `zstd_frame_decode` (`x86_64`): dual-verified (`odeverify` + `ode-verify2`) + `NATIVE_PASS 50/50` on Linux x86-64 (`$1.42`).

Why did pass count drop from 5/36 to 2/36 despite all 6 reference controls passing dual verification + native silicon cleanly? The paired Crucible 10 -> Crucible 11 round-category shift shows three concrete effects rather than a toolchain regression:

| Failure / Round Category | Crucible 10 (`c221`) | Crucible 11 (`c239`) | Delta | Interpretation |
| --- | ---: | ---: | ---: | --- |
| `unsupported_spec_or_hl` | 12 | **0** | **-12** | All Crucible 10 surface/feature blockers stayed closed. |
| `spec_depth_limit` | 1 | **11** | **+10** | Clearing early rejections exposed inline XXH64 `DEEP=8` nesting on `zstd_frame_decode`. |
| `arith_need_entail` | 61 | **68** | **+7** | More cells reached deep round-5 limb/carry obligations. |
| `other` | 11 | **6** | **-5** | Reclassified to 0 remaining after Commit 241/243 literal sync. |
| `concrete_counterexample` | 0 | **4** | **+4** | Real algorithmic bugs caught immediately (missing RFC 7748 clamping, false shift bound). |
| `reg_alloc_no_free_reg` | 18 | **14** | **-4** | Lower register-pressure friction. |
| `output_token_limit_partial` | 3 | **0** | **-3** | Partial truncation artifacts eliminated. |
| `place_error` | 17 | **15** | **-2** | Nested read-only loop `writes` loss fixed in Commit 242. |

Matched `PASS -> FAIL` flips (`Crucible 10 -> Crucible 11`):
- `x25519` (`gpt-6.2-astra`, `arm64`, `exp_selfload`): loaded **0 experience files (`[]`)**, hit a round-4 parse typo and round-5 carry `arith_need_entail` (its matched `exp_prompt` twin passed).
- `x25519` (`gpt-6.2-astra`, `x86_64`, `exp_prompt`): 5 consecutive `arith_need_entail` rounds on 51-bit limb reduction.
- `zstd_frame_decode` (`gpt-6.2-sol`, `x86_64`, `exp_selfload`): cleared Crucible 10's early `unsupported_spec_or_hl` and hit `spec_depth_limit` (`DEEP=8`) on rounds 4 and 5 by proving XXH64 inline instead of factoring lane/stripe helpers.

---

## Layer 1 — Meta: Setup, Spend, Concurrency & Self-Loaded Experience (Steps 1–5)

- **Steps 1–2 (Fresh-Context Bug & Two-Way Wirth 2A/2B Audits, `$0.7919`):** Ran 6 zero-history auditors over `ffa0185c..0249ef3c`. Caught and fixed 3 concrete defects in Commit 239 (`9d9c1c27`, 3/3 causal fault kills): `gen_sem` early release on audit refusal in `run_suite.py`, `dual_ok = (v2_ok is not False)` accepting `None`, full-job-count thread pool sizing, multiline `&`/`|`/`^` continuation in `ode_unified.py`, and spec `>>` documentation sync between `docs/QUICKSTART.md` and `paper/ode.typ`.
- **Step 3 (Pre-Registration & Execution, `$27.00`):** Pre-registered in Commit 240 (`21eb3a4f`) with all 28 BLAKE3-256 digests and 6/6 `--dry-run --no-ref-cache` reference controls passing dual verification + native execution on both Linux x86-64 and Apple Silicon. Executed 36/36 cells in 19.1 min with zero retries and zero post-hoc edits.
- **Step 4 (Harness & Post-Mortem Bugs Fixed in Commit 241 `431ae7cf` + literal sync):**
  1. Rejected prose-only model replies lacking top-level Ode declarations before `pack` (`no_candidate` category, saving `.raw.txt`).
  2. Tightened `full_gate_ok` so `native_status == "skipped"` never passes when a task configures a native harness.
  3. Reclassified all 6 `other` rounds across 4 exact verifier/statement patterns (`spec_fact_form`, `spec_name_scope`, `statement:` under `compile_or_parse_error`) — leaving 0 `other` rounds on replay of saved diagnostics.
  4. Fixed `crucible_postmortem.py` to prefer full saved `.rN.diag.txt` over 600-char JSON previews, unpack `experience_loads[].loaded`, prefer saved monotonic `wall_elapsed_s`, detect `audit_rc`/`verify2_pass` parity mismatches, and mirror `--c-abi` + task entry in `run_ode_repro`.
- **Step 5 (Speedup & `exp_selfload` A/B Analysis):**
  - Wall-clock suite time dropped **34.1%** (`29.0 min -> 19.1 min`) with zero native transport stalls.
  - All 7 slowest cells were `gpt-6.2-sol` API generation (86–94% of cell time; R1–R5 full-history prompts grew to 65k tokens). Compact repair history (`history_mode: latest`) and Haiku lower-effort truncation tuning are queued for the next preset.
  - **`exp_selfload` audit (18 matched pairs):** `exp_selfload` was faster on **12/18** pairs by `api+tool` time (`312.3 s` vs `341.6 s` mean; **13/18** by API-only time), yet scored `0/18` vs `2/18` strict passes. File-load auditing revealed two concrete harness/prompt defects:
    1. **4/18 `exp_selfload` cells loaded ZERO files (`[]`, skipping `field_notes.md` completely)** — including **both exact `gpt-6.2-astra` twins whose `exp_prompt` counterparts passed** (`x25519` `arm64` and `zstd_frame_decode` `x86_64`)!
    2. **6/18 `exp_selfload` cells loaded opposite-ISA examples** (e.g., `gpt-6.2-sol` and `gpt-6.2-astra` loading `__x86_64.ode` examples on `arm64`, and Haiku loading `__arm64.ode` on `x86_64`). Filtering the `exp_selfload` manifest to the cell's active target ISA and requiring/pre-loading `field_notes.md` is a direct, clean next-preset fix.

---

## Layer 2 — Ode Toolchain Behavior: Verifiers, Compiler, Prover & Docs (Steps 6–8)

- **Step 6 (Ode Verifiers — Zero Bugs, Zero Parity Divergences):**
  - Both Lean 4 `odeverify` and standalone Rust `ode-verify2` (shrunk `-130` lines in Commit 238 `0249ef3c`) agreed 100% across all 6 reference controls and both passing candidate bundles (`2/2` `shown`, `2/2` `NATIVE_PASS`). Zero soundness defects were found.
- **Step 7 (Compiler & Prover — Landed in Commit 242 `62e3b10e`):**
  - Fixed `lang/ode_hl.py:_carry_unmodified_writes` so an enclosing loop's active `writes out[.. expr] = rhs` invariant is inherited cleanly across nested read-only inner loops that do not write `out` or mutate the frontier variables (`place_error_c130d978`, zero Meter 1 / Meter 2 cost; dual-ISA positive + negative causal test in `lang/test_writes_carry_and_buf_reuse.py`).
- **Step 8 (Diagnostics & Quickstart — Landed in Commit 242 `62e3b10e`):**
  - Fixed `_returns_below_mismatch_hint` in `lang/ode_tool.py` so return-bound failures direct authors to tighten the bound on the return path or callee rather than widening a fixed entry contract (`arith_need_entail_5bc0dff8`).
  - Added a direct diagnostic hint for `lt or ge is expected` loop/branch guards (`lang/ode_tool.py`).
  - Improved compile errors in `lang/hl_alloc.py` (suggest `stack var name: u64 := ...`), `lang/hl_inline.py` (show `name: u64` for missing `: type`), and `lang/ode_unified.py` (clarify `stack` is inferred unless explicit).
  - Updated `docs/QUICKSTART.md` (`3,485` words <= 3,500) and recompiled `paper/quickstart.pdf` (5 pages, `paper/test_paper.py` 11/11 PASS) with clearer grouped-stack, `select`-call, return-bound, and contracted-`fn` guidance.

---

## Layer 3 — Ode Language Learnings & Step 9 Residual Failure RCA

After landing Steps 4–8 fixes (`431ae7cf` and `62e3b10e`), two concrete residual language/verifier opportunities remain (both captured as written proposals before touching `Core.lean`):

1. **Prefix Range Plus Bounded Explicit Tail (`paper/PROPOSALS/prefix-plus-tail-ensures.md`):** Sol's `zstd_huffman_literals` R5 certified `[0, 255)` with `writes out[.. i]` and wrote byte `255` after the loop, failing `255 >= 256` because `symEnsureRange` does not compose a range frontier with a small explicit tail in `s.wrote`. Proposes composing `range_sound` with `filledBytes_sound` for constant tails `1..64` (Meter 1: 0; Meter 2: ~25 lines each in Lean and Rust).
2. **Checked Return-Projection Bounds & Fixed-Layout Proof Reuse (`paper/PROPOSALS/packed-return-projection-bound.md`):** Both passing candidates repeated full traversals (`x25519`: 32 ladder + 16 inversion calls; `zstd_frame_decode`: separate payload/checksum passes) and Astra `arm64` R5 lost the `n <= 256` bound across a bit-packed return (`arith_need_entail_5bc0dff8`). Proposes piloting fixed-size local buffer contracts first (Meter 1/2: 0), then adding an optional checked scalar return-projection bound only if needed.
3. **Model limitations (`30/53` dispositions):** Remaining failures were genuine source bugs caught by concrete counterexamples (`x25519` missing RFC 7748 clamping, `zstd_huffman_literals` false shift postcondition), omitted loop invariants (`maintains`), monolithic `DEEP=8` XXH64 nesting without lane helpers, or Haiku exhausting 32k reasoning tokens without emitting code.

---

## Step 10 — Learning-Closure Gate (`POSTMORTEM_GATE_OK`, 53/53 Resolved)

### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)
| ID | Category | Count (Final) | Status | Ref / Note |
| --- | --- | ---: | --- | --- |
| `cluster:arith_need_entail_ec3721c9` | `arith_need_entail` | 3 (2) | `model_limit` | Two distinct model proof gaps merged by variable normalization: Huffman rank_table repeated count/prefix sums instead of |
| `cluster:spec_depth_limit_b4753884` | `spec_depth_limit` | 9 (1) | `model_limit` | Candidate opened nested XXH64 stripe/final definitions past DEEP=8 instead of factoring contracted lane/stripe/hash help |
| `cluster:output_token_limit_12148469` | `output_token_limit` | 5 (1) | `fixed` | `431ae7cf` — Truncation retry prompt updated to recommend small contracted `fn` helpers instead of `inline fn`/`unroll` expansion; Ha |
| `cluster:arith_need_entail_1d1263a8` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate helper allowed `nw = 0` while needing `nw <= 0` on a path lacking a guard; source proof gap (reference verifie |
| `cluster:arith_need_entail_457ce54a` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate x25519 51-bit limb arithmetic lacked intermediate carry/bound decomposition; passing Astra arm64 and reference |
| `cluster:arith_need_entail_463fc73e` | `arith_need_entail` | 2 (1) | `proposal` | `paper/PROPOSALS/prefix-plus-tail-ensures.md` — Loop certified [0,255) prefix with explicit byte 255 store after loop; proposed prefix-plus-bounded-tail check in symEns |
| `cluster:arith_need_entail_5bc0dff8` | `arith_need_entail` | 2 (1) | `proposal` | `paper/PROPOSALS/packed-return-projection-bound.md` — Helper returned packed scalar giving only coarse n < 512 bound against entry below 258; fixed misleading widen-contract  |
| `cluster:arith_need_entail_99310c28` | `arith_need_entail` | 2 (1) | `model_limit` | Candidate helper missing 0/1 flag bound in loop maintains; source invariant omission. |
| `cluster:compile_or_parse_error_8c44ff5d` | `compile_or_parse_error` | 2 (1) | `fixed` | `62e3b10e` — Candidate listed `rsz` in grouped `stack(...)` without declaring it; improved hl_alloc diagnostic to point to `stack var |
| `cluster:place_error_c130d978` | `place_error` | 2 (1) | `fixed` | `62e3b10e` — Outer `writes out[.. expr]` frontier lost across read-only inner counting loop; fixed `ode_hl.py:_carry_unmodified_write |
| `cluster:arith_need_compare_1cfaf3b6` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate accumulated 550 linear facts without decomposing helper contract; comparison facts lost across monolithic cont |
| `cluster:arith_need_compare_9ec94291` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate wrapped `blks_pack` and length projection in one helper, losing block-kind relation to zero; returning `blks_p |
| `cluster:arith_need_compare_b81494f9` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate proved a local `rankbyte` wrapper instead of `zhl_rs_lo`/`zhl_rs_hi` directly; direct helper contracts dischar |
| `cluster:arith_need_compare_fe817816` | `arith_need_compare` | 1 (1) | `model_limit` | Candidate omitted loop/branch comparison guard needed by spec; source proof omission. |
| `cluster:arith_need_entail_0b34de01` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate `while p + 3 <= n` lacked `p <= n` bound preventing exact `+ 3` overflow check; source loop invariant omission |
| `cluster:arith_need_entail_104b111d` | `arith_need_entail` | 1 (1) | `fixed` | `431ae7cf` — Truncated 600-char JSON preview clipped the goal; fixed `crucible_postmortem.py` to prefer full saved `.rN.diag.txt` for |
| `cluster:arith_need_entail_1ba57be0` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate missing input-length bound `tp + v0 + 1 >= sn` on early-return path; source proof omission. |
| `cluster:arith_need_entail_93060ad9` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate x25519 mod-p reduction omitted intermediate `19 * carry` range fact; passing Astra arm64 and reference verify  |
| `cluster:arith_need_entail_a1715659` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate x25519 ladder step omitted carry-reduction invariant for `+ 19` term; source proof gap. |
| `cluster:arith_need_entail_c02c91b8` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate shifted/indexed without proving bound `>= 16` on 0..31 local; source invariant omission. |
| `cluster:arith_need_entail_c4bc533b` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate buffer read lacked `sn >= off + 3` guard before access; source bounds check omission. |
| `cluster:arith_need_entail_ffc22083` | `arith_need_entail` | 1 (1) | `model_limit` | Candidate returned non-zero count on empty-input branch; source bug. |
| `cluster:compile_or_parse_error_21ab3fe6` | `compile_or_parse_error` | 1 (1) | `fixed` | `431ae7cf` — Haiku expanded `fe_mul` past 8,192 inline statements; updated truncation advice and QUICKSTART to direct repeated branch |
| `cluster:compile_or_parse_error_2ba79367` | `compile_or_parse_error` | 1 (1) | `fixed` | `62e3b10e` — Candidate called `pl_byte` inside eager `select`; added explicit no-calls-inside-select rule to QUICKSTART (compiler dia |
| `cluster:compile_or_parse_error_96de8d7c` | `compile_or_parse_error` | 1 (1) | `fixed` | `62e3b10e` — Candidate omitted postcondition on helper `fn wfull`; updated missing-contract message in `ode_unified.py` to stop imply |
| `cluster:compile_or_parse_error_bddc9e08` | `compile_or_parse_error` | 1 (1) | `fixed` | `62e3b10e` — Candidate wrote `inline fn` parameter missing `: type` `w`; improved `hl_inline.py` error to show `w: u64` directly and  |
| `cluster:compile_or_parse_error_c659c979` | `compile_or_parse_error` | 1 (1) | `fixed` | `431ae7cf` — Haiku emitted pure Markdown prose declining to submit code; fixed `run_suite.py` to reject prose replies before `pack` a |
| `cluster:concrete_counterexample_a4492c5e` | `concrete_counterexample` | 1 (1) | `model_limit` | Candidate `shl_pk` falsely promised `x * 2048` for all `k` (returns `x` at `k = 0`) and `zfill` wrote without writable c |
| `cluster:concrete_counterexample_bb4dadc0` | `concrete_counterexample` | 1 (1) | `model_limit` | Candidate x25519 `bit_at` read raw bytes without RFC 7748 clamping at bit 254; genuine bug caught by concrete counterexa |
| `cluster:place_error_bb6cc26e` | `place_error` | 1 (1) | `model_limit` | Candidate `zero_fill` loop omitted `writes out[.. i] = ...` invariant altogether; source omission. |
| `cluster:reg_alloc_no_free_reg_562eabfc` | `reg_alloc_no_free_reg` | 1 (1) | `model_limit` | Real call-live register pressure across 4 byte lookups on x86_64; compiler already tested and suggested exact `stack(x86 |
| `cluster:spec_depth_limit_0f350515` | `spec_depth_limit` | 1 (1) | `fixed` | `431ae7cf` — Clipped JSON preview split depth cluster into `refused: definitions opened one`; fixed `crucible_postmortem.py` to read  |
| `cluster:spec_depth_limit_b80f37a6` | `spec_depth_limit` | 1 (1) | `fixed` | `431ae7cf` — Clipped JSON preview split depth cluster into `refused: de`; fixed `crucible_postmortem.py` to read full `.diag.txt` (un |
| `cluster:arith_need_entail_dcd6530b` | `arith_need_entail` | 6 (0) | `model_limit` | Intermediate round overflow bound `18*v0 <= 2^64-1` in x25519 limb reduction; model resolved in later round on passing a |
| `cluster:arith_need_entail_aff55f56` | `arith_need_entail` | 5 (0) | `model_limit` | Intermediate round arithmetic equality gap in x25519/Huffman helper; source invariant omission. |
| `cluster:arith_need_compare_7e2c95cc` | `arith_need_compare` | 3 (0) | `model_limit` | Intermediate round missing comparison fact in 88-inequality context; source branch guard omission. |
| `cluster:arith_need_entail_043465df` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate round missing `sn >= 8` header-size guard before 8-byte read; source bounds omission. |
| `cluster:arith_need_entail_d7adf2bb` | `arith_need_entail` | 3 (0) | `model_limit` | Intermediate round missing `2*v0 + v1 <= 2^64-1` bound before exact addition; source invariant omission. |
| `cluster:other_4aaa96c7` | `other` | 3 (0) | `fixed` | `431ae7cf` — Candidate used inequality on `spec.def` call in `join maintains`; added exact `spec_fact_form` classifier in `run_suite. |
| `cluster:arith_need_compare_b7c5a723` | `arith_need_compare` | 2 (0) | `model_limit` | Intermediate round missing comparison guard in 89-inequality context; source invariant omission. |
| `cluster:arith_need_entail_a81a8653` | `arith_need_entail` | 2 (0) | `model_limit` | Intermediate round missing `v0 >= v1` subtraction guard; source invariant omission. |
| `cluster:place_error_84632a61` | `place_error` | 2 (0) | `model_limit` | Intermediate round loop omitted `writes` invariant on `out`; source omission. |
| `cluster:place_error_c578f4af` | `place_error` | 2 (0) | `fixed` | `62e3b10e` — Intermediate round nested loop lost `writes` frontier on `dst`; fixed outer `writes` inheritance across read-only inner  |
| `cluster:place_error_c7e88c1b` | `place_error` | 2 (0) | `model_limit` | Intermediate round loop omitted `writes` invariant on `dst`; source omission. |
| `cluster:reg_alloc_no_free_reg_848be748` | `reg_alloc_no_free_reg` | 2 (0) | `model_limit` | Intermediate round exceeded 10 call-preserved arm64 scalar regs; compiler tested and suggested explicit `stack(arm64)` p |
| `cluster:other_7cb813c5` | `other` | 1 (0) | `fixed` | `431ae7cf` — Candidate declared variable-length writable `dst: n bytes`; classified `statement:` rejections under `compile_or_parse_e |
| `cluster:other_92733612` | `other` | 1 (0) | `fixed` | `431ae7cf` — Candidate wrote `maintains true`; classified `a fact that is no comparison` under `spec_fact_form` in `run_suite.py`. |
| `cluster:other_a51888a0` | `other` | 1 (0) | `fixed` | `431ae7cf` — Candidate referenced out-of-scope parameter `scalar` in spec; classified `stands for nothing here` under `spec_name_scop |
| `straggler:x25519__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 545.6s API generation (86% of cell wall time) across 5 full-history rounds (`prompt` grew to 65k tokens); evaluate `hist |
| `straggler:x25519__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 553.3s API generation (92% of cell wall time) across 5 full-history rounds; evaluate `history_mode: latest` in next pres |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 496.3s API generation (91% of cell wall time) on Sol across 5 rounds; evaluate compact repair history + balanced wave la |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__arm64__exp_selfload` | `meta_speedup` | 5 (0) | `deferred` | 489.5s API generation (91% of cell wall time) on Sol across 5 rounds + 2 LOAD turns; evaluate single batched LOAD + comp |
| `straggler:zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt` | `meta_speedup` | 5 (0) | `deferred` | 497.2s API generation (94% of cell wall time) on Sol R1-R5 (R1 alone 159s API / 0.19s pack); evaluate compact history +  |

---

## Step 11 — Automated 2D Models × Tasks Scoreboard (Crucibles 1–11)

## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)

Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).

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
| Crucible 11 (c239) | `x25519` | 🟥🟥🟥🟥 ($0.034 · 195.8s api · 23.7s ode) | 🟩🟥🟥🟥 ($1.839 · 205.8s api · 166.0s ode) | 🟥🟥🟥🟥 ($0.610 · 489.4s api · 65.3s ode) | — | **1/12** ($0.828 · 297.0s api · 85.0s ode) |
| Crucible 11 (c239) | `zstd_frame_decode` | 🟥🟥🟥🟥 ($0.045 · 265.3s api · 7.4s ode) | 🟥🟥🟩🟥 ($1.349 · 166.7s api · 31.2s ode) | 🟥🟥🟥🟥 ($0.453 · 249.2s api · 25.7s ode) | — | **1/12** ($0.616 · 227.1s api · 21.4s ode) |
| Crucible 11 (c239) | `zstd_huffman_literals` | 🟥🟥🟥🟥 ($0.045 · 268.2s api · 11.7s ode) | 🟥🟥🟥🟥 ($1.792 · 205.6s api · 54.4s ode) | 🟥🟥🟥🟥 ($0.582 · 469.7s api · 41.3s ode) | — | **0/12** ($0.807 · 314.5s api · 35.8s ode) |
| **All Crucibles** | **All tasks** | **0/24** ($0.039 · 230.6s api · 23.3s ode; tot $0.95) | **20/64** ($1.475 · 227.9s api · 68.4s ode; tot $94.41) | **7/80** ($0.490 · 291.5s api · 49.8s ode; tot $39.23) | **0/56** ($0.194 · 258.2s api · 14.8s ode; tot $10.84) | **27/224** ($0.649; tot $145.42) |

## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)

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
| Crucible 10 (c221) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.037 | 218.0 s | 32.3 s | **250.3 s** | $0.45 |
| Crucible 10 (c221) | `gpt-6.2-astra` | 🟩🟥🟥🟩🟥🟥🟩🟩🟥🟥🟥🟥 | 4/12 (33.3%) | $1.699 | 324.4 s | 60.0 s | **384.4 s** | $20.39 |
| Crucible 10 (c221) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟩🟥 | 1/12 (8.3%) | $0.531 | 369.9 s | 34.9 s | **404.8 s** | $6.38 |
| **Crucible 10 (c221)** | **All models** | — | **5/36 (13.9%)** | **$0.756** | **304.1 s** | **42.4 s** | **346.5 s** | **$27.21** |
| Crucible 11 (c239) | `claude-haiku-5.5` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.041 | 243.1 s | 14.3 s | **257.4 s** | $0.50 |
| Crucible 11 (c239) | `gpt-6.2-astra` | 🟩🟥🟥🟥🟥🟥🟥🟩🟥🟥🟥🟥 | 2/12 (16.7%) | $1.660 | 192.7 s | 83.9 s | **276.5 s** | $19.92 |
| Crucible 11 (c239) | `gpt-6.2-sol` | 🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥🟥 | 0/12 (0.0%) | $0.548 | 402.8 s | 44.1 s | **446.9 s** | $6.58 |
| **Crucible 11 (c239)** | **All models** | — | **2/36 (5.6%)** | **$0.750** | **279.5 s** | **47.4 s** | **326.9 s** | **$27.00** |

### Crucible 11 (c239) — Cell-by-Cell Outcomes

Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.

| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |
| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.018 | 79.0 s | 62.0 s | **141.0 s** |
| `x25519` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.049 | 288.2 s | 5.8 s | **293.9 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.051 | 326.7 s | 3.0 s | **329.7 s** |
| `x25519` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.018 | 89.2 s | 23.9 s | **113.2 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟩 PASS | $2.093 | 220.8 s | 151.7 s | **372.5 s** |
| `x25519` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.583 | 166.1 s | 213.8 s | **379.9 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.850 | 216.2 s | 173.3 s | **389.5 s** |
| `x25519` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.831 | 220.0 s | 125.3 s | **345.3 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.662 | 545.6 s | 89.2 s | **634.9 s** |
| `x25519` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.511 | 403.7 s | 61.2 s | **464.9 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.683 | 553.3 s | 48.6 s | **601.9 s** |
| `x25519` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.583 | 455.0 s | 62.2 s | **517.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.038 | 266.2 s | 0.0 s | **266.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.044 | 225.5 s | 9.6 s | **235.2 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.054 | 324.9 s | 11.2 s | **336.0 s** |
| `zstd_frame_decode` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.045 | 244.8 s | 8.7 s | **253.5 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $1.332 | 170.2 s | 30.5 s | **200.6 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.367 | 177.9 s | 38.0 s | **215.9 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟩 PASS | $1.424 | 167.1 s | 32.1 s | **199.2 s** |
| `zstd_frame_decode` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.274 | 151.8 s | 24.2 s | **176.0 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.470 | 251.1 s | 30.5 s | **281.6 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.384 | 195.1 s | 31.7 s | **226.8 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.538 | 280.4 s | 20.0 s | **300.4 s** |
| `zstd_frame_decode` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.418 | 270.0 s | 20.6 s | **290.6 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.038 | 204.0 s | 14.4 s | **218.4 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.051 | 316.3 s | 10.9 s | **327.2 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.044 | 270.9 s | 10.1 s | **281.0 s** |
| `zstd_huffman_literals` | `claude-haiku-5.5` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.047 | 281.8 s | 11.4 s | **293.2 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_prompt` | 🟥 FAIL | $2.010 | 257.4 s | 52.1 s | **309.5 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `arm64` | `exp_selfload` | 🟥 FAIL | $1.809 | 230.8 s | 61.6 s | **292.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_prompt` | 🟥 FAIL | $1.738 | 171.4 s | 38.4 s | **209.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-astra` | `x86_64` | `exp_selfload` | 🟥 FAIL | $1.613 | 162.6 s | 65.3 s | **228.0 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_prompt` | 🟥 FAIL | $0.608 | 496.3 s | 51.2 s | **547.4 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `arm64` | `exp_selfload` | 🟥 FAIL | $0.592 | 489.5 s | 49.3 s | **538.8 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_prompt` | 🟥 FAIL | $0.614 | 497.2 s | 31.4 s | **528.6 s** |
| `zstd_huffman_literals` | `gpt-6.2-sol` | `x86_64` | `exp_selfload` | 🟥 FAIL | $0.515 | 395.8 s | 33.5 s | **429.2 s** |

---

## Cumulative Budget Accounting (2026-12-09 03:34 UTC)

- **Standing Experiment Budget:** `$823.46 / $1,600.00` spent (`$776.54` remaining; Crucible 11 live spend = `$27.00`).
- **Standing Fresh-Context Audit Budget:** `$61.33 / $100.00` spent (`$38.67` remaining; Crucible 11 Steps 1–2 = `$0.7919`, Crucible 11 4-agent post-mortem = `$2.6560`).
- **Recommended Next Crucible Target:** Run a balanced compact-history (`history_mode: latest`) pilot testing `zstd_huffman_literals`, `x25519`, and `zstd_frame_decode` after piloting Option A fixed-layout buffer reuse (and optionally landing `prefix-plus-tail-ensures.md`), keeping `gpt-6.2-astra` and `gpt-6.2-sol` and adjusting Haiku's effort setting so reasoning does not exhaust 32k tokens before emitting code.
