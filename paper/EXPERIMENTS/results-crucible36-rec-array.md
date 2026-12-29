# Crucible 36 Results — `[N]Record` SoA vs. AoS vs. Parallel Arrays

- **Pre-registration:** [prereg-crucible36-rec-array.md](prereg-crucible36-rec-array.md)
- **Seed:** `crucible36-rec-array-20261229`
- **Total cells:** `60` (`5` models × `4` tasks × `3` arms)
- **Total passes:** `60/60` (`100.0%`)
- **Total API spend:** `$2.74` | **Wall time:** `47.9s`

## 1. Per-Arm Summary (20 Matched `(Task, Model)` Cells per Arm)

Each row aggregates all 20 cells of one arm (`parallel`, `soa`, `aos`): strict dual-verified pass rate (exact pinned CID + 32-vector native execution), passing cells that materialized the arm's multi-field table (`table_used`), total failed turns, mean rounds on passing cells, mean code/proof bytes on passing cells, API cost, and total tool time.

| Arm | Strict Pass | `table_used` (of pass) | Failed Turns | Mean Pass Rounds | Mean Pass Code / Proof | API Spend | API s / Tool s |
|---|---|---|---|---|---|---|---|
| `parallel` | **20/20** (100.0%) | 20/20 | 7 | 1.35 | 282 B / 5051 B | $0.97 | 422.3s / 5.0s |
| `soa` | **20/20** (100.0%) | 20/20 | 8 | 1.40 | 274 B / 5010 B | $0.90 | 410.2s / 5.5s |
| `aos` | **20/20** (100.0%) | 20/20 | 4 | 1.20 | 319 B / 5696 B | $0.88 | 383.5s / 5.7s |

## 2. Paired Contrasts (20 Matched `(Task, Model)` Pairs Each)

Each row compares two arms across the same 20 `(task, model)` pairs, counting both-pass, A-only, B-only, both-fail, exact two-sided McNemar *p*, and net failed-turn delta.

| Contrast (`A` vs `B`) | Both Pass | `A` Only | `B` Only | Both Fail | Net (`B - A`) | McNemar *p* | Failed Turns (`A` vs `B`) |
|---|---|---|---|---|---|---|---|
| `parallel` vs `soa` | 20 | 0 | 0 | 0 | +0 | 1.000 | 7 vs 8 (+1) |
| `soa` vs `aos` | 20 | 0 | 0 | 0 | +0 | 1.000 | 8 vs 4 (-4) |
| `parallel` vs `aos` | 20 | 0 | 0 | 0 | +0 | 1.000 | 7 vs 4 (-3) |

## 3. 2D `(Task × Model)` Matrices by Arm

Each cell shows pass/fail (`🟩` pass / `🟥` fail), rounds used, whether the arm's multi-field table was materialized (`T` = yes, `B` = bypassed), API cost, and API/tool seconds.

### Arm `parallel`

| Task | `gpt-6.2-astra` | `claude-fable-5.2` | `gemini-helium` | `muse-glimmer-1.5` | `claude-haiku-5.5` | Pass |
|---|---|---|---|---|---|---|
| `tri_prefix` | 🟩 r1 T $0.04 9s/0.3s | 🟩 r1 T $0.09 17s/0.2s | 🟩 r1 T $0.03 22s/0.2s | 🟩 r1 T $0.00 11s/0.2s | 🟩 r1 T $0.00 8s/0.3s | 5/5 |
| `fse_table` | 🟩 r1 T $0.05 11s/0.4s | 🟩 r1 T $0.13 25s/0.3s | 🟩 r1 T $0.06 45s/0.3s | 🟩 r1 T $0.00 6s/0.3s | 🟩 r1 T $0.00 12s/0.4s | 5/5 |
| `zstd_ranks` | 🟩 r2 T $0.07 20s/0.3s | 🟩 r1 T $0.15 29s/0.2s | 🟩 r3 T $0.16 113s/0.2s | 🟩 r4 T $0.01 12s/0.3s | 🟩 r1 T $0.00 12s/0.2s | 5/5 |
| `prefix_pairs` | 🟩 r1 T $0.03 7s/0.1s | 🟩 r1 T $0.08 15s/0.1s | 🟩 r1 T $0.05 36s/0.2s | 🟩 r2 T $0.00 4s/0.3s | 🟩 r1 T $0.00 8s/0.2s | 5/5 |

### Arm `soa`

| Task | `gpt-6.2-astra` | `claude-fable-5.2` | `gemini-helium` | `muse-glimmer-1.5` | `claude-haiku-5.5` | Pass |
|---|---|---|---|---|---|---|
| `tri_prefix` | 🟩 r1 T $0.04 9s/0.2s | 🟩 r1 T $0.10 19s/0.2s | 🟩 r1 T $0.04 29s/0.2s | 🟩 r1 T $0.00 9s/0.3s | 🟩 r1 T $0.00 11s/0.4s | 5/5 |
| `fse_table` | 🟩 r1 T $0.05 10s/0.6s | 🟩 r1 T $0.11 21s/0.3s | 🟩 r1 T $0.06 41s/0.3s | 🟩 r1 T $0.00 4s/0.3s | 🟩 r1 T $0.00 15s/0.3s | 5/5 |
| `zstd_ranks` | 🟩 r2 T $0.08 20s/0.3s | 🟩 r1 T $0.14 25s/0.3s | 🟩 r2 T $0.08 59s/0.2s | 🟩 r4 T $0.01 16s/0.3s | 🟩 r4 T $0.01 47s/0.6s | 5/5 |
| `prefix_pairs` | 🟩 r1 T $0.03 7s/0.1s | 🟩 r1 T $0.09 19s/0.2s | 🟩 r1 T $0.05 35s/0.1s | 🟩 r1 T $0.00 5s/0.2s | 🟩 r1 T $0.00 8s/0.1s | 5/5 |

### Arm `aos`

| Task | `gpt-6.2-astra` | `claude-fable-5.2` | `gemini-helium` | `muse-glimmer-1.5` | `claude-haiku-5.5` | Pass |
|---|---|---|---|---|---|---|
| `tri_prefix` | 🟩 r1 T $0.04 9s/0.2s | 🟩 r1 T $0.09 17s/0.3s | 🟩 r1 T $0.04 30s/0.2s | 🟩 r1 T $0.00 5s/0.3s | 🟩 r1 T $0.00 10s/0.2s | 5/5 |
| `fse_table` | 🟩 r1 T $0.05 10s/0.3s | 🟩 r1 T $0.13 25s/0.3s | 🟩 r2 T $0.11 79s/0.3s | 🟩 r2 T $0.01 12s/0.9s | 🟩 r1 T $0.00 12s/0.3s | 5/5 |
| `zstd_ranks` | 🟩 r2 T $0.08 20s/0.3s | 🟩 r1 T $0.11 20s/0.3s | 🟩 r1 T $0.05 35s/0.2s | 🟩 r2 T $0.01 8s/0.4s | 🟩 r1 T $0.00 11s/0.3s | 5/5 |
| `prefix_pairs` | 🟩 r1 T $0.03 7s/0.2s | 🟩 r1 T $0.09 16s/0.2s | 🟩 r1 T $0.03 22s/0.2s | 🟩 r1 T $0.01 25s/0.2s | 🟩 r1 T $0.00 10s/0.2s | 5/5 |

## 4. Failing-Round Error Breakdown by Arm

Each cell counts total failing rounds (across all 20 cells of that arm) classified by diagnostic category.

| Category | `parallel` | `soa` | `aos` | Total |
|---|---|---|---|---|
| `proof_error` | 4 | 4 | 1 | 9 |
| `lower_or_ir_error` | 1 | 2 | 2 | 5 |
| `other_error` | 1 | 2 | 0 | 3 |
| `no_code_block` | 1 | 0 | 1 | 2 |

## 5. Per-Model Scoreboard Across Arms

Each row reports a model's pass count per arm (`parallel` / `soa` / `aos`), total passes out of 12, mean cost per task, and mean API/tool seconds per task.

| Model | `parallel` | `soa` | `aos` | Total | $/task | API s / task | Tool s / task |
|---|---|---|---|---|---|---|---|
| `openai/gpt-6.2-astra` | 4/4 | 4/4 | 4/4 | **12/12** | $0.049 | 11.6s | 0.27s |
| `anthropic/claude-fable-5.2` | 4/4 | 4/4 | 4/4 | **12/12** | $0.108 | 20.7s | 0.24s |
| `google/gemini-helium` | 4/4 | 4/4 | 4/4 | **12/12** | $0.063 | 45.7s | 0.23s |
| `meta/muse-glimmer-1.5` | 4/4 | 4/4 | 4/4 | **12/12** | $0.006 | 9.6s | 0.32s |
| `anthropic/claude-haiku-5.5` | 4/4 | 4/4 | 4/4 | **12/12** | $0.002 | 13.8s | 0.29s |

## 6. Empirical Synthesis, Transcript RCA & Decision Rule Verdict

### Pre-Registered Decision Rule: **Keep explicit parallel arrays only**

Neither `[N]Record` arm met the pre-registered bar (`>= +3` net paired passes out of 20 pairs or a genuine `>= 20%` reduction in layout-attributable failed turns):

- **Surface syntax (`parallel` vs. `soa`, fixed memory layout):** Exact tie on strict pass rate (`20/20` vs. `20/20`, McNemar *p* = `1.000`, `20/20` `table_used` on both) and slightly **more** failed turns on `soa` (`8` vs. `7`, `+1`). Code size is identical (`282 B` vs. `274 B` mean across passing submissions; byte-for-byte identical on all 4 references). Grouping fields into `[N]Record` delivered zero ergonomic advantage over explicit parallel arrays.
- **Memory layout (`soa` vs. `aos`, fixed `[N]Record` syntax):** Exact tie on strict pass rate (`20/20` vs. `20/20`, McNemar *p* = `1.000`), while `aos` paid **+13.1% larger mean code** (`282 B` -> `319 B`, up to `+23.0%` on mixed-width `fse_table`: `379 B` -> `466 B`) and **+12.8% larger mean proofs** (`5,051 B` -> `5,696 B`, up to `+19.5%` on `fse_table`: `5,569 B` -> `6,654 B`). The `−3` failed-turn gap (`7` vs. `4`) came from models writing `prefix_sum(h, i)` on the single `[8]u8` histogram `h` in `zstd_ranks` rather than from `[N]Record` itself.
- **Two structural limitations surfaced before live calls (not paid by parallel arrays):**
  1. In-place data-dependent multi-field updates (`tab[idx].a := ...; tab[idx].b := ...`) verify against independent per-field recursive specs (`run_cnt`, `run_sum`) under parallel arrays, whereas contiguous AoS forces the specification itself to mirror the interleaved AoS stride.
  2. Splitting a recursive `u16` (`cum_u16`) across two bytes inside a heterogeneous byte-packed AoS comprehension causes the prover to unfold the recursion rather than keeping the value held, whereas explicit `[N]u16` stores each element whole and verifies directly.

### Transcript RCA & Actionable Learning Landed (Steps 4–10)

Inspecting all 19 failing rounds across the 60 cells (100% coverage):

| Root Cause | Rounds | Share | Action Taken |
|---|---|---|---|
| Sibling whole-array invariant reference (`h == hist_n(lens, 16), acc == prefix_sum(h, i)`) | 8 | 42.1% | **Fixed in `lang/ode2_lower.py`:** `_lower_loop_clauses_ir` now substitutes sibling whole-array definitions `h == rhs` into sibling scalar and array-RHS invariants (causal dual-ISA test `test_sibling_whole_array_invariant_substitution` in `lang/test_ode2.py`). |
| Model invariant/initialization bug (missing zero-init or wrong loop-head invariant) | 4 | 21.1% | Self-corrected on next round; all 4 passed. |
| Model Ode syntax/type slip (`spec fn` call in code, aggregate array init, missing closing `}`) | 4 | 21.1% | Self-corrected on next round; all 4 passed. |
| Missing Markdown code fence (`google/gemini-helium`) | 2 | 10.5% | Self-corrected on next round; both passed. |
| Register pressure (`var cnt: u64` on `zstd_ranks` x86-64, `muse-glimmer-1.5`) | 1 | 5.3% | Self-corrected on next round (`let` reuse); passed. |
| Harness catch (`PackProofError` subclasses `SystemExit`, missed by `except Exception`) | 0 (1 abort at 53/60, cleanly resumed) | — | **Fixed in `run_c36.py`:** explicit `except ode_audit.PackProofError` with `format_diagnostic()` plus `--resume`. |

**Recommendation:** Keep Ode 2.0's explicit parallel-array rule (`5f899711`) and do not add `[N]Record` lowering to `lang/`. Keep the experiment harness isolated under `paper/EXPERIMENTS/c36_rec_array/` and retain the sibling whole-array invariant substitution fix landed in `lang/ode2_lower.py`.
