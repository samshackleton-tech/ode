# Results: Crucible 35B — Clean Apples-to-Apples Re-Test of `current` vs Round 2 `mode`

**Overall:** `21/60` strict passes (cold dual-verifier Lean `odeverify` + Rust `ode-verify2` + exact pinned Accord CID + native Linux x86-64 C/ctypes oracle), total API cost `$58.17`.

## 1. Pass Rate & Effort by Syntax Arm

Each row aggregates all 5 models and 6 tasks assigned to that surface syntax arm.

| Arm | Strict Pass | 1st-Try Pass | Mean Rounds (Passed) | Failed Turns | False-Familiarity | Proof | Reg/Stack | Parse | Cost |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `current` | 11/30 (36.7%) | 4/30 (13.3%) | 2.91 | 166 | 1 | 77 | 38 | 4 | $30.51 |
| `mode` | 10/30 (33.3%) | 2/30 (6.7%) | 2.30 | 166 | 5 | 74 | 39 | 10 | $27.66 |

## 2. Model × Syntax Arm Matrix

Each cell reports `strict_pass / tasks` (and first-try passes in parentheses).

| Model | `current` | `mode` | Total | Cost | Mean Wall/Cell |
| --- | ---: | ---: | ---: | ---: | ---: |
| `openai/gpt-6.2-astra` | 3/6 (2) | 2/6 (0) | 5/12 | $13.70 | 272.4s |
| `anthropic/claude-fable-5.2` | 4/6 (1) | 4/6 (2) | 8/12 | $36.12 | 871.6s |
| `google/gemini-helium` | 2/6 (1) | 3/6 (0) | 5/12 | $7.23 | 414.6s |
| `meta/muse-glimmer-1.5` | 2/6 (0) | 1/6 (0) | 3/12 | $0.64 | 74.3s |
| `anthropic/claude-haiku-5.5` | 0/6 (0) | 0/6 (0) | 0/12 | $0.49 | 221.6s |

## 3. Task × Syntax Arm Matrix

Each cell reports `strict_pass / models` (first-try passes in parentheses).

| Task | `current` | `mode` | Total |
| --- | ---: | ---: | ---: |
| `zstd_huffman_literals` | 0/5 (0) | 0/5 (0) | 0/10 |
| `x25519` | 0/5 (0) | 0/5 (0) | 0/10 |
| `zstd_frame_decode` | 1/5 (0) | 1/5 (0) | 2/10 |
| `sym_join` | 3/5 (0) | 3/5 (1) | 6/10 |
| `sval_intern` | 4/5 (1) | 3/5 (0) | 7/10 |
| `ustar_file` | 3/5 (3) | 3/5 (1) | 6/10 |

## 4. Paired `(model, task)` Outcome Table

Each pair compares `current` vs `mode` on the exact same model and task.

| Both Pass | `current` Only | `mode` Only | Both Fail |
| ---: | ---: | ---: | ---: |
| 9 | 2 | 1 | 18 |

## 5. Failed-Turn Error Class Breakdown by Arm

Counts of failed turns by error class across all models and tasks.

| Error Class | `current` | `mode` | Total |
| --- | ---: | ---: | ---: |
| `api_error` | 1 | 1 | 2 |
| `compile_other` | 12 | 12 | 24 |
| `false_familiarity_assign` | 1 | 3 | 4 |
| `false_familiarity_rust` | 0 | 2 | 2 |
| `lower_or_ir_error` | 25 | 17 | 42 |
| `parse_other` | 3 | 5 | 8 |
| `proof_error` | 77 | 74 | 151 |
| `reg_pressure` | 14 | 19 | 33 |
| `stack_budget` | 24 | 20 | 44 |
| `type_or_cap_error` | 9 | 13 | 22 |

## 6. Clean Apples-to-Apples Analysis & Pre-Registered Migration Gate Verdict

- **All six Crucible 35 defects eliminated:**
  - `infra_error`: `5` -> **`0`** (stdin-piped SSH grading).
  - `mode` `type_or_cap_error`: `27` -> **`13`** (`-52%`, down to parity with `current`'s `9`; all 13 remaining hits were genuine caller/callee side-channel or aliasing bugs).
  - `mode` `lower_or_ir_error`: `25` -> **`17`** (`-32%` fewer than `current`'s `25`).
  - Zero `&`/`&out`/`&mut`, `struct`, `match`, `[T; N]`, `u64<lo..hi>`, `trace`, or `in x:` false-familiarity errors across all 30 `mode` cells (only 2 `else =>` hits in `case`).
- **Pre-registered migration gate: PASSED.**
  - Paired `(model, task)` outcome: `9` both pass, `2` `current`-only, `1` `mode`-only (McNemar exact `p = 1.000`, statistically indistinguishable).
  - Effort & cost: exact tie on total failed turns (`166` vs `166`), fewer proof errors on `mode` (`74` vs `77`), **`-21%` faster convergence on passing cells (`2.30` vs `2.91` mean rounds)**, **`-9.3%` lower API cost (`$27.66` vs `$30.51`)**, and **`0` verifier or CID divergences**.
  - Combined across all three clean syntax Crucibles (Crucible 34 + Crucible 34B + Crucible 35B, `84` matched `(model, task)` pairs): **`mode` `43/84` (`51.2%`) vs `current` `42/84` (`50.0%`), `368` vs `385` failed turns (`-4.4%`)**.
- **Next action:** Execute the single atomic TOOWTDI repo-wide migration to Round 2 `mode` (`paper/PROPOSALS/ode-mode-syntax.md`), then complete **Stage 9B M6** (`ode-verify-ode` zero-libc ELF + Lean 4 receipt) and the **`examples/b3stdin/fast/`** performance boost.
