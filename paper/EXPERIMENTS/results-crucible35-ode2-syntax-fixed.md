# Results: Crucible 35 — Post-Fix Hard + Stage 9B Ode Syntax Contrast (`current` vs `mode`)

**Overall:** `26/60` strict passes (cold dual-verifier Lean `odeverify` + Rust `ode-verify2` + exact pinned Accord CID + native Linux x86-64 C/ctypes oracle), total API cost `$87.32`.

## 1. Pass Rate & Effort by Syntax Arm

Each row aggregates all 5 models and 6 tasks assigned to that surface syntax arm.

| Arm | Strict Pass | 1st-Try Pass | Mean Rounds (Passed) | Failed Turns | False-Familiarity | Proof | Reg/Stack | Parse | Cost |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `current` | 16/30 (53.3%) | 2/30 (6.7%) | 5.06 | 177 | 1 | 87 | 42 | 7 | $54.27 |
| `mode` | 10/30 (33.3%) | 2/30 (6.7%) | 2.90 | 172 | 3 | 64 | 38 | 8 | $33.04 |

## 2. Model × Syntax Arm Matrix

Each cell reports `strict_pass / tasks` (and first-try passes in parentheses).

| Model | `current` | `mode` | Total | Cost | Mean Wall/Cell |
| --- | ---: | ---: | ---: | ---: | ---: |
| `openai/gpt-6.2-astra` | 5/6 (1) | 4/6 (0) | 9/12 | $14.42 | 276.5s |
| `anthropic/claude-fable-5.2` | 4/6 (1) | 3/6 (1) | 7/12 | $64.07 | 1020.6s |
| `google/gemini-helium` | 3/6 (0) | 2/6 (1) | 5/12 | $7.75 | 491.2s |
| `meta/muse-glimmer-1.5` | 3/6 (0) | 1/6 (0) | 4/12 | $0.61 | 81.3s |
| `anthropic/claude-haiku-5.5` | 1/6 (0) | 0/6 (0) | 1/12 | $0.46 | 186.9s |

## 3. Task × Syntax Arm Matrix

Each cell reports `strict_pass / models` (first-try passes in parentheses).

| Task | `current` | `mode` | Total |
| --- | ---: | ---: | ---: |
| `zstd_huffman_literals` | 1/5 (0) | 0/5 (0) | 1/10 |
| `x25519` | 1/5 (0) | 0/5 (0) | 1/10 |
| `zstd_frame_decode` | 2/5 (0) | 1/5 (0) | 3/10 |
| `sym_join` | 3/5 (0) | 3/5 (0) | 6/10 |
| `sval_intern` | 5/5 (0) | 3/5 (0) | 8/10 |
| `ustar_file` | 4/5 (2) | 3/5 (2) | 7/10 |

## 4. Paired `(model, task)` Outcome Table

Each pair compares `current` vs `mode` on the exact same model and task.

| Both Pass | `current` Only | `mode` Only | Both Fail |
| ---: | ---: | ---: | ---: |
| 9 | 7 | 1 | 13 |

## 5. Failed-Turn Error Class Breakdown by Arm

Counts of failed turns by error class across all models and tasks.

| Error Class | `current` | `mode` | Total |
| --- | ---: | ---: | ---: |
| `api_error` | 0 | 1 | 1 |
| `compile_other` | 14 | 9 | 23 |
| `false_familiarity_rust` | 1 | 3 | 4 |
| `infra_error` | 5 | 0 | 5 |
| `lower_or_ir_error` | 16 | 25 | 41 |
| `parse_other` | 6 | 5 | 11 |
| `proof_error` | 87 | 64 | 151 |
| `reg_pressure` | 21 | 19 | 40 |
| `stack_budget` | 21 | 19 | 40 |
| `type_or_cap_error` | 6 | 27 | 33 |

## 6. Postmortem, Bottleneck-Fix Lift, and Migration Gate Decision

### Bottleneck-Fix Lift vs Crucible 34B
- **Overall strict pass rate jumped from `17/60` (`28.3%`) in Crucible 34B to `26/60` (`43.3%`) in Crucible 35 (`+15.0 pp`, `+53%` relative)** on the exact same 6 tasks (`ODE_PROOF_CACHE=0`, `--verifier both`, exact pinned Accord CID, native Linux x86-64 C/ctypes oracles).
- Every one of the 6 hard + Stage 9B tasks now achieved live strict passes, including the first strict pass on `zstd_huffman_literals` (`anthropic/claude-fable-5.2`) and `x25519` (`openai/gpt-6.2-astra`), `8/10` on `sval_intern`, `7/10` on `ustar_file`, `6/10` on `sym_join`, and `3/10` on `zstd_frame_decode`.
- Wall-clock runtime dropped to **45.3 min** (LPT task tiers, `--workers 12`), with `anthropic/claude-fable-5.2` accounting for `$64.07` (`73.4%`) of API spend and the final long-tail cells.

### Migration Gate Decision: HELD Pending Concrete Harness & Elaborator Fixes
- The pre-registered migration gate required `mode` to achieve at least parity with `current`. In Crucible 35, `current` passed `16/30` (`53.3%`) vs `mode` `10/30` (`33.3%`, McNemar paired `7` vs `1`, `p = 0.0703`), even though `mode` logged fewer total failed turns (`172` vs `177`), fewer proof errors (`64` vs `87`), fewer register/stack errors (`38` vs `42`), and faster convergence on passing cells (`2.90` mean rounds vs `5.06`).
- **Transcript root-cause analysis isolated six concrete implementation defects** explaining the `mode` shortfall (`type_or_cap_error` spiked `4.5x`: `27` on `mode` vs `6` on `current`) and cross-arm waste:
  1. **Bug A (`mode`-only shifted line numbers & re-printed `current` snippets in `c35_grade.py`):** `c35_grade.py` re-printed `mode` ASTs into `current` text before calling `ode_audit.pack_verified`, shifting every downstream diagnostic line number by 5–40 lines and leaking `&mut`/`match` snippets into `PackProofError.format_diagnostic()`. `current` compiled the model's verbatim source file directly. **Fix:** pass `parser_fn` through `ode_audit.pack_verified` / `ode_unified` so `mode` compiles directly from the verbatim `mode` file with exact line numbers and snippets.
  2. **Bug B (`mode`-only `FieldExpr` `vartime` bug in `syntax_variants.py`):** `_expr_vt(FieldExpr)` required `_expr_vt(base)` even when the accessed `record` field was declared `vartime`, falsely rejecting valid `h.start` / `t.rs[w]` reads on mixed or `out`-initialized records (`gpt-6.2-astra` on `zstd_huffman_literals` R1 & `zstd_frame_decode` R2).
  3. **Bug C (`mode`-only missing `out`-call cleanliness propagation in `syntax_variants.py`):** `_elab_block` did not propagate `vartime`-cleanliness onto local buffers/records initialized via `out` calls (`var tbl: [52]u8; fill_tbl(out tbl, src)` stayed falsely marked kept-out on `gemini-helium` `zstd_huffman_literals` R3, while `current` accepted it via `ode2_type.py:_update_out_arg_clean`).
  4. **Bug D (`mode`-only hard error on redundant `vartime` inside `vartime fn` + `neutralize_diag` typo):** Strict rejection of redundant `vartime` inside `vartime fn` killed **8 full turns** across 3 models (`muse-glimmer-1.5`, `claude-haiku-5.5`) for a zero-ambiguity redundant qualifier, and `neutralize_diag` produced `"read-only read-only"`. **Fix:** make `vartime` inside `vartime fn` idempotent (still printing canonical non-redundant `vartime fn`) and fix `neutralize_diag`.
  5. **Bug E (`mode`-only missing `const` bindings in `vt_vars`):** Top-level `const` names were omitted from `vt_vars` in `_elaborate_mode_file`.
  6. **Bug F (Cross-arm fixes):**
     - `ode2_lower.py` rejected `ensures if C { result == A } else { result == B }` when `C`/`A`/`B` called a byte-buffer `spec fn` (8 turns across both arms where models actively tried to use conditional `ensures`). **Fix:** desugar leaf-equation `ensures if C { result == A } else { result == B }` directly into `result == (if C { A } else { B })`, and allow scalar-arg `spec fn` calls in scalar `postfact`s.
     - `extract_code_block` returned raw prose with backticks on 7 turns (`unexpected character '`'`). **Fix:** handle unclosed/nested fences cleanly.
     - `grade_remote_or_local` passed large base64 payloads on the SSH command line, hitting macOS OpenSSH ControlMaster `mm_send_fd: sendmsg: Message too long` (5 `infra_error`s on `current`). **Fix:** pipe JSON over `stdin`.
     - One `mode` cell (`anthropic/claude-fable-5.2` on `zstd_huffman_literals`) failed Round 1 with an OpenRouter `api_error` (`exhausted completion budget on reasoning`, `65,536` reasoning tokens, `0` content chars, `$9.24`).

All six bugs will be fixed with causal differential tests before running **Crucible 35B** (clean apples-to-apples re-test of `current` vs Round 2 `mode` with exact line numbers and zero elaborator false rejections).
