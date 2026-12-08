# Crucible Run 10 — Automated Steps 4–9 Deep Post-Mortem (`crucible10-huff-x25519-zfd-c221`)

This addendum records the first full run of `paper/EXPERIMENTS/crucible.py postmortem`
(Option B: deterministic 100%-coverage failure clustering + four parallel zero-history
read-only tool-using sub-agents with live `ode_tool.py` replay against current `HEAD`).
All four active reports used `openai/gpt-6.2-sol` and executed **380 read-only tool
calls** across `repo` and the saved `crucible10-huff-x25519-zfd-c221` artifacts
(`$2.74` across the four deep reports; `$3.04` including an initial shallow 2-agent
trial that exposed why `openai/gpt-6.2-sol` is now the default for all four roles).

| Sub-Agent | Model | Turns | Tool Calls | API s | Spend |
| --- | --- | ---: | ---: | ---: | ---: |
| `pm_step45_meta_speedup` | `openai/gpt-6.2-sol` | 14 | 73 | 130.8 s | `$0.6771` |
| `pm_step7_prover_compiler` | `openai/gpt-6.2-sol` | 16 | 127 | 150.2 s | `$0.5629` |
| `pm_step8_docs_diagnostics` | `openai/gpt-6.2-sol` | 14 | 81 | 130.1 s | `$0.7590` |
| `pm_step9_language_design` | `openai/gpt-6.2-sol` | 16 | 99 | 130.6 s | `$0.7392` |

## 1. Key Findings Missed by the Earlier Manual Pass

### Steps 4 & 5 — Harness Correctness, Wall-Clock Stragglers, and API Cost
1. **HIGH (OPEN) — Native relay failure blocked completion by 17 min 16 s and `strict_pass` did not enforce the full registered gate (`run_suite.py:802-807,1469-1509`):**
   - `x25519__gpt-6.2-astra__arm64__exp_prompt.r4` ran from `06:26:25` to `06:54:05` (**1,660 s wall-clock elapsed** vs `425.34 s` accounted `api_s + tool_s`) while the longest other cell finished at `06:36:49`.
   - `run_suite.py:1481-1509` set `strict_pass = True` from the proof audit alone even though the relay reported a timeout after 10 attempts, conflating transport timeout with a failed candidate test and keeping a generation worker occupied.
   - **Fix:** Separate proof audit (`odeverify` + `verify2`) from native execution; record a distinct `native_transport_error` / pending state; never set full-gate `strict_pass` without native confirmation; retry native execution on the persisted binary digest outside the generation worker pool.
2. **HIGH (OPEN) — Why API wait dominated ordinary cells (`run_suite.py:975-1019,1632-1643`):**
   - Every repair round resends the full expanding history (`33k -> 72k` prompt tokens on Sol) and asks for a complete file rewrite. On `zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt`, five API calls took **593 of 625 s** (`95%`), and **R1 alone was the slowest round** (`132–140 s`).
   - All **6** `finish_reason=length` rounds (`claude-haiku-5.5`, 2 on `zstd_frame_decode`, 4 on `zstd_huffman_literals`) burned **834.80 s** hitting the 32,768 completion-token cap with `0 s` of local Ode tool time.
   - **Fix:** Test compact per-target context + latest-candidate repair (or exact patch replies with full-file fallback), lower Haiku reasoning effort via `run_suite.py:2315-2319`, and log first-token delay + cache/reasoning token counts.
3. **MEDIUM (OPEN) — Preset `workers: 12` was ignored (`run_suite.py:2286,2435-2451`):**
   - The suite JSON declared `workers: 12`, but `run_suite.py` launched all 36 cells within ~1 s because `--workers` did not fall back to the preset value; LPT task weights also gave all three tasks the default weight.
4. **MEDIUM (OPEN) — `classify_failure` missed 7 of 11 saved `other` rounds and mislabeled proof refusals containing `line :` (`run_suite.py:679-697`):**
   - Missing rules: `function ... not found`, `a list is expected`, `lt or ge is expected`, callee `writes dst` on local buffer, `a place says what is written`, nested `ensures` args (`call_contract_args`), and `no rule for >>`/`<<` in specs.
   - The `line ` + `:` fallback misclassified `compile_or_parse_error_782ab38c` (a call/run proof refusal) and two dynamic local-buffer memory obligations as parse errors.
5. **MIXED — `exp_selfload` vs `exp_prompt`:**
   - 21 `LOAD` calls across 17/18 selfload cells added ~69 s and `$1.74` aggregate; pooled totals were nearly tied (`348.2 s` vs `344.7 s`, `$13.96` vs `$13.25`, `2/18` full-gate passes each; `exp_prompt` had +1 dual-verified cell with relay timeout). Selfload hurt Haiku on `zstd_frame_decode` (both R1s hit `length` vs neither in `exp_prompt`).

### Step 7 — Prover & Compiler (Live Replay on Current `HEAD`)
1. **Verified ALREADY FIXED on `HEAD` (Commit 223 `4098ac13`):**
   - `compile_or_parse_error_782ab38c` (`zstd_frame_decode` Sol ARM64 R5): acyclic-join register drop is cleared — `pack` now passes line 434 and stops at line 436 (`need compare`).
   - `compile_or_parse_error_d9423433` (bare `10240`): now points to exact source line 517 (`lang/ode_unified.py:1802-1822`) instead of generated line 1736.
   - `compile_or_parse_error_6a7e6662` (AArch64 `sub sp, sp, 5024`): now reports exact source line 40 and the 4,080 B frame ceiling before assembly (`lang/ode_hl.py:468-501`).
2. **HIGH (OPEN) — Frame helpers hiding spec results behind wrapper `def`s (`arith_need_entail_4946cef3`, `arith_need_entail_d7f9a7f3`):**
   - In both Astra ARM64 and x86-64 `zstd_frame_decode` selfload R5, a helper returned a mode-switched wrapper (`checked_result` / `bounded_length`) whose constant-mode branch is the exact spec function callers need. `Core.lean:3184-3231` already follows recorded equalities between spec calls; prover-side recognition of a forwarding `def` when the selector is proved constant costs **zero Meter 1 and zero Meter 2**.
3. **MEDIUM (OPEN) — `place_error_557ab121` (15 rounds) is mixed, not one root cause:**
   - Haiku X25519 rounds wrote placeholder zero-fills with no `writes` loop summary; however, Astra ARM64 `zstd_frame_decode` prompt R5 called `clear_output(out)` before the refusal at line 358 (`ProveMain.lean:345-362`), which warrants a reduced regression test before changing any memory rule.
4. **MEDIUM (OPEN) — `other_b5d48509` (`ranks` loop) writes 1 byte per iteration, not 2:**
   - `Core.lean:7189-7209` (`constOf` on written-frontier delta) refused the symbolic frontier advance on a 1-byte mode-selected write, and a targeted check also revealed a value mismatch at `dst[3]`.
5. **Tooling self-check caught & fixed in `crucible_postmortem.py`:**
   - Initial live `run_ode_repro` starved imported `zstd_fse_desc_syms` with an artificial `ODE_PROVE_MAX_ASKS=2500 / ODE_PROVE_MAX_WORK=200000` cap; removing those overrides restored exact parity with `run_suite.py` (replays now pass `zstd_fse_desc_syms` cleanly and reach the true candidate failure at `symbol_at:271`).

### Step 8 — Diagnostics & `docs/QUICKSTART.md` (WWWD, All 32 Compile + 12 Support Rounds)
1. **HIGH (OPEN) — `requires` errors (`unsupported_spec_or_hl_a1c8ccf7`, 11 rounds) name the function, not the offending clause:**
   - `proof-core/statement.py:652-688` knows which operand failed but discards it; surface the exact clause and source span during source-level contract validation.
2. **HIGH (OPEN) — Written-byte refusals (`place_error_557ab121`, 15 rounds) omit buffer name, first missing offset, and proof phase (`ProveMain.lean:345-362`, `lang/ode_tool.py:1270-1277`):**
   - Formatter currently mislabels an implicit function return as an early return inside a loop; report exact buffer, first missing offset, claimed range, and phase (entry / back-edge / final `ensures`).
3. **MEDIUM (OPEN) — `select` vs short-circuit `&&`/`||` call diagnostics (`compile_or_parse_error_04961a70`, 6 rounds, `lang/hl_inline.py:969-1026`):**
   - Suggesting "bind the call before the expression" is unsafe for a guarded right-hand operand of `&&`/`||`; emit two distinct messages (`bind before select if preconditions hold on both paths` vs `use an explicit if to keep this call guarded`).
4. **MEDIUM (OPEN) — Speculative hints outranking the actual goal (`lang/ode_tool.py:1250-1268,1644-1674`):**
   - Runtime loops (e.g. `symbol_at:271`) receive replicated-loop `join maintains` advice; emit replication advice only at replicated sites.
5. **Targeted zero-net-word `docs/QUICKSTART.md` replacements (keep `<= 3,500` words):**
   - Clarify line 107 shift row (`Shifts are runtime-only with a constant count; use / 2^k or * 2^k in specs`), state `requires` boundary at line 111/225, and note typed `const` + inline-loop `return` restriction at lines 255–264.

### Step 9 — Language Design & Performance Cliffs in the 5 Passing Solutions
1. **HIGH — Why the passing ARM64 `x25519` solution took `168.07 s` natively (`x25519__gpt-6.2-astra__arm64__exp_prompt.r4.ode:183-210,621-658`):**
   - Because each `fn` returns one scalar word and `x25519_spec` is word-indexed (`x25519_spec.ode:398-421`), BOTH passing ARM64 X25519 solutions executed **32 full Montgomery ladders and 16 modular inversions per `x25519` call** (and `5 x 6 = 30` redundant `firstfold` evaluations inside field multiply)! Even the better-structured x86-64 pass still ran **8 ladders and 4 inversions** (4× per output word).
2. **HIGH — Composable fixed-size byte-output contracts (`Core.lean:5985-6029`, `other_c47c646f`):**
   - `x25519__gpt-6.2-sol__x86_64__exp_selfload.r5.ode` tried to compute multi-word field results once into a byte buffer, and hit `Core.lean`'s `flatKeys` restriction on nested arguments to list-producing `ensures` calls (lines 91–113, 188, 323, 491, 515). First test a flat top-level `def` wrapper pattern; if insufficient, evaluate a narrow bounded nested-argument extension before considering tuple returns.
3. **MEDIUM — Passing `zstd_frame_decode` solutions rescan from block 0 per byte:**
   - Both passing frame decoders re-walk blocks from the start for each output byte (`payload8` / `payload_octet`), and Sol repeats full validation (including checksum) inside `frame_length`. Combining validity + length via forwarding-`def` recognition (Step 7 #2) removes that duplication with zero Meter 1 / Meter 2 cost.

## 2. Meta-Learnings About Option B Post-Mortem Automation Itself
- **Model selection matters dramatically for tool-using audits:** On the exact same prompts, `openai/gpt-6.2-sol` executed **73–127 tool calls** across 14–16 turns (reading `Core.lean`, `ProveMain.lean`, `run_suite.py`, `ode_tool.py`, and running live HEAD `pack` replays), whereas `anthropic/claude-sonnet-5.5` stopped after **4–5 turns / 9–11 calls** and left source files unread. All four Option B sub-agents now default to `openai/gpt-6.2-sol`.
- **Two dossier bugs caught by the sub-agents and immediately fixed in `crucible_postmortem.py`:**
  1. Dossier now tracks true `wall_elapsed_s` (`finished_utc - started_utc`) alongside `accounted_s = api_s + tool_s` (immediately surfacing the `1,660 s` relay tail at #1).
  2. Signature normalization now skips `lowered:` lines and renames `vNN` bijectively (`v0, v1, ...`) so distinct inequalities (`v0 + v1 >= v2 + v3`) are never conflated with reflexive ones (`v0 + v1 >= v0 + v1`).
  3. Added `--only TAG[,TAG]` selective re-run support and removed starved budget overrides in `run_ode_repro`.
