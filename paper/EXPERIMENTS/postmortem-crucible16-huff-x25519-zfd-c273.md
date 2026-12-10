# Crucible 16 Automated Post-Mortem Archive (`crucible16-huff-x25519-zfd-c273`)

- **Date (UTC):** 2026-12-10 07:38 UTC
- **Run ID:** `crucible16-huff-x25519-zfd-c273` (pre-registration Commit 274 `4cfb959880b1769c49848dc30f7f1ab77a5ff401`)
- **Baseline:** `paper/EXPERIMENTS/results-crucible15-huff-x25519-zfd-c268.json` (`5/36`, `$25.66`, `177` rounds, `20.5 min`)
- **Post-Mortem Pipeline:** `crucible.py postmortem --baseline ...` (4 zero-history read-only tool-using sub-agents, `openai/gpt-6.2-sol`, `$2.3211` total, `344` tool calls, `0` tool errors)
- **Outer-Loop Sub-Agent Telemetry:**
  - `pm_step45_meta_speedup`: 14 turns, 78 calls (0 errs), 86.8 s API, `$0.6228`
  - `pm_step7_prover_compiler`: 14 turns, 99 calls (0 errs), 108.8 s API, `$0.5389`
  - `pm_step8_docs_diagnostics`: 14 turns, 80 calls (0 errs), 149.8 s API, `$0.6458`
  - `pm_step9_language_design`: 14 turns, 87 calls (0 errs), 110.6 s API, `$0.5136`
- **Gate Verdict:** `POSTMORTEM_GATE_OK` (**53/53** required failure clusters and stragglers resolved: `13` fixed, `25` model_limit, `15` deferred, **0 open**)

## Landed Closure Commit

- **Commit 275 (`0e87c64fe3c0bfd815b4df2f5b8da1596aa8b257`):** Steps 4–9 diagnostic, parser, docs, and harness closure with zero verifier growth (`Core.lean = +0`, `Sound*.lean = +0`, `verify2-rs = +0`):
  - `lang/ode_tool.py`: deleted the bogus `== 0`/`== 1` `"input is always valid"` loop-entry guess; added `writes` to loop back-edge headings; pointed `ensures-return` missing-byte diagnostics at later loops omitting `writes`; fixed symbolic vector-offset guidance (`bytes at a place of a run that is no number`), clarified multiple-of-8 callee extent padding (`pad both`), and clarified specification `*` (`a product of two unknowns`).
  - `lang/ode_unified.py`: preserved `ret_ty` when merging `use` modules into `merged_fns` so scalar helpers missing `returns` emit the scalar postcondition diagnostic.
  - `lang/ode_audit.py`: listed available functions `(have: ...)` on missing entry.
  - `lang/hl_ast.py`, `lang/ode_hl.py`: detected `let`/`var`/`stack var x: N bytes` to suggest `buf x[N]`, clarified whole-list `def` on inline-list `writes`, and flagged `.u32(`/`.u64(` code accessors inside `maintains`.
  - `docs/QUICKSTART.md` (`3,491/3,500` words), `paper/quickstart.{typ,pdf}` (`5` pages), `paper/ode.typ`, `paper/facts.json`, `paper/ODE.pdf` (`21` pages): refreshed docs, PDFs, and pinned `lang/ode_audit.py` digest.
  - `paper/EXPERIMENTS/{run_suite,crucible_postmortem}.py`: eliminated both Crucible 16 `other` clusters (`call_write_contract`, `word_vector_rule`; **`0/165` `other`** on saved C16 diagnostics), exempted optional `LOAD` turns in `SYSTEM_PROMPT`, serialized concurrent worker log output under `_LOG_LOCK`, recorded `api_attempts` and `api_last_attempt_s`, and preferred measured `wall_elapsed_s` for cell straggler ranking.
  - Verified: `123/123` build-host tests (`ODE_PROOF_CACHE=0`, `11/11` `paper/test_paper.py`), `0/165` C16 `other`, and `7/7` isolated clean-`/tmp` causal fault kills (`PRISTINE_AGAIN: GREEN`).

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
