# Pre-Registration: `crucible12-huff-x25519-zfd-c247`

- **Run ID:** `crucible12-huff-x25519-zfd-c247`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible12-huff-x25519-zfd-c247.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible11-huff-x25519-zfd-c239.json`
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v3`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `effort=medium`, `effort_by_model={}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `8d6fad80d4807f17...`
- `paper/EXPERIMENTS/run_suite.py`: `9c3cb9ba2c733cf2...`
- `paper/EXPERIMENTS/suites/crucible12-huff-x25519-zfd-c247.json`: `3836912ae0bbd66d...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `9524db926e2e3560...`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `68a3d5d41c149aa6...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `3c1f466efbe99cf8...`
- `paper/EXPERIMENTS/experience/v3/claude-haiku-5.5.json`: `60d1bb2612b4c916...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json`: `3b06089988cb2e02...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify`: `6b44c90c244c14a8...`

## Controlled Experimental Design (Crucible 11 -> Crucible 12)
- **Codebase HEAD at Pre-Registration:** `a601747a80bb2f745fc7570722a2379e860e14e6` (Commits 241–247)
- **Held Constant vs. Crucible 11 (`crucible11-huff-x25519-zfd-c239`):** Exact same 36-cell matrix (`zstd_huffman_literals`, `x25519`, `zstd_frame_decode` × `openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`, `anthropic/claude-haiku-5.5` × `x86_64`, `arm64` × `exp_prompt`, `exp_selfload`), exact same experience packs (`experience/v3`), `effort=medium`, `max_rounds=5`, `max_tokens=32768`, `workers=12`, `max_usd=45`.
- **Changed Treatment (Improved Meta-Process + Crucible 11 Learning Closure):**
  1. `history_mode: "latest"` compact sliding window across all repair, truncation, and `no_candidate` turns (`run_suite.py`, Commit 246/247).
  2. Target-ISA filtered experience views (`build_target_experience_views`, Commit 246) + batched single-turn `LOAD` prompt guidance (removing the `"You may also skip loading"` invitation).
  3. Strict `no_candidate` prose gate, mandatory declared `native_harness` gate, and 4 exact failure classifiers (`spec_fact_form`, `spec_name_scope`, `statement:`, Commits 241/243/247).
  4. Crucible 11 Steps 7–8 compiler/diagnostic/Quickstart fixes (`ode_hl.py` nested read-only loop `writes` inheritance, `ode_tool.py` return-bound & `lt or ge` hints, `hl_alloc`/`hl_inline`/`ode_unified` polish, `docs/QUICKSTART.md`, Commit 242).
  5. Paired `--baseline` post-mortem dossier, `exp_selfload` audit, outer-loop sub-agent telemetry (`hit_turn_cap`/`tool_errors`), and mechanical Step 10 `--check-report` + `--brief` gates (Commits 244/246/247).

## Pre-Registered Falsifiable Hypotheses
- **H1 (Meta-Process Speedup & Token Efficiency):** Switching from `history_mode="full"` to `history_mode="latest"` and filtering opposite-ISA examples will reduce total suite wall-clock time below Crucible 11's `19.1 min` AND cut `gpt-6.2-sol` R5 prompt token count and mean cell API latency by `>= 25%` (from C11's `402.8 s/cell`).
- **H2 (Meta-Process Hygiene & Self-Load Fix):** `exp_selfload` will record **0/18** opposite-ISA example loads (down from `6/18` in C11), `<= 1/18` zero-file loads (down from `4/18` in C11), and **0** `other` failure-category rounds (down from `6` in C11).
- **H3 (Correctness, Parity & Non-Regression):** Strict dual-verified + native passes will be `>= 2/36` (matching or beating C11's `2/36`), with **0** Lean `odeverify` vs. Rust `ode-verify2` parity divergences and **0** `native_transport_error` stops.

## Execution & Reporting Rules
- Must pass **6/6** `--dry-run --no-ref-cache` reference controls (dual-verified + `NATIVE_PASS` on both Linux x86-64 and Apple Silicon `MAP_JIT`) before any paid API call.
- Zero retries of failed proofs and zero post-hoc edits to fetched `results-crucible12-*.{json,md}`.
- Post-mortem must run with `--baseline paper/EXPERIMENTS/results-crucible11-huff-x25519-zfd-c239.json` and close with both `POSTMORTEM_GATE_OK` and `REPORT_GATE_OK`.

