# Pre-Registration: `crucible14-huff-x25519-zfd-c264`

- **Run ID:** `crucible14-huff-x25519-zfd-c264`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible14-huff-x25519-zfd-c264.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible13-huff-x25519-zfd-c256.json`
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v3`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `577d3c5b2879c868...`
- `paper/EXPERIMENTS/run_suite.py`: `6fdc12c58b7d0937...`
- `paper/EXPERIMENTS/suites/crucible14-huff-x25519-zfd-c264.json`: `cb3329cdac9c1012...`
- `std/chacha20.ode`: `d7318774a9ce5bdc...`
- `std/poly1305.ode`: `77b71bf37fe8cb86...`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `9524db926e2e3560...`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c`: `c23a2055aae57baa...`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `68a3d5d41c149aa6...`
- `paper/EXPERIMENTS/tasks/x25519_native.c`: `7ab97be5489db952...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `3c1f466efbe99cf8...`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `1089d6bbd3af710f...`
- `paper/EXPERIMENTS/experience/v3/claude-haiku-5.5.json`: `60d1bb2612b4c916...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-astra.json`: `3b06089988cb2e02...`
- `paper/EXPERIMENTS/experience/v3/gpt-6.2-sol.json`: `5acaf97c4b44e5ec...`
- `paper/EXPERIMENTS/experience/v3/qwen4-max.json`: `a23abef68bfb3be5...`
- `proof-core/.lake/build/bin/odeverify`: `95de6395df8e5d28...` (local); Linux build-host BLAKE3-256 base32: `odeverify` = `gojknuhaoxkv5vtasbxz72kt4y3gtynlvyrizhhyj62pksr2zbiq`, `odeprove` = `x6vkcfibhq6dfkgdlgr5zs4o4w3gdf6tmzi3qfmrqvvlkj5pc3mq`, `ode-verify2` = `2snziio36f27cpaiaoepcrs472i2npaw3re33rqc57n2zxfabovq`

## Controlled Experimental Design (Crucible 13 -> Crucible 14)
- **Codebase HEAD at Pre-Registration:** `c522646796eb53b0eb6730791c28896ed0304992` (Commits 257–264)
- **Held Constant vs. Crucible 13 (`crucible13-huff-x25519-zfd-c256`):** Exact same 36-cell matrix (`zstd_huffman_literals`, `x25519`, `zstd_frame_decode` × `openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`, `anthropic/claude-haiku-5.5` × `x86_64`, `arm64` × `exp_prompt`, `exp_selfload`), exact same experience packs (`experience/v3`), `history_mode=latest`, `effort=medium`, `effort_by_model={}`, `max_rounds=5`, `max_tokens=32768`, `max_truncations=2`, `api_timeout=540`, `hedge_after=0`, `workers=12`, `max_usd=45`.
- **Changed Treatment (Crucible 13 Learning Closure + Shipped Proposals + Step 1–2 Audit Fixes, Commits 257–264):**
  1. **Path A `byteContract` word-stores-to-byte-ensures (Commits 262, 264):** Implemented identically in Lean 4 (`proof-core/Core.lean`, `+0` lines in `Sound*.lean`, all 11 soundness theorems preserved) and Rust (`proof-core/verify2-rs/src/step.rs`), routing 4- and 8-byte stores on write-only byte-list outputs directly to `symDivByte` over `list`, `each`, `++`, `ifx`, and recursive non-`own` `def` calls. Directly fixes Crucible 13's `x25519` `finish()` and `zstd_frame_decode` `emit_bytes()` word-mode refusals.
  2. **Lean-vs-Rust parity & prover completeness (Commits 259, 263, 264):** Added `eval_slist` in `verify2-rs` (`list`, `++`, `ifx`, `def`-returning-list, capped by `out_len` to bound work to `O(out_len)`), aligned `w_bit_num_int` with Lean `knownNonneg` (`disjointOr`), fixed `prove.py` `derive_divmod` Step 0 sign pruning and added Step 1.6 residue-split GCD cuts for repeated-variable packed words, and guarded `ode_hl.py` scalar-word / `unroll` lowering edge cases.
  3. **Parser, harness & diagnostics (Commits 259, 260, 261, 264):** Made `kind` contextual (including same-line `kind A: cv kind B: cv`), improved `ode_tool.py` diagnostics (wide-store, loop-clear, function-exit site notes, matching spec comparisons), tightened `run_suite.py` truncation & `effort_override` / diagnostics handling, and added Mandatory Proposal Dual-Wirth Gate + No-Workaround SOP + hardened `crucible_postmortem.py` path/fence checks.
  4. **Synchronized Quickstart docs (Commits 260, 262, 264):** Removed the obsolete word-mode gotcha and internal `wroteW` term from `docs/QUICKSTART.md` (`3,479/3,500` words) and `paper/quickstart.pdf` (5 pages).

## Pre-Registered Falsifiable Hypotheses
- **H1 (Word-Mode Friction Eliminated & Pass-Rate Lift):** Eliminating the word-mode trap via Path A `byteContract` plus Commit 259–264 parser/prover/diagnostic fixes will reduce word-store-to-byte-ensures refusals to **0** across all 36 cells and raise strict dual-verified + native passes above Crucible 13's `6/36` (`>= 8/36`, with at least one new pass on `x25519` or `zstd_frame_decode` `arm64`).
- **H2 (Zero Regressions & Wall-Clock Parity):** Total 36-cell wall-clock time will remain competitive with Crucible 13 (`22.6 min`, target `<= 23.0 min`) with **0** `other` failure rounds, **0** `kind` keyword parse errors, and **0** `native_transport_error` stops.
- **H3 (Strict Lean/Rust Verifier Parity & Self-Load Discipline):** Lean `odeverify` and standalone Rust `ode-verify2` will show **0** parity divergences across all reference controls and candidate bundles (including explicit list / `def`-list / `++` byte `ensures`), and `exp_selfload` will maintain **0/18** opposite-ISA loads.

## Execution & Reporting Rules
- Must pass **6/6** `--dry-run --no-ref-cache` reference controls (dual-verified + `NATIVE_PASS` on both Linux x86-64 and Apple Silicon `MAP_JIT`) before any paid API call.
- Zero retries of failed proofs and zero post-hoc edits to fetched `results-crucible14-*.{json,md}`.
- Post-mortem must run with `--baseline paper/EXPERIMENTS/results-crucible13-huff-x25519-zfd-c256.json` and close with both `POSTMORTEM_GATE_OK` and `REPORT_GATE_OK`.
