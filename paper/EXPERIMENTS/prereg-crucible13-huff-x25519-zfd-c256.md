# Pre-Registration: `crucible13-huff-x25519-zfd-c256`

- **Run ID:** `crucible13-huff-x25519-zfd-c256`
- **Suite JSON:** `paper/EXPERIMENTS/suites/crucible13-huff-x25519-zfd-c256.json`
- **Baseline:** `paper/EXPERIMENTS/results-crucible12-huff-x25519-zfd-c247.json`
- **Tasks:** `zstd_huffman_literals, x25519, zstd_frame_decode`
- **Models:** `openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5`
- **Targets:** `x86_64, arm64`
- **Experience:** dir=`paper/EXPERIMENTS/experience/v3`, mode=`both`
- **Parameters:** `max_rounds=5`, `max_tokens=32768`, `history_mode=latest`, `effort=medium`, `effort_by_model={}`, `hedge_after=0`, `workers=12`, `max_usd=45`

## Pinned Artifact Digests (BLAKE3-256 hex)
- `docs/QUICKSTART.md`: `5ba5ff57d7a5fc71...`
- `paper/EXPERIMENTS/run_suite.py`: `e01e56a5f9d65bdb...`
- `paper/EXPERIMENTS/suites/crucible13-huff-x25519-zfd-c256.json`: `09b779719d99eed2...`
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
- `proof-core/.lake/build/bin/odeverify`: `b79c14bc4cdef83b...` (local); Linux build-host BLAKE3-256 base32: `odeverify` = `iegdkkood5qdwyrjobeq263bsz5ar6robguerepegnkbvswzccmq`, `odeprove` = `z2kvmzbnbygg3wed6opg2izjgawsqz4v4d6bpbb4ue6irvu32nka`, `ode-verify2` = `t36an4sdyojkbpug3f2mlajl33l7jpujmf5u5cldzpywfmu2owlq`

## Controlled Experimental Design (Crucible 12 -> Crucible 13)
- **Codebase HEAD at Pre-Registration:** `d1475bfe8c375f626508f3be326c27187412cb99` (Commits 249–256)
- **Held Constant vs. Crucible 12 (`crucible12-huff-x25519-zfd-c247`):** Exact same 36-cell matrix (`zstd_huffman_literals`, `x25519`, `zstd_frame_decode` × `openai/gpt-6.2-astra`, `openai/gpt-6.2-sol`, `anthropic/claude-haiku-5.5` × `x86_64`, `arm64` × `exp_prompt`, `exp_selfload`), exact same experience packs (`experience/v3`), `history_mode=latest`, `effort=medium`, `max_rounds=5`, `max_tokens=32768`, `max_truncations=2`, `api_timeout=540`, `workers=12`, `max_usd=45`.
- **Changed Treatment (Crucible 12 Learning Closure + Shipped Proposals, Commits 249–256):**
  1. **Harness, LPT & classifiers (Commit 249):** Haiku LPT weight raised `30 -> 46` to eliminate the 5.2-min Haiku tail; stripped secondary `\nalso, in fn ` blocks before primary classification; classified local-`buf` dynamic-index stores (`other -> 0`) and `proof_step_mismatch`; wrote 1-line `.rN.diag.txt` on truncations; omitted disabled `run_ode_repro` from post-mortem `TOOL_SCHEMAS`.
  2. **Prover, parser & diagnostics (Commits 250, 254, 256):** Restricted `Prover.deepest_said` so speculative `t split` probe refusals never overwrite real `need ` obligations or abort Pass 2 (while preserving initial depth-0 refusals); started `t split` at `len(proof) - 1`; preserved downstream `refused: at the ...` place repairs in `_drain_need_same`/`_iter_held_matches`/`t carry`; added 4 multi-`place` prover search speedups (`_spec_open_order` `p1b_rec`, skipping recursive `hyps`/non-near `other_wraps`, newest-first `t carry` + `_solve_from`, `seed_proof` prefix reuse); guarded `hl_ast.py` `is_hl_body`/`instruction_word` against `b ==`/`bl =` false assembly classification; improved `ode_tool.py` diagnostics.
  3. **Prefix-plus-tail / head-plus-suffix ensures (Commit 252):** Implemented in Lean 4 (`Core.lean` + `SoundList.lean` full proof, standard axioms only) and standalone Rust (`verify2-rs`), allowing up to 64 consecutive explicit tail or head bytes to complete a prefix or suffix `writes` loop (addressing Crucible 12's `zstd_huffman_literals` `255 >= 256` failure).
  4. **Zero-verifier-cost multi-word `buf` proof reuse (Commits 253–254):** Option A (`Advice.lean` `nearGoal` + `prove.py` `derive_divmod` Steps 1.5/2.5 + `near_wraps`), enabling single-call multi-word local `buf` reuse (`Core.lean = +0`, `verify2-rs = +0`).
  5. **Synchronized Quickstart docs (Commits 255–256):** Documented both new capabilities concisely in `docs/QUICKSTART.md` (`3,499/3,500` words) and `paper/quickstart.pdf` (5 pages, 0 layout flags), plus Step 1–2 audit doc accuracy fixes.

## Pre-Registered Falsifiable Hypotheses
- **H1 (LPT Tail Removal & Wall-Clock Speedup):** Raising Haiku's LPT weight `30 -> 46` will eliminate the final Haiku-only tail, reducing total 36-cell wall-clock time below Crucible 12's `20.1 min` (target `<= 18.0 min`), with `0` `other` failure rounds (down from `5`) and `0` `spec_unsupported_op` rounds from `lt or ge is expected` probe pollution (down from `7`).
- **H2 (Pass-Rate Lift & Feature Adoption):** Strict dual-verified + native passes will exceed Crucible 12's `5/36` (`>= 6/36`), with at least one new pass on `zstd_huffman_literals` (up from `0/12`, enabled by `prefix-plus-tail-ensures`) or improved pass count / lower recomputation on `x25519` / `zstd_frame_decode`.
- **H3 (Zero Regressions & Full Verifier Parity):** Lean `odeverify` and standalone Rust `ode-verify2` will show **0** parity divergences across all reference controls and candidate bundles, `exp_selfload` will maintain **0/18** opposite-ISA loads and **0/12** Astra+Sol zero-file loads, and **0** `native_transport_error` stops will occur.

## Execution & Reporting Rules
- Must pass **6/6** `--dry-run --no-ref-cache` reference controls (dual-verified + `NATIVE_PASS` on both Linux x86-64 and Apple Silicon `MAP_JIT`) before any paid API call.
- Zero retries of failed proofs and zero post-hoc edits to fetched `results-crucible13-*.{json,md}`.
- Post-mortem must run with `--baseline paper/EXPERIMENTS/results-crucible12-huff-x25519-zfd-c247.json` and close with both `POSTMORTEM_GATE_OK` and `REPORT_GATE_OK`.

