# Pre-Registration: Crucible 35 — Post-Fix Hard & Stage 9B Ode Syntax Contrast (`current` vs Round 2 `mode`)

- **Pre-registered:** 2026-12-21 15:52 UTC (before any live model run)
- **Baseline commit:** `4180fb7de8bdaca42baa6928a0d93dbd9754559e` (all four C34B toolchain bottlenecks fixed: `#1` demangled `PackProofError.format_diagnostic()`, `#2` multi-error collection across reachable functions, `#3` Round 2 `mode` syntax with implicit `in` + `vartime` / `vartime fn` + directional `vartime` variance, `#4` disjunctive/conditional invariants & scalar `postfact`s across Lean 4, Rust, prover, and Ode 2.0)
- **Deterministic seed:** `crucible35-ode2-syntax-fixed-20261221`
- **Runner:** `paper/EXPERIMENTS/run_c35_syntax.py` (`--workers 12`, LPT task scheduling, `--max-rounds 8`, `--effort medium`, `--answer-tokens 12288`, `temperature = 0.0`)
- **Grader:** `paper/EXPERIMENTS/c35_grade.py` (cold `ODE_PROOF_CACHE=0`, `--verifier both` Lean 4 `odeverify` + independent Rust `ode-verify2`, exact pinned 52-char Accord contract ID, and native Linux x86-64 C/ctypes execution oracle)

## 1. Research Questions

1. **Syntax contrast (`current` vs Round 2 `mode`):** After adopting Round 2 `mode` (`paper/PROPOSALS/ode-mode-syntax.md` — implicit read-only parameters/arguments, hard-reserved `out`/`mut`/`in`, `vartime` and `vartime fn`, directional `vartime` variance, nominal `record` fields, braced `case` / `else { ... }`, and `~>` strong updates), does `mode` match or exceed `current` on strict pass rate, first-try pass rate, mean rounds to pass, and failed-turn count across 6 hard + Stage 9B tasks?
2. **Bottleneck-fix lift:** Comparing Crucible 35 against Crucible 34B (`results-crucible34b-ode2-syntax-hard.md`, 17/60 = 28.3% overall on the same 6 tasks), how much do the four toolchain fixes raise strict pass rate and reduce wasted debugging rounds?

## 2. Experimental Grid (60 Paired Cells)

- **Arms (2, semantically identical — lowering to the exact same `ode2_parse.FileAst`, machine code, and 52-char Accord contract ID):**
  1. `current`: Ode 2.0 as currently shipped (`&`/`&out`/`&mut`, `[T; N]`, `u64<lo..hi>`, `trace`, `struct`, `match`).
  2. `mode`: Round 2 `mode` syntax (implicit read-only mode, `out`/`mut`, `[N]T`/`[]T`, `u64 in lo..hi`, `vartime` / `vartime fn`, `record`, braced `case` / `else { ... }`, `~>`).
- **Models (5, dropping `mistralai/mistral-5-flash` and `openai/gpt-6.2-sol`, adding `anthropic/claude-fable-5.2` and `meta/muse-glimmer-1.5`):**
  1. `openai/gpt-6.2-astra`
  2. `anthropic/claude-fable-5.2`
  3. `google/gemini-helium`
  4. `meta/muse-glimmer-1.5`
  5. `anthropic/claude-haiku-5.5`
- **Tasks (6, scheduled longest-processing-time-first by task tier):**
  1. `zstd_huffman_literals` (`lzierzml643b...`, mixed `fn` + `zstd_huff_lib.ode`)
  2. `x25519` (`o4n5hagpni5c...`, pure constant-time crypto `fn`)
  3. `zstd_frame_decode` (`x2n7jqk6e45n...`, mixed `fn` + XXH64)
  4. `sym_join` (`2s5d663nrglk...`, pure `extern "C" vartime fn`, Stage 9B M4)
  5. `sval_intern` (`dxgztpz4cdgx...`, pure `extern "C" vartime fn`, Stage 9B M3)
  6. `ustar_file` (`x5w2xjlt3kjw...`, mixed `fn`, TAR parser)
- **Scheduling & Pairing:** Tasks execute in LPT tier order above so the longest cells start immediately across `--workers 12`. Within each task tier, models are deterministically shuffled via SHA-256 of `(seed, "model_in_tier", task, model)`, and each `(model, task)` block pairs `current` and `mode` in SHA-256 randomized order `(seed, "order", model, task)`.

## 3. Pre-Run Reference Verification (12 / 12 Verified Cold)

All 12 `(task, arm)` reference solutions were verified cold via `paper/EXPERIMENTS/c35_verify_refs.py` on x86-64 Linux (`ODE_PROOF_CACHE=0`, `--verifier both`, exact pinned Accord CID match across both arms, and native C/ctypes harness pass):

| Task | `current` CID (12-char) | `mode` CID (12-char) | `current` s | `mode` s | Native |
| --- | --- | --- | ---: | ---: | --- |
| `zstd_huffman_literals` | `lzierzml643b` | `lzierzml643b` | 17.20 | 17.04 | PASS |
| `x25519` | `o4n5hagpni5c` | `o4n5hagpni5c` | 10.16 | 10.12 | PASS |
| `zstd_frame_decode` | `x2n7jqk6e45n` | `x2n7jqk6e45n` | 3.70 | 3.81 | PASS |
| `sym_join` | `2s5d663nrglk` | `2s5d663nrglk` | 0.56 | 0.55 | PASS |
| `sval_intern` | `dxgztpz4cdgx` | `dxgztpz4cdgx` | 0.30 | 0.31 | PASS |
| `ustar_file` | `x5w2xjlt3kjw` | `x5w2xjlt3kjw` | 0.98 | 0.99 | PASS |

## 4. Strict Pass Criteria & Decision Rule

- A cell passes **strictly** if and only if within `<= 8` rounds the emitted single-file Ode program:
  1. Parses and elaborates cleanly under its assigned arm (`current` or Round 2 `mode`).
  2. Compiles, proves, and dual-verifies `shown` cold (`ODE_PROOF_CACHE=0`) under BOTH Lean 4 `odeverify` and independent Rust `ode-verify2`.
  3. Produces the exact pinned 52-char Accord contract ID.
  4. Passes the native Linux x86-64 C/ctypes execution oracle.
- **Migration gate:** Proceed with the single atomic repo-wide migration to Round 2 `mode` (`paper/PROPOSALS/ode-mode-syntax.md`) if `mode` achieves at least parity with `current` on strict pass rate with no elevated false-familiarity error rate and zero verifier/CID divergences. Any model-level or toolchain failures uncovered in transcripts will be catalogued before moving to Stage 9B M6.
