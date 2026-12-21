# Pre-Registration: Crucible 35B — Clean Apples-to-Apples Re-Test of `current` vs Round 2 `mode`

- **Pre-registered:** 2026-12-21 16:53 UTC (before any live model run)
- **Prior run:** [Crucible 35](results-crucible35-ode2-syntax-fixed.md) (`5a5c0eb1`, `26/60` = `43.3%`, migration gate held after transcript RCA found six concrete harness/elaborator defects A–F).
- **Deterministic seed:** `crucible35b-ode2-syntax-clean-20261221`
- **Runner:** `paper/EXPERIMENTS/run_c35_syntax.py` (`--workers 12`, LPT task scheduling, `--max-rounds 8`, `--effort medium`, `--answer-tokens 12288`, `temperature = 0.0`, `--seed crucible35b-ode2-syntax-clean-20261221`)
- **Grader:** `paper/EXPERIMENTS/c35_grade.py` (cold `ODE_PROOF_CACHE=0`, `--verifier both` Lean 4 `odeverify` + Rust `ode-verify2`, exact pinned 52-char Accord CID, native Linux x86-64 C/ctypes execution oracle, piped over `stdin`).

## 1. Exact Fixes Landed Between Crucible 35 and Crucible 35B

Every fix below is backed by causal dual-ISA regression tests (`test_syntax_variants.py` 5/5, `test_conditional_contracts.py` 14/14, `c35_verify_refs.py` 12/12, `test_ode2.py` 55/55 cold on both x86-64 Linux and AArch64 macOS):

1. **Bug A (`root_parser` exact line numbers & snippets on `mode`):** `lang/ode_unified.py`, `lang/ode_audit.py`, and `c35_grade.py` now compile `mode` directly from the verbatim `mode` file without re-printing to `current`, preserving exact original line numbers and `mode` source snippets in `PackProofError.format_diagnostic()`.
2. **Bug B (`FieldExpr` `vartime` in `syntax_variants.py`):** Reading a `vartime` field from a mixed or `out`-initialized `record` now respects the field's declared `vartime` mode instead of falsely demanding the whole record be `vartime`.
3. **Bug C (`out`-call cleanliness propagation & control-flow tracking in `syntax_variants.py`):** Local buffers/records initialized by `out` calls from `vartime` inputs now propagate `vartime`-cleanliness (matching `ode2_type.py:_update_out_arg_clean`), and `cur_vt` merges cleanly across `if`/`case`/`for`/`while`.
4. **Bug D (idempotent `vartime` inside `vartime fn` + `neutralize_diag` fix):** Explicit per-type `vartime` inside `vartime fn` is accepted idempotently (eliminating 8 wasted turns in Crucible 35), and `neutralize_diag` no longer emits `"read-only read-only"`.
5. **Bug E (`const` bindings in `vt_vars`):** Top-level `const` declarations are seeded into `vt_vars`.
6. **Bug F (cross-arm fixes):**
   - `lang/ode2_lower.py` desugars `ensures if C { result == A } else { result == B }` over buffer `spec fn`s directly into `ensures result == (if C { A } else { B })`.
   - `extract_code_block` handles open or nested Markdown code fences cleanly.
   - `grade_remote_or_local` pipes JSON over `stdin` to eliminate macOS OpenSSH ControlMaster `sendmsg: Message too long` infrastructure errors (tested cleanly up to 64 KiB).

## 2. Experimental Grid (Identical 60 Paired Cells)

- **Arms (2):** `current` vs Round 2 `mode` (identical AST, machine code, and 52-char Accord CID).
- **Models (5):** `openai/gpt-6.2-astra`, `anthropic/claude-fable-5.2`, `google/gemini-helium`, `meta/muse-glimmer-1.5`, `anthropic/claude-haiku-5.5`.
- **Tasks (6, LPT order):** `zstd_huffman_literals`, `x25519`, `zstd_frame_decode`, `sym_join`, `sval_intern`, `ustar_file`.
- **Pre-run reference verification:** `12/12` `(task, arm)` reference solutions verified cold on x86-64 Linux (`ODE_PROOF_CACHE=0`, `--verifier both`, verbatim `mode` files via `root_parser`, exact pinned CID match, native C/ctypes pass).

## 3. Decision Rule (Migration Gate)

- Proceed directly to the single atomic repo-wide migration to Round 2 `mode` (`paper/PROPOSALS/ode-mode-syntax.md`) if `mode` achieves at least parity with `current` on strict pass rate (`mode >= current` or paired McNemar indistinguishable with `mode` lower/equal on failed turns and zero verifier/CID divergences).
- Otherwise hold migration and report the clean apples-to-apples findings before changing repo syntax.
