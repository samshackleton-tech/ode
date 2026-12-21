# Pre-Registration: Crucible 34B — Hard + Real Stage 9B Ode Syntax Contrast (`current` vs `mode`)

- **Date:** 2026-12-21 05:15 UTC
- **Run ID:** `crucible34b-ode2-syntax-hard`
- **Seed:** `crucible34b-ode2-syntax-hard-20261221`
- **Prior run:** [`results-crucible34-ode2-syntax.md`](results-crucible34-ode2-syntax.md) (`mode` 24/24, 19/24 first-try, 6 failed turns vs `current` 23/24, 15/24 first-try, 13 failed turns vs `wirth` 21/24, 16/24 first-try, 21 failed turns)
- **Status:** Pre-registered before any live model run.

## 1. Question & Motivation

Crucible 34 gave a clean directional signal favoring `mode` (no `&` pointer sigils, `in`/`out`/`mut` capability modes repeated at call sites, `[N]T`/`[]T` shape-before-element, `u64 in lo..hi`, `record`, `case`), but its four tasks were near ceiling (`68/72`). Crucible 34B removes `wirth` and `deepseek/deepseek-v4.1-flash-1214` to concentrate all statistical power on the live **`current` vs `mode`** decision across:

1. **Four hard previously benchmarked Crucible 31/32 tasks** (ranging from 4.2% to 93.8% prior pass rate), AND
2. **Two brand-new real Stage 9B `ode-verify-ode` components** we will reuse directly in `examples/verifier/core/` (`sym_join` for M4 symbolic-execution 16-register join, and `sval_intern` for M3 128-slot `SVal`/`SExpr` DAG interning).

## 2. Two Syntax Arms (100% Identical Semantics & Accord Contract IDs)

Every arm parses via `paper/EXPERIMENTS/syntax_variants.py` into the exact same `lang/ode2_parse.FileAst` and produces bit-for-bit identical canonical Accord `.acc` contract IDs. Compiler and prover diagnostics are neutralized into the active arm's syntax before being shown to the model. Both arms receive symmetric 4.1 KiB reference guides (4,140 vs 4,146 chars).

| Construct | `current` | `mode` |
| --- | --- | --- |
| Product type | `struct S { a: u64, }` | `record S { a: u64, }` |
| Parameter modes | `x: &[T]`, `y: &out [T; N]`, `z: &mut [T; N]` | `in x: []T`, `out y: [N]T`, `mut z: [N]T` |
| Call-site modes | `&x` / `x`, `&out y`, `&mut z` | `in x` / `x`, `out y`, `mut z` |
| Fixed / slice type | `[T; N]`, `[T]` | `[N]T`, `[]T` |
| Interval bound | `u64<lo..hi>` | `u64 in lo..hi` |
| Flat dispatch | `match x { 0 => {...}, 1 \| 2 => {...}, _ => {...} }` | `case x { 0 => {...} 1, 2 => {...} else => {...} }` |

## 3. Models (5 Total, `deepseek/deepseek-v4.1-flash-1214` Excluded)

All calls route through `servil-software-factory/ops` `openrouter/openrouter_call.py` with `answer_tokens = 12288`, `reasoning_effort = "medium"` (snapped per model), and bounded automatic recovery from reasoning-starved `length` or empty `stop` replies.

- `openai/gpt-6.2-astra` (baseline C19–C33)
- `openai/gpt-6.2-sol` (baseline C19–C33)
- `anthropic/claude-haiku-5.5` (baseline C19–C30)
- `google/gemini-helium` (new Dec 2026)
- `mistralai/mistral-5-flash` (new Dec 2026)

## 4. Tasks (6 Total — All 12/12 Reference Pairs Verified Cold Before Launch)

All 12 `(task, arm)` reference solutions passed cold (`ODE_PROOF_CACHE=0`, Lean 4 `odeverify` + Rust `ode-verify2` both `shown`, exact pinned 52-char Accord CID match, and native Linux x86-64 C harness / `ctypes` oracle) before pre-registration. The table lists each task's source, pinned contract ID, and prior difficulty or role.

| Task | Pinned Accord Contract ID (`accord_<52>`) | Origin / Prior Pass Rate | Verification Time |
| --- | --- | --- | ---: |
| `sym_join` | `2s5d663nrglkwbgodikc2demizadfyerbxatthzl2zgxlrs5spva` | New: Stage 9B M4 16-reg join (4 KiB arena) | 0.51 s |
| `sval_intern` | `dxgztpz4cdgxwklruqbtembfq5mjd4smhlzj6zms56okmksds4iq` | New: Stage 9B M3 128-slot SVal intern table | 0.28 s |
| `ustar_file` | `x5w2xjlt3kjw3tmt5qzxhsze7nvglwyqtv4mli5ptea2ogoqwcjq` | C32: 13/16 (81.2%) | 0.90 s |
| `zstd_frame_decode` | `x2n7jqk6e45n5ftjauhqc7svo2erks3kkbqckddg2cojx6753u2a` | C31: 21/24 (87.5%), C32: 15/16 (93.8%) | 3.74 s |
| `x25519` | `o4n5hagpni5crat3xjqy4lnz5y3dkcafrxsvnwkjgth2bd7f2i6q` | C31: 10/24 (41.7%), C32: 6/16 (37.5%) | 10.02 s |
| `zstd_huffman_literals` | `lzierzml643b5wpyq3gupphgbi2ommitfpaumew2srjkexbui2qq` | C31: 1/24 (4.2%), C32: 1/16 (6.2%) | 17.08 s |

## 5. Protocol & Metrics

- **Design:** Full 5 × 2 × 6 = **60 cells**, paired inside every `(model, task)` block with SHA-256 randomized arm order (`seed = crucible34b-ode2-syntax-hard-20261221`, `workers = 6`).
- **Budget:** `max_rounds = 8` deterministic turns per cell (no wall-clock cell timeout).
- **Strict pass criterion:** (1) Strict arm-specific parse, (2) cold `ODE_PROOF_CACHE=0` dual-verifier `shown` (`odeverify` + `ode-verify2`), (3) exact pinned 52-char Accord CID match, and (4) native Linux x86-64 C harness (existing 4 tasks) or 40–133 trial `ctypes` oracle (new 2 tasks).
- **Secondary output:** Winning `sym_join` and `sval_intern` candidate sources are preserved in the run transcripts for direct reuse in `examples/verifier/core/` (Stage 9B M3/M4).
- **Primary metrics:** Strict pass rate, first-try pass rate, mean rounds to pass, paired `(model, task)` discordance (`current` only vs `mode` only), false-familiarity turns, proof/register/stack/parse turns, and total cost/latency.

## 6. Pinned File Digests (BLAKE3-256)

The table pins the harness and new task specification files committed before live runs.

| File | BLAKE3-256 |
| --- | --- |
| `paper/EXPERIMENTS/syntax_variants.py` | `1cee7804dc1f560688484c330cc282bbfa84791f48cd3f3bf78efea517608411` |
| `paper/EXPERIMENTS/c34b_grade.py` | `657ba25f3ba0ad0e853bf126383888096eef724aefc864f20aad8b188ada77ec` |
| `paper/EXPERIMENTS/run_c34b_syntax.py` | `20d89e1b64f071148fd4b174527e38e3fefe025aadedda453b287ef73445457e` |
| `paper/EXPERIMENTS/c34b_verify_refs.py` | `85f86ad7de54da38d61f71def40f435939947c2b2c8b69f728c7d0ad7da05fe0` |
| `paper/EXPERIMENTS/c34b_tasks/sym_join_spec.ode` | `2af16c0210cbeccfa794a21ac3d772f84b41f8d0efc9b1d1bf6abfd487f3c9bd` |
| `paper/EXPERIMENTS/c34b_tasks/sval_intern_spec.ode` | `ba1c3b077ae5a44a304a90cdac743cf44e7aed038ebc9f944288972f26e135f7` |
