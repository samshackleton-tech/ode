# Pre-Registration: Crucible 34 — Ode Surface Syntax Contrast (`current` vs `mode` vs `wirth`)

- **Date:** 2026-12-21 04:47 UTC
- **Run ID:** `crucible34-ode2-syntax`
- **Seed:** `crucible34-ode2-syntax-20261221`
- **Status:** Pre-registered before any live model run.

## 1. Question & Motivation

Ode's core semantics are Wirthian: deterministic 1-to-1 bare-metal lowering, no borrow-checking pass, no lifetimes, no general pointers, explicit disjoint parameter authority (`in`, `out`, `mut`), explicit local stack frames, and constant-time execution by default (`trace` marks values permitted to enter the execution trace). Today's Ode 2.0 surface syntax (`current`), however, wears a Rust-flavored skin (`&`, `&out`, `&mut`, `[T; N]`, `u64<lo..hi>`, `match`, `struct`).

Surface resemblance to another language helps only when the semantics match; when they differ, false resemblance can actively induce errors (such as hallucinating Rust `let mut`, `as u8`, `.len()`, lifetimes, or pattern destructuring). Crucible 34 measures this trade-off directly by holding Ode's AST, compiler, prover, Lean 4 `odeverify`, independent Rust `ode-verify2`, and native x86-64 `ctypes` oracle **100% identical** while varying only surface syntax across three arms.

## 2. Independent First-Principles Panel (No Familiarity Framing)

Before designing the alternative arms, six independent zero-history panelists (three Niklaus Wirth personas and three Graydon Hoare personas across `anthropic/claude-opus-5.5`, `openai/gpt-6.2-astra`, and `google/gemini-helium`) received only a syntax-neutral semantic specification of Ode and Accord, with no mention of familiarity or existing Ode syntax.

Their unanimous and near-unanimous design convergences directly define the two alternatives:

- **6/6** rejected `&` / `&out` / `&mut` pointer sigils and chose explicit capability mode keywords (`in`/`out`/`mut` or `IN`/`OUT`/`VAR`) on parameters, repeating `out` and `mut` at call sites.
- **6/6** rejected angle-bracket interval refinements (`u64<lo..hi>`) in favor of `u64 in lo..hi` (4/6) or bracketed intervals.
- **5/6** chose `+%`, `-%`, `*%` for wrapping arithmetic and `record` for flat product types.
- **4/6** put array/slice shape before element type (`[N]T`/`[]T` or `array[N] T`/`slice T`) and kept `trace` for the execution-trace boundary.
- **The single stylistic fork** was brace-delimited modern blocks (`{ ... }`, `fn`, `[N]T`) versus keyword-delimited Wirth structured blocks (`do ... end`, `proc`, `if ... then ... elsif ... else ... end`, `array[N] T`, `slice T`).

## 3. Three Syntax Arms (100% Identical Semantics & Contract IDs)

Every arm parses via `paper/EXPERIMENTS/syntax_variants.py` into the exact same `lang/ode2_parse.FileAst` and produces bit-for-bit identical canonical Accord `.acc` contract IDs on both x86-64 and AArch64. The table below summarizes the exact syntactic contrasts across the three arms.

| Construct | `current` (Ode 2.0 today) | `mode` (Hoare/Wirth consensus) | `wirth` (Modula-2 / Oberon structured) |
| --- | --- | --- | --- |
| Import | `use s = "f.ode"` | `use s = "f.ode"` | `import s = "f.ode"` |
| Routine / spec | `fn f(...) -> T`, `spec fn` | `fn f(...) -> T`, `spec fn` | `proc f(...): T`, `spec` |
| Product type | `struct S { a: u64, }` | `record S { a: u64, }` | `record S a: u64; end` |
| Parameter modes | `x: &[T]`, `y: &out [T; N]`, `z: &mut [T; N]` | `in x: []T`, `out y: [N]T`, `mut z: [N]T` | `in x: slice T`, `out y: array[N] T`, `mut z: array[N] T` |
| Call-site modes | `&x` / `x`, `&out y`, `&mut z` | `in x` / `x`, `out y`, `mut z` | `in x` / `x`, `out y`, `mut z` |
| Fixed / slice type | `[T; N]`, `[T]` | `[N]T`, `[]T` | `array[N] T`, `slice T` |
| Interval bound | `u64<lo..hi>` | `u64 in lo..hi` | `u64 in lo..hi` |
| Flat dispatch | `match x { 0 => {...}, 1 \| 2 => {...}, _ => {...} }` | `case x { 0 => {...} 1, 2 => {...} else => {...} }` | `case x of when 0 => ... when 1, 2 => ... else => ... end` |
| Blocks | `{ ... }` | `{ ... }` | `do ... end`, `if ... then ... elsif ... else ... end` |
| Frame local | `frame(x86_64) var p: Pair` | `frame(x86_64) var p: Pair` | `var p: Pair frame(x86_64)` |

Shared across all three arms: `=` binds definitions, `:=` mutates, `==`/`!=` compare, `+%`/`-%`/`*%` wrap, `trace` marks execution-trace permission, and `old(buf) with [idx: val]` expresses sparse mutable updates. Compiler and prover diagnostics are neutralized into the active arm's syntax before being shown to the model. Each arm receives a structurally identical 1-page reference guide (3,545 / 3,558 / 3,687 characters) containing the exact same worked example rendered into that arm's syntax.

## 4. Models (6 Total: 3 Baseline + 3 New December 2026 Models)

All six models are called through the shared `openrouter/openrouter_call.py` client (live `/api/v1/models` capability lookup, proactive `max_tokens = reasoning_headroom + answer_tokens` budgeting with `answer_tokens = 8192` and `reasoning_effort = "medium"` snapped to each model's supported efforts, automatic omission of rejected `temperature`, and bounded recovery from reasoning-starved `length` or empty `stop` replies). The table lists each model's group and role.

| Group | Model | Role |
| --- | --- | --- |
| Baseline (C19–C33) | `openai/gpt-6.2-astra` | Prior Ode 2.0 Crucible anchor |
| Baseline (C19–C33) | `openai/gpt-6.2-sol` | Prior Ode 2.0 Crucible anchor |
| Baseline (C19–C30) | `anthropic/claude-haiku-5.5` | Prior Ode 2.0 Crucible fast anchor |
| New (Dec 2026) | `google/gemini-helium` | Brand-new Gemini Helium |
| New (Dec 2026) | `mistralai/mistral-5-flash` | New open-weights Mistral 5 Flash |
| New (Dec 2026) | `deepseek/deepseek-v4.1-flash-1214` | New DeepSeek V4.1 Flash 1214 |

## 5. Tasks (4 Tasks, All Pre-Verified 3/3 Arms Cold on x86-64 & AArch64)

Each task directly exercises capability modes, arenas, records, interval refinements, dispatch, or oblivious constant-time execution. Before pre-registration, independent reference solutions for all four tasks verified cold (`ODE_PROOF_CACHE=0`, `--verifier both`, exact CID match, and native Linux x86-64 `ctypes` execution) across all three arms (`12/12` on x86-64 in 2.53 s and `12/12` on AArch64 in 1.60 s). The table lists each task's pinned 52-character BLAKE3-256 Accord contract ID and targeted constructs.

| Task | Pinned Accord Contract ID (`accord_<52>`) | Key Constructs Exercised |
| --- | --- | --- |
| `arena_hist` | `qzv3kxucfjxyzbhv5iygfdtha75fpiqbtcvqm3pg7xmbwhmaxheq` | 256 B aligned local stack mutable arena, `out` init helper, `mut` loop helper, sparse `with` update, `unroll`, slice |
| `tag_codec` | `gdvfzaqvahr3ua6j7nolew67yosfzzx7o3wgb4travdznfudmbsq` | Flat constant dispatch (`0`, `1`/`2`, `7`, fallback), `u64` interval refinement (`0..5`), `out` fixed output, slice |
| `ct_limbs` | `ctuud3omxyzowsltq5jrtjjeik7wfr7lgesm37qe5damwfrde6jq` | Oblivious (non-`trace`) constant-time 4-limb carry normalization, `struct`/`record`, `frame(x86_64)`, `out` record helper |
| `ring_vm` | `r6wxvmrsm2allhsfes4cg7o45xtqaqx6fja3wkm2i6qm5dj6guqa` | 4 KiB mutable byte arena interpreter, `mut` helper + loop invariant, flat opcode dispatch, sparse `with` updates, refinement |

## 6. Protocol, Grading & Primary Metrics

- **Design:** Full 6 × 3 × 4 factorial = **72 cells**, scheduled in deterministic SHA-256 order from seed `crucible34-ode2-syntax-20261221` with `workers = 6`.
- **Budget:** `max_rounds = 5` deterministic turns per cell (no wall-clock cell timeout).
- **Strict pass criterion:** Candidate must (1) parse strictly in its assigned arm, (2) compile and prove cold (`ODE_PROOF_CACHE=0`) with **both** Lean 4 `odeverify` and Rust `ode-verify2` returning `shown`, (3) match the exact pinned 52-char Accord contract ID, and (4) pass 34–39 deterministic + randomized native Linux x86-64 `ctypes` oracle cases.
- **Primary metrics:** Strict pass rate by arm (`current` vs `mode` vs `wirth`), first-try pass rate, mean rounds to pass, false-familiarity error count (`false_familiarity_rust`, `false_familiarity_assign`), arm-slip error count, per-model pass rate & cost/latency across the 3 baseline and 3 new models.

## 7. Pinned File Digests (BLAKE3-256)

The table pins the exact harness and specification files committed before launching live model calls.

| File | BLAKE3-256 |
| --- | --- |
| `paper/EXPERIMENTS/syntax_variants.py` | `ccd164bea22357b0d917bd172e534ab4c8310ae3b9f3749c8d68fa5a5719678d` |
| `paper/EXPERIMENTS/test_syntax_variants.py` | `31b70dccd2e8137e7a396473035c7695dfb592b2d49dd8f3435a9893d2dc6abf` |
| `paper/EXPERIMENTS/c34_grade.py` | `ed17d31b442dd00fd20df22206f18495b1e1579b5c5fef69a2427f871e2b6091` |
| `paper/EXPERIMENTS/run_c34_syntax.py` | `a413b9d2675204492155775f34a0b6ef9fef33c410b058217678354d77fa1910` |
| `paper/EXPERIMENTS/c34_tasks/arena_hist_spec.ode` | `8e46e0e201e1493a9f56422d2b2a2a64d2b562f26b99875fab92c5e8c907d5c1` |
| `paper/EXPERIMENTS/c34_tasks/tag_codec_spec.ode` | `2e1a378f425a0d5e91f2e848831a55393bc2bf45b0abb5df7e54f50b4bf8b499` |
| `paper/EXPERIMENTS/c34_tasks/ct_limbs_spec.ode` | `330af29dbb396caf3c96c0824db62bdff7eea836eb7add804fdc63db6eaf1165` |
| `paper/EXPERIMENTS/c34_tasks/ring_vm_spec.ode` | `81ea786fd07e51d8a2b5f8f019a70a31561d9e39dbc39e56dabe6c129a0b0e5d` |
