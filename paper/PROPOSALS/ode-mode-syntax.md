# Proposal: Mode-Based Surface Syntax for Ode & Accord (`mode`)

- **Date:** 2026-12-21
- **Status:** Revised after 4-auditor Dual-Wirth review; ready for design decision
- **Evidence:** 6-panelist Hoare+Wirth panel + [Crucible 34](../EXPERIMENTS/results-crucible34-ode2-syntax.md) (72 cells) + [Crucible 34B](../EXPERIMENTS/results-crucible34b-ode2-syntax-hard.md) (60 paired cells)

## 1. Motivation

Ode's core semantics are Wirthian: deterministic 1-to-1 bare-metal lowering, no borrow-checking pass, no lifetimes, no general pointers, static disjoint parameter authority (`in`, `out`, `mut`), explicit local stack frames, and constant-time execution by default (`trace` marks values permitted to enter the execution trace). Today's surface syntax borrows Rust's pointer/type skin (`&`, `&out`, `&mut`, `[T; N]`, `u64<lo..hi>`, `struct`, `match`), implying reference values, lifetimes, and algebraic pattern matching that Ode does not have.

Resemblance to another language helps only where the semantics agree. Migrating the surface syntax once before Stage 9B M3–M5 locks in more standalone `.acc` contracts is far cheaper than migrating later.

## 2. Independent Panel & Empirical Grounding

1. **First-principles panel (6 zero-history calls, no familiarity framing):** Three Niklaus Wirth and three Graydon Hoare personas (`anthropic/claude-opus-5.5`, `openai/gpt-6.2-astra`, `google/gemini-helium`) received only a syntax-neutral semantic specification:
   - **6/6** rejected `&` / `&out` / `&mut` pointer sigils and chose explicit mode keywords (`in` / `out` / `mut`) repeated at call sites.
   - **6/6** rejected angle-bracket interval refinements (`u64<lo..hi>`); 4/6 chose `u64 in lo..hi`.
   - **5/6** chose `+%` / `-%` / `*%` for wrapping arithmetic and `record` for flat product types.
   - **4/6** put array/slice shape before element type (`[N]T` / `[]T`) and kept `trace`.
   - **Single stylistic fork:** brace blocks (`mode`) vs `do ... end` blocks (`wirth`).
2. **Crucible 34 (72 cells, `$0.84`):** `mode` **24/24 (100.0%)**, 19/24 first-try, 6 failed turns, 0 parse errors vs `current` 23/24 (15/24, 13 failed turns) vs `wirth` 21/24 (16/24, 21 failed turns).
3. **Crucible 34B (60 paired cells, `$28.19`):** `mode` **9/30 (30.0%)**, 4.11 mean rounds, 196 failed turns, `$13.67` vs `current` 8/30 (26.7%), 4.75 mean rounds, 206 failed turns, `$14.52` (`mode_only = 1`, `current_only = 0`).
4. **Combined C34 + C34B (5 common models, 50 paired pairs):** `mode` **29/50 vs 28/50**, faster on 6 vs 4 both-pass pairs (18 ties), 200 vs 215 failed turns (`-7.0%`), `$13.93` vs `$14.80`, **0 false-familiarity hits** in `mode`.

*Honest scope of evidence:* McNemar `p = 1.0` on binary pass/fail shows these pilots do **not** establish a pass-rate gap on their own. The decision rests on design honesty (6/6 unanimous first-principles alignment); the pilots show zero familiarity penalty even on brand-new models (`gemini-helium`, `mistral-5-flash`).

## 3. Scope & Meter Impact (Corrected)

The proof **calculus** (`proof-core/Core.lean`), all soundness proofs (`proof-core/Sound*.lean`), and the `.statement` / `.proof` wire formats are **unchanged (+0 lines)**. By grep, `SoundLink.lean:30`, `SoundExec.lean:5866`, and `SoundExec.lean:6029` take `ExecRead.parseExecOcl` strictly as a hypothesis without unfolding its parser internals.

The **canonical `.acc` input readers and writers** *do* change in lockstep:
- Python front end & canonical printer: `lang/ode2_parse.py`, `lang/ode2_ocl.py`, `lang/ode_canon.py`, `lang/ode2_lower.py` (diagnostics; note `ode2_parse.py` holds `RefType` today — rename internally to `ModeType` with mode `"in"`/`"out"`/`"mut"`, or preserve `"ref"` only until the atomic cut replaces all callers).
- Two independent executable `.acc` readers: `proof-core/ExecRead.lean` (736 lines) and `proof-core/verify2-rs/src/exec_read.rs` (1,193 lines).
- Pure-Ode `.acc` lexer/parser: `examples/verifier/core/acc_{lex,parse}*.ode` (re-proved and re-identified in the same commit).

Meter 1 is roughly neutral (no new concepts; `struct`/`match` become `record`/`case`; `~>` is retained). Meter 2 is **+0 lines in `Core.lean` and `Sound*.lean`**, with a small symmetric parser edit in `ExecRead.lean` and `exec_read.rs`.

## 4. Exact Surface-Syntax Rules (LL(1), 1-to-1 AST)

| Construct | Current Ode 2.0 | Proposed `mode` Syntax |
| --- | --- | --- |
| Product type | `struct Fe[B: nat] { ... }` | `record Fe[B: nat] { ... }` |
| Parameter mode | `a: &[T]`, `b: &out [T; N]`, `c: &mut [T; N]` | `in a: []T`, `out b: [N]T`, `mut c: [N]T` |
| Strong refinement update | `f: &mut Fe[A] ~> Fe[B]` | `mut f: Fe[A] ~> Fe[B]` (`~>` kept; never `->`) |
| Call-site capability | `f(&a, &out b, &mut c)` | `f(in a, out b, mut c)` (strictly required where `&` was required; forbidden on scalars) |
| Fixed array & slice | `[T; N]`, `[T]` | `[N]T`, `[]T` |
| Interval refinement | `u64<lo..hi>`, `u64<lo..=hi>` | `u64 in lo..hi`, `u64 in lo..=hi` (simple bounds; loops stay `..` only) |
| Flat constant dispatch | `match x { 0 => { ... }, 1 \| 2 => { ... }, _ => { ... } }` | `case x { 0 => { ... } 1, 2 => { ... } else { ... } }` (no arm commas; no `=>` on `else`) |
| Stride keyword `step` | In `KEYWORDS` and `_DECL_SOFT_KW` (`ode2_parse.py:567,577`) | Removed from `KEYWORDS`; contextual identifier match only after loop upper bound (`for i in lo..hi step K`) |

Unchanged: `use alias = "file.ode"`, `fn` / `spec fn` / `inline fn` / `extern "C" fn` / `contract`, `{ ... }`, `=`, `:=`, `==`/`!=`, `+%`/`-%`/`*%`, `trace`, `align(N)`, `frame` / `frame(x86_64)` / `frame(arm64)`, `old(x)`, `with [i: v]`, `requires`/`ensures`/`decreases`/`reveal`/`stack(N)`/`needs`/`calling`, bitwise `&`, predicate `|`.

### Core Factored EBNF

```ebnf
Parameter = Ident ":" Type
          | ("in" | "out") Ident ":" Type
          | "mut" Ident ":" Type ["~>" Type] .
Argument  = ("in" | "out" | "mut") Place | Expr .
ArrayPref = "[" [Expr] "]" .
Bound     = IntLit | Ident | "(" Expr ")" .
ElemType  = ["trace"] Scalar ["in" Bound (".." | "..=") Bound] .
Type      = ArrayPref ElemType | ArrayPref Type | ElemType | NamedType .
CaseStmt  = "case" Expr "{" { CaseArm } [ "else" Block ] "}" .
CaseArm   = CaseLabel { "," CaseLabel } "=>" Block .
```

Key invariants enforced by the grammar:
1. **Hard-reserved mode words:** `in`, `out`, and `mut` are reserved identifiers (removed from `_DECL_SOFT_KW`). Forms like `out out: [32]u8` and `f(out - 1)` are syntax errors, eliminating all 2-token lookahead and call-site whitespace ambiguity. (Deterministic capture-free alpha-renaming during migration: `out -> dst`, `in -> src`, `mut -> acc`, adding `_1`, `_2` on collision.)
2. **Strict 1-to-1 `in`:** `in` is required at every by-address parameter and call argument where `&` appeared today, and forbidden on scalars and plain expressions. No silent `IdentExpr -> RefExpr` elaboration. *(Alternative noted in review below: omit `in` everywhere via type-directed checking if preferred later.)*
3. **Element-only `trace`:** `trace [N]T` and `trace []T` are syntax errors pointing to `[N]trace T` / `[]trace T`.
4. **Unambiguous strong update `~>`:** `->` means function return type only; `~>` remains the sole strong-update arrow on `mut` parameters.
5. **Simple interval bounds & `..=`:** `Bound` is limited to literal, identifier, or parenthesized expression so `-> u64 in 0..n {` never collides with `{`. `..=` stays valid in integer refinements (needed for `u64 in HIGH..=HIGH` where `HIGH = 2^64 - 1`, already tested in `lang/test_contract_bounds.py`) using longest-token lexing before `..`. Loops accept `..` only.
6. **`record` and `case` keywords:** Added to `KEYWORDS` (`struct` and `match` removed); repository audit confirmed zero existing `.ode`/`.acc` identifiers named `record` or `case` under `examples/` and `std/`. `case` forbids arm-separating commas, requires braced arms, checks duplicate labels and exhaustiveness (unchanged rules), and drops `=>` on `else { ... }`.
7. **`step` contextual:** Tested explicitly on `for i in lo..step step 2 { ... }`. (`unroll` has no `step` today and stays unchanged.)
8. **Canonical printer & Rust reader invariants:**
   - Never break a line before a type or before `[` in `with [...]`, preventing `LBrackNl` mismatches in `proof-core/verify2-rs/src/exec_read.rs:96`.
   - Keep `..=` / `=>` / `~>` explicitly documented as forbidden in `executable` blocks (or add `..=` identically in `ExecRead.lean` and `exec_read.rs` if ever needed).
   - Audit every `RefType` position (`FnType`, `proto`, `mixin`, `let`, `ode_canon.py`, `ode2_ocl.py`) before the cut so mode placement is total.
9. **Diagnostic improvement (independent of syntax):** Make `stack(N)` failure diagnostics print target, declared bound, computed frame size, and contributing callee/local breakdown (75 failed turns across C34+C34B were `stack` guesses).

### Side-by-Side Example (`sval_intern.ode` excerpt)

```ode
fn read_u32(in st: [4096]trace u8, off: trace u64 in 0..4093) -> trace u64
  ensures result == s.get_u32(st, off)
  stack(64)
  calling { preserves_all }
{
  let b0 = u64(st[off])
  let b1 = u64(st[off + 1])
  let b2 = u64(st[off + 2])
  let b3 = u64(st[off + 3])
  return b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
}

extern "C" fn sval_intern(mut st: [4096]trace u8, tag: trace u64, a: trace u64, b: trace u64, c: trace u64) -> trace u64 in 0..129
  ensures result == s.intern_id(old(st), tag, a, b, c), st == s.intern_arena(old(st), tag, a, b, c)
  stack(512)
{
  let n = read_u32(in st, 0)
  ...
}
```

## 5. Migration, Digest & Verification Plan

1. **Pre-migration tag & parked trees:** Record the pre-migration commit tag so historical `paper/EXPERIMENTS/` artifacts remain reproducible; note `examples/reading/receive.py:39` references `blake3-accord/checks` — keep `blake3-accord/` untouched unless Sam explicitly un-parks it, verifying `examples/reading/` independently.
2. **Token-preserving source converter vs canonical printer:** Extend `paper/EXPERIMENTS/syntax_variants.py` into a scope-aware, token/span-preserving source converter (preserving comments and hex literals) separate from `ode2_ocl.py`'s canonical printer. Emit an explicit `old_cid -> new_cid` manifest in dependency order (and note any `.statement` byte change where parameter names like `out` are renamed to `dst`).
3. **One atomic cut (TOOWTDI, no dual grammar):** Convert all active `.ode`/`.acc` files under `std/`, `lang/`, `proof-core/`, `examples/` (including `examples/verifier/core/acc_{lex,parse}*.ode`, re-proved and re-identified in the same commit), delete legacy `&`/`&out`/`&mut`/`[T; N]`/`u64<lo..hi>`/`struct`/`match` parses with direct migration hints, and update `docs/QUICKSTART.md`.
4. **Equivalence & negative gates (WH x86-64 + M6 arm64, `ODE_PROOF_CACHE=0`, `--verifier both`):**
   - Old-vs-new AST structural equality modulo declared alpha-renames across every converted file.
   - Byte-identical lowered machine code and frame layout on both ISAs before vs after the cut.
   - Canonical printer idempotence (`print(parse(print(x))) == print(x)`).
   - Lean `ExecRead` vs Rust `exec_read` agreement on all converted `.acc` files plus legacy-syntax rejection fixtures and newline-before-`[` fixtures.
   - Full suites: `lake build`, `cargo build+test --release`, `test_sound.py`, `test_hl_matrix.py`, `test_mutable_bytes.py`, `test_row.py`, `test_acc_parse.py`, `test_m3_cores.py`, and all `examples/` receipt tests.

## Dual-Wirth Review

A 4-auditor zero-history Niklaus Wirth review (`$0.8442`: `wirth_delta_opus`, `wirth_fresh_opus`, `wirth_delta_astra`, `wirth_fresh_astra` across `anthropic/claude-opus-5.5` and `openai/gpt-6.2-astra`) audited the initial draft. Initial verdicts: 3 `REVISE`, 1 `APPROVE WITH EDITS`. Every blocking finding is resolved above:

1. **Verifier scope & Meter 2 honesty (4/4):** Corrected the claim that `verify2-rs/` was untouched; explicitly listed `proof-core/ExecRead.lean` (736 lines), `proof-core/verify2-rs/src/exec_read.rs` (1,193 lines), and `examples/verifier/core/acc_{lex,parse}*.ode`, while confirming by grep that `SoundLink.lean:30` and `SoundExec.lean:5866,6029` treat `ExecRead.parseExecOcl` strictly as a hypothesis (`Core.lean` and `Sound*.lean` delta = 0).
2. **Hard-reserve `in` / `out` / `mut` (4/4):** Eliminated soft-name 2-token lookahead (`out out: [32]u8`) and call-site whitespace ambiguity (`f(out - 1)`, `f(out(x))`, `f(out[i])`); adopted capture-free deterministic renaming (`out -> dst`, `in -> src`, `mut -> acc`).
3. **Explicit `in` vs omitted `in` (3/4 vs 1/4):** Adopted the 3/4 strict 1-to-1 rule (`in` required wherever `&` appeared today, forbidden on scalars and bare expressions — zero silent elaboration). Noted `wirth_fresh_opus`'s alternative (omit `in` everywhere via type-directed checking so `in` means interval membership only) for explicit decision if preferred.
4. **Keep `~>` for strong update (3/4 vs 1/4):** Rejected overloading `->` inside `mut f: Fe[A] -> Fe[B]` (visual and `FnType` clash); kept `~>` and dropped the false Meter 1 shrinkage claim.
5. **Element-only `trace` & simple interval bounds (4/4):** Forbade `trace [N]T` / `trace []T` in the grammar; restricted `Bound` to literal, identifier, or parenthesized expression. Retained `..=` only in refinements (required for `u64 in HIGH..=HIGH` in `lang/test_contract_bounds.py`; loops remain `..` only).
6. **`case`, `KEYWORDS`, and `step` (4/4):** Removed arm-separating commas and `else =>`; specified `else { ... }`, `record`/`case` in `KEYWORDS` (0 colliding identifiers in `examples/` and `std/`), corrected `step`'s existing `_DECL_SOFT_KW` status, and required `for i in lo..step step 2` test coverage.
7. **`LBrackNl`, `..=`/`=>`/`~>`, `RefType` audit, `blake3-accord` ref, and equivalence gates (all raised by Delta + Fresh):** Added canonical-printer no-break-before-type/`[` invariant, checked `examples/reading/receive.py:39`, separated token-preserving source converter from canonical printer, added `old_cid -> new_cid` manifest, and required AST-equality, lowered-byte-identity, printer-idempotence, and Lean/Rust negative-fixture gates.
8. **Optional follow-ups noted (deferred to keep this cut minimal):** `wirth_fresh_opus` also proposed changing `stack(64)` to `stack 64` and narrowing `_DECL_SOFT_KW`; `wirth_fresh_astra` proposed `to` instead of `~>` and omitting `=>` in `case` arms (`0 { ... }`). Left out of this minimal cut to avoid gratuitous churn; `stack(N)` diagnostic enrichment is included as an independent toolchain fix.
