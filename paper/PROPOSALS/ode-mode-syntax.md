# Proposal: Mode-Based Surface Syntax & `vartime` for Ode & Accord (`mode`)

- **Date:** 2026-12-21
- **Status:** Revised after Round 1 (4 auditors, `$0.8442`) + Round 2 (2 auditors, `$0.3358`) Dual-Wirth reviews; ready for empirical validation (Crucible 35) and atomic migration
- **Evidence:** 6-panelist Hoare+Wirth syntax panel + 6-panelist Hoare+Wirth naming panel (`$0.1591`) + [Crucible 34](../EXPERIMENTS/results-crucible34-ode2-syntax.md) (72 cells) + [Crucible 34B](../EXPERIMENTS/results-crucible34b-ode2-syntax-hard.md) (60 paired cells)

## 1. Motivation

Ode's core semantics are Wirthian: deterministic 1-to-1 bare-metal lowering, no borrow-checking pass, no lifetimes, no general pointers, static disjoint parameter authority (`out`, `mut`, and unmarked read-only), explicit local stack frames, and fail-closed side-channel exclusion by default. Today's surface syntax has two semantic mismatches:

1. **Rust pointer/type skin (`&`, `&out`, `&mut`, `[T; N]`, `u64<lo..hi>`, `struct`, `match`)** visually implies reference values, lifetimes, and algebraic pattern matching that Ode does not have.
2. **The word `trace` and per-type boilerplate:** `trace` reads as an imperative verb ("record/log everywhere this value goes") rather than an adjective permitting observable execution dependence. Empirically across `examples/`, kept-out-of-trace is the common case in crypto (`b3stdin`: 88.4% default, 11.6% marked), while parsers/decoders/verifiers mark 90.2%–100.0% of sites (`3,259` repeated `trace` tokens across `gate`, `decode`, `arith`, and `verifier/core`).

## 2. Independent Panels & Empirical Grounding

1. **Syntax panel (6 zero-history Hoare+Wirth calls, no familiarity framing):** 6/6 rejected `&`/`&out`/`&mut` and `u64<lo..hi>`; 5/6 chose `+%`/`-%`/`*%` and `record`; 4/6 chose `[N]T`/`[]T`; brace blocks (`mode`) vs `do ... end` (`wirth`) was the sole fork.
2. **Naming panel (6 zero-history Hoare+Wirth calls, `$0.1591`, forbidding `trace`, `public`, `secret`, `sensitive`, `open`, `hidden`, `trust`, `tainted`):**
   - **4/6** chose **`vartime`** (established systems/crypto adjective, 7 chars, natural on both types `vartime u64` and headers `vartime fn`; the Language Report defines `vartime` explicitly as permitting dependence in the full observable execution trace — branches, indices, shifts, addresses, and timing).
   - **6/6 unanimous** rejected mixed opt-out inside `vartime fn`: keep **one** keyword; any function touching even one value kept out of the trace stays a plain `fn` with per-type `vartime` marks on exceptions.
3. **Crucible 34 (72 cells, `$0.84`):** `mode` **24/24 (100.0%)**, 19/24 first-try, 6 failed turns, 0 parse errors vs `current` 23/24 (15/24, 13 failed turns) vs `wirth` 21/24 (16/24, 21 failed turns).
4. **Crucible 34B (60 paired cells, `$28.19`):** `mode` **9/30 (30.0%)**, 4.11 mean rounds, 196 failed turns, `$13.67` vs `current` 8/30 (26.7%), 4.75 mean rounds, 206 failed turns, `$14.52` (`mode_only = 1`, `current_only = 0`, 0 false-familiarity hits). Combined 50 matched pairs: `29/50` vs `28/50`, `200` vs `215` failed turns (`-7.0%`). *Scope note:* McNemar `p = 1.0` on binary pass/fail alone does not prove a pass-rate separation; the choice rests on design honesty with zero familiarity penalty.

## 3. Scope & Meter Impact

The proof **calculus** (`proof-core/Core.lean`), all soundness proofs (`proof-core/Sound*.lean`), and the `.statement` / `.proof` wire formats are **unchanged (+0 lines)**. By grep, `SoundLink.lean:30` and `SoundExec.lean:5866,6029` take `ExecRead.parseExecOcl` strictly as a hypothesis.

Because canonical `.acc` prints **per-type `vartime` only** (expanding `vartime fn` in `ode2_type.py` before canonical printing), the three `.acc` readers require only a direct token/production update (`&`/`[T; N]`/`u64<lo..hi>`/`trace` → implicit read-only/`out`/`mut`, `[N]T`, `u64 in lo..hi`, `vartime`), with zero header-expansion logic:
- Python front end & canonical printer: `lang/ode2_parse.py`, `lang/ode2_type.py`, `lang/ode2_ocl.py`, `lang/ode_canon.py`, `lang/ode2_lower.py`.
- Two independent executable `.acc` readers: `proof-core/ExecRead.lean` (736 lines) and `proof-core/verify2-rs/src/exec_read.rs` (1,193 lines).
- The reader of `.acc` in Ode itself, today `examples/verifier/core/fn_{tokens,contract}.ode` (proved again and renamed in the same commit).

Meter 1 shrinks slightly (`in` has one uniform meaning — interval membership — and `trace` becomes `vartime` with one source header modifier `vartime fn`). Meter 2 is **+0 lines in `Core.lean` and `Sound*.lean`**, plus the symmetric parser update in `ExecRead.lean` and `exec_read.rs`.

## 4. Exact Surface-Syntax Rules (LL(1), Deterministic Elaboration)

| Construct | Current Ode 2.0 | Proposed `mode` Syntax |
| --- | --- | --- |
| Product type | `struct Fe[B: nat] { ... }` | `record Fe[B: nat] { ... }` |
| Read-only parameter (scalar or aggregate) | `a: &[T]`, `x: u64` | `a: []T`, `x: u64` (**implicit `in`** — read-only unmarked everywhere) |
| Write-authority parameter | `b: &out [T; N]`, `c: &mut [T; N]` | `out b: [N]T`, `mut c: [N]T` (`out`, `mut` hard-reserved) |
| Strong refinement update | `f: &mut Fe[A] ~> Fe[B]` | `mut f: Fe[A] ~> Fe[B]` (`~>` kept; never `->`) |
| Call-site authority | `f(&a, &out b, &mut c)` | `f(a, out b, mut c)` (read-only unmarked; `out` and `mut` required) |
| Fixed array & slice | `[T; N]`, `[T]` | `[N]T`, `[]T` |
| Interval refinement | `u64<lo..hi>`, `u64<lo..=hi>` | `u64 in lo..hi`, `u64 in lo..=hi` (simple bounds; loops stay `..` only) |
| Side-channel permission (per type) | `trace u64`, `[N]trace u8` | `vartime u64`, `[N]vartime u8` (element-only; `vartime [N]T` forbidden) |
| Side-channel permission (whole function) | *(repeated on every type)* | `vartime fn f(...)`, `extern "C" vartime fn f(...)`, `vartime inline fn f(...)` (no mixed opt-out) |
| Flat constant dispatch | `match x { 0 => { ... }, 1 \| 2 => { ... }, _ => { ... } }` | `case x { 0 => { ... } 1, 2 => { ... } else { ... } }` (no arm commas; no `=>` on `else`) |
| Stride keyword `step` | Contextual (`00ce943d`) | Already contextual in `for i in lo..hi step K` only |

Unchanged: `use alias = "file.ode"`, `fn` / `spec fn` / `inline fn` / `extern "C" fn` / `contract`, `{ ... }`, `=`, `:=`, `==`/`!=`, `+%`/`-%`/`*%`, `align(N)`, `frame` / `frame(x86_64)` / `frame(arm64)`, `old(x)`, `with [i: v]`, `requires`/`ensures`/`decreases`/`reveal`/`stack(N)`/`needs`/`calling`, bitwise `&`, predicate `|`.

### Core Factored EBNF

```ebnf
FnHead    = [ "extern" StrLit ] [ "vartime" ] "fn" Ident "(" [ ParamList ] ")"
          | [ "vartime" ] "inline" "fn" Ident "(" [ ParamList ] ")" .
SpecHead  = "spec" "fn" Ident "(" [ SpecParamList ] ")" "->" Type .
FnType    = [ "vartime" ] "fn" "(" [ TypeParam { "," TypeParam } ] ")" [ "->" Type ] .
TypeParam = [ "out" | "mut" ] Type .
Parameter = [ "out" ] Ident ":" Type
          | "mut" Ident ":" Type [ "~>" Type ] .
Argument  = ( "out" | "mut" ) Place | Expr .
ArrayPref = "[" [ Expr ] "]" .
Bound     = IntLit | Ident | "(" Expr ")" .
ElemType  = [ "vartime" ] Scalar [ "in" Bound ( ".." | "..=" ) Bound ] .
Type      = ArrayPref Type | ElemType | NamedType .
CaseStmt  = "case" Expr "{" { CaseArm } [ "else" Block ] "}" .
CaseArm   = CaseLabel { "," CaseLabel } "=>" Block .
```

### Exact Elaboration & Type Rules

1. **Implicit read-only mode (`in` is never a mode token):**
   - Ode has only `nat` type indices (never type variables), so every executable parameter type in `fn`, `inline fn`, `extern "C" fn`, `contract`, `proto`, `mixin`, and `FnType` classifies groundly as scalar (`u8`, `u16`, `u32`, `u64`, `bool`, `u32x4`, `u32x16`, with or without `vartime` and interval/predicate refinements) or aggregate (`[N]E`, `[]E`, or `record`).
   - An unmarked scalar parameter is passed by value; an unmarked aggregate parameter is passed read-only by address (`const` pointer in `extern "C"`; `out`/`mut` parameters are non-`const` pointers in `extern "C"`). Every unmarked parameter is an immutable binding inside the body.
   - At call sites, `ode2_type.py` resolves the callee's formal (including `use` imports, forward calls, instantiated `proto`/`mixin` members, and expected `FnType` for `inline fn` lambdas) before elaborating actuals: unmarked aggregate actuals elaborate to read-only address arguments (rejecting non-place temporaries) and participate in static disjointness against every `out`/`mut` argument (`f(a, mut a)` rejected; `f(a[0], mut a)` accepted because `a[0]` is a pre-evaluated scalar).
   - `out` and `mut` are hard-reserved (`in` stays reserved for intervals and `for`/`unroll` loops; removed from `_DECL_SOFT_KW`). Migration capture-freely renames any colliding binders (`out -> dst`, `mut -> acc`, `in -> src` if any soft-kw binder exists, `_1`/`_2` on collision).
   - `old(p)` remains legal only on `mut` parameters (rejected on unmarked read-only parameters with hint "`p` is read-only; write `p`", and rejected on `out` parameters).

2. **Directional `vartime` rules & `vartime fn`:**
   - Let `VT <= KO` mean a `vartime` scalar leaf may supply a kept-out-of-trace (`KO`) expectation, never the reverse:

| Position | Direction | Rule (checked per scalar leaf) |
| --- | --- | --- |
| Read-only actual (scalar or aggregate) | caller → callee | actual ≤ formal |
| `out` actual | callee → caller | formal ≤ actual (writing `KO` into a `vartime` destination is REJECTED) |
| `mut` actual (entry and `~>` exit) | both | actual == formal (invariant) |
| Return value / binding / store | producer → consumer | producer ≤ consumer (never relabel a `KO` call result as `vartime`) |

   - The same table governs `FnType` / `inline fn` lambda / `proto` member compatibility.
   - **`vartime fn` expansion:** marks every written scalar and array/slice element type in the function's parameters (including both sides of `~>`), return type, explicitly typed locals (`let x: T`, `var x: T`), and loop indices as `vartime`. Inferred locals (`let n = f(...)`) keep `f`'s inferred mode (fail-closed if `f` returns `KO`). Nested `inline fn` lambdas keep their own signature.
   - **No mixed opt-out & redundancy rejection:** explicit per-type `vartime` on a header-expanded site and `reveal` inside a `vartime fn` are rejected with a hint (`already vartime`).
   - **Nominal `record` fields:** `vartime` is permitted on scalar fields and array/slice element fields inside `record` declarations (`record R { len: vartime u64, key: [32]u8 }`). `vartime fn` never rewrites a nominal `record`'s field modes (`vartime R` / `vartime Fe[B]` is a syntax error with hint "mark the fields in `record R`"). Reading a `KO` field inside a `vartime fn` yields a `KO` value (branching/indexing on it is rejected).
   - **`spec fn`:** separate `SpecHead` production — `vartime` on or inside `spec fn` is rejected, mathematical parameters never acquire address modes, and spec calls in `requires`/`ensures` compare underlying mathematical types (mode-neutral).
   - **Modifier order:** `FnHead` forbids `extern "C" inline fn`; parser hints diagnose transposed `vartime extern "C" fn` and `inline vartime fn`.
   - **Canonical `.acc`:** prints per-type `vartime` only (`vartime fn` is expanded in `ode2_type.py` before canonical printing), keeping `ExecRead.lean`, `exec_read.rs`, and the reader in Ode free of header-expansion logic.

3. **Intervals, `case`, and reader invariants:**
   - `Bound = IntLit | Ident | "(" Expr ")"` (error hint suggests `(s.MAX)` for dotted constants; lexer keeps `..` distinct from `.` after identifiers). `..=` stays valid in integer refinements (`u64 in HIGH..=HIGH`); loops accept `..` only.
   - `record`, `case`, `vartime` added to `KEYWORDS` (`struct`, `match`, `trace` removed; 0 colliding identifiers in `examples/` and `std/`). `case` uses braced arms without arm-separating commas and `else { ... }` without `=>`.
   - Canonical printer never breaks a line before a type or before `[` in `with [...]` (preserving `LBrackNl` invariants in `verify2-rs/src/exec_read.rs:96`).

### Side-by-Side Example (`sval_intern.ode`)

```ode
// Pure parser/verifier helper: zero per-type boilerplate, zero pointer sigils
vartime fn read_u32(st: [4096]u8, off: u64 in 0..4093) -> u64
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

extern "C" vartime fn sval_intern(mut st: [4096]u8, tag: u64, a: u64, b: u64, c: u64) -> u64 in 0..129
  ensures result == s.intern_id(old(st), tag, a, b, c), st == s.intern_arena(old(st), tag, a, b, c)
  stack(512)
{
  let n = read_u32(st, 0)
  ...
}
```

```ode
// Crypto kernel: fail-closed default, only length/counter marked `vartime`
fn compress_block(out cv_out: [8]u32, cv_in: [8]u32, block: [64]u8, block_len: vartime u32)
  ensures cv_out == b3.compress(cv_in, block, block_len)
  stack(128)
{ ... }
```

## 5. Rollout & Verification Plan

1. **Empirical gate first (Crucible 35):** Validate the exact `mode` (`implicit in` + `vartime` / `vartime fn`) syntax head-to-head against `current` on the 6 hard + Stage-9B tasks (LPT-scheduled, `--workers 12`, 5-model panel including `anthropic/claude-fable-5.2` and `meta/muse-glimmer-1.5`) after landing all four toolchain bottleneck fixes.
2. **Atomic TOOWTDI migration:** Tag pre-migration commit; run token/span-preserving converter across `std/`, `lang/`, `proof-core/`, `examples/` (updating `ExecRead.lean`, `exec_read.rs`, `acc_{lex,parse}*.ode`, `docs/QUICKSTART.md`, emitting an `old_cid -> new_cid` manifest, leaving historical `paper/EXPERIMENTS/` and parked `blake3-accord/` untouched).
3. **Equivalence & negative gates (WH x86-64 + M6 arm64, `ODE_PROOF_CACHE=0`, `--verifier both`):** AST equality modulo declared renames, byte-identical lowered `.text` on both ISAs, canonical printer idempotence, Lean/Rust `ExecRead` agreement on positive + legacy-rejection + newline-before-`[` fixtures, plus directional `vartime` (`fill(out vt_buf)` rejected), disjointness (`f(a, mut a)` rejected, `f(a[0], mut a)` accepted), nominal `record` field, `spec fn`, and `Bound` fixtures.

## Dual-Wirth Review

- **Round 1 (`$0.8442`, 4 zero-history auditors across `anthropic/claude-opus-5.5` and `openai/gpt-6.2-astra`):** Resolved all 8 blocking findings on honest verifier scope (`ExecRead.lean` + `exec_read.rs` + `acc_{lex,parse}*.ode`), hard-reserved modes, retained `~>`, element-only permission placement, braced `case` / `else { ... }`, contextual `step` (already landed in `00ce943d`), `LBrackNl`, and equivalence gates.
- **Round 2 (`$0.3358`, 2 zero-history delta auditors `mode2_delta_opus` and `mode2_delta_astra` on `implicit in` + `vartime` / `vartime fn`):** Both flagged `REVISE`; every blocking finding is resolved above:
  1. **Directional `vartime` call table (2/2 blocking):** Fixed the one-way rule that would have allowed `out` kept-out writes into a `vartime` destination (`out` contravariant, `mut` invariant, read-only & return covariant; inferred locals never relabel a kept-out call result).
  2. **Canonical `.acc` per-type `vartime` only (Opus A7 blocking):** Dropped `vartime contract` from canonical `.acc` so `ExecRead.lean`, `exec_read.rs`, and `acc_parse.ode` require zero header-expansion or canonicality-rejection logic — just a 1-token rename `trace -> vartime`.
  3. **Nominal `record` fields & `spec fn` (2/2 blocking):** Stated explicitly that `vartime fn` never rewrites `record` field modes (fields declare `vartime` at the `record` declaration; `vartime R` rejected with hint) and gave `spec fn` its own mode-neutral production with no `vartime` and no address-mode elaboration.
  4. **Factored `FnHead` & `FnType` EBNF (2/2):** Excluded `extern "C" inline fn`, added transposition hints, added `FnType` grammar, extended redundancy rejection to `reveal` inside `vartime fn`, and clarified nested lambda scope.
  5. **Implicit read-only elaboration & disjointness (2/2 blocking):** Noted Ode has only `nat` indices (ground classification), stated unmarked parameters are immutable, required callee-resolved elaboration and read-only aggregate disjointness (`f(a, mut a)` rejected, `f(a[0], mut a)` accepted), documented `extern "C"` ABI and `Bound` dotted-name hint, and verified `old(p)` remains restricted to `mut` parameters.
