# Proposal: First-Class Definedness Facts and Region-Length Trace Agreement

**Status:** Draft (for review before modifying `proof-core/Core.lean`, `Sound*.lean`, and `verify2-rs`)
**Origin:** Step-2 Two-Way Wirth Audit (Arms 2A Delta-Aware + 2B Fresh-Whole-Language Cold-Room) after Commit 188.

## 1. Motivation

Two independent zero-history Wirth audits converged on two structural simplifications that shrink the verifier's conceptual surface while making contracts more general and less repetitive:

1. **Contextual flag plumbing for `t hold` (`holdOk`, `isByte`, `V (Sym × Bool)`):**
   - Today, whether a deferred spec call `c` may be held as a non-negative integer row (and optionally bounded by `≤ 255`) is threaded through `evalSExprMode`, `heldForWith`, `openCallWith`, and `evalSExprWith` via two boolean flags (`holdOk`, `isByte`) and a paired return type `V (Sym × Bool)`.
   - Both audit arms noted that this encodes a *property of a call* (known defined non-negative integer, optionally a byte) as a *position-dependent traversal flag*, requiring ad-hoc resets on sub-expressions and parallel plumbing in Lean and Rust.
2. **Repetitive `trace depends on n` for buffer lengths:**
   - Every function taking a variable-length buffer (`a: n bytes, n: number`) must repeat `trace depends on n` even though the trace-equivalence theorem already assumes matching region lengths between two runs.
   - Authors frequently hit avoidable trace refusals on loop bounds `i < n` simply because `n` was omitted from `trace depends on`, adding boilerplate without strengthening the security property.

## 2. Proposed Changes

### Part A — First-Class Definedness & Bounds Fact (`SFact.defined`)
- Add `SFact.defined (c : SCall) (isByte : Bool)` to `SFact` in `Core.lean` (and the matching variant in `verify2-rs`), with semantics:
  - `evalDef ... c` evaluates to a non-negative integer (and `≤ 255` when `isByte = true`).
- **Producers:**
  1. Verified callee `returns` postcondition (`symCallPlain`) records `SFact.defined c false` for the callee's return call when its return expression is a defined call.
  2. Frame byte-run reads (`symLoadFrameRun`) and byte-indexed `def` openings record `SFact.defined c true`.
  3. Opening a `def` (`openCallWith`) that reduces `c` to a tail call `c'` propagates `SFact.defined c ib → SFact.defined c' (ib || ib2)` directly in `s.spec`.
- **Consumer (`t hold`):**
  - `heldForWith` checks `knownDefined s.spec c` (returning `Option Bool`: `some isByte` if `c` has a definedness fact, `none` otherwise) and calls `holdCallRow s c isByte`.
  - Delete `holdOk`, `isByte` parameters from `evalSExprMode` / `heldForWith`, and restore `openCallWith : ... → V Sym` (removing `V (Sym × Bool)`).
- **Soundness:** One uniform `SFact.defined` case in `specHolds` (`SoundSpec.lean`), keeping all 11 top-level theorems in `proof-core/test_sound.py` verbatim.

### Part B — Region-Length Trace Agreement
- In `Core.lean` (`initState` / trace-mark initialization) and `verify2-rs`, any contract scalar parameter `n` that appears as the length of a declared region (`a: n bytes` or `a: n u32`) is automatically allowed in the trace, matching the trace theorem's existing hypothesis that both runs have equal region lengths.
- Explicit `trace depends on n` remains accepted (backward-compatible) and is still required for non-length scalar parameters that influence branches or addresses.
- Update `docs/QUICKSTART.md` and `paper/ode.typ` so authors no longer need `trace depends on n` boilerplate for buffer lengths.

## 3. Verification & Meter Impact
- **Meter 1 (`paper/ODE.pdf`):** Zero new syntax; removes a recurring gotcha in `docs/QUICKSTART.md` and `paper/ode.typ`.
- **Meter 2 (`Core.lean` + `verify2-rs`):** Net line reduction in `Core.lean`, `SoundSpec.lean`, and `verify2-rs/src/expr.rs` by deleting `holdOk` / `isByte` / `V (Sym × Bool)` threading.
- **Causal tests:** Dual-ISA (`x86_64` + `arm64`) tests for (a) `t hold` refused without `SFact.defined`, accepted with it, and preserving byte bounds across wrapper `def`s; (b) variable-length buffer loop without `trace depends on n` verified by both `odeverify` and `ode-verify2`, while a non-length scalar branch without `trace depends on` is still refused.
