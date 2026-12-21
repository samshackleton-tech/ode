# Proposal: Conditional & Relational Invariants and Helper Contracts (`&&`, `||`, `!=`, `postFacts`, `preFacts`)

- **Date:** 2026-12-21
- **Status:** Revised after 4-auditor Dual-Wirth review (`$1.0693`); ready for implementation
- **Evidence:** [Crucible 34B](../EXPERIMENTS/results-crucible34b-ode2-syntax-hard.md) transcripts (25+ failed turns across `zstd_frame_decode`, `zstd_huffman_literals`, `x25519`, `sval_intern`, and `ustar_file` caused by rejecting `&&` in `ensures`, `||`/`!=` in `invariant`, scalar relational `ensures` such as `result <= src.len`, conditional helper `ensures` such as `result == 0 || result <= src.len`, and `spec fn` preconditions such as `requires spec.hdr_ok(src, src.len) == 1`).

## 1. Motivation

In Crucible 34B, strong models repeatedly hit four specification-language roadblocks when structuring realistic decoders and parsers:

1. **Conjunction `&&` in `ensures` / `requires`:** e.g., `ensures r.w0 == 0 && r.w1 == 0 && r.w2 == 0 && r.w3 == 0` and `ensures true` were rejected instead of splitting on `&&` into individual clauses.
2. **Disjunctive and guarded loop invariants (`||`, `!=`, `if`):** e.g., `invariant found == 128 || found < i`, `invariant found == 0 || sym == f(i)`, and `invariant limit == n || (rle == 0 && base + (limit - n) <= src.len) || (rle == 1 && base < src.len)`. Because `Core.lean`'s `assertion` / `suppose` accepted only a single atomic comparison (`==`, `<=`, `<`, `>=`, `>`) and returned a single `Sym`, models had no sound way to state a two-case loop invariant.
3. **Scalar relational and conditional helper postconditions (`postFacts`):** `Contract` currently allows only an exact equation `result == EXPR` and a constant `retRange` (`lo <= result < hi`). Helper contracts like `ensures result <= src.len`, `ensures start <= result`, `ensures result == 128 || result < n`, and `ensures result == 0 || result <= src.len` were all rejected — forcing authors to re-derive relational facts in callers.
4. **Scalar `spec fn` preconditions (`preFacts`):** `Contract.preLines` only accepts pure linear inequalities over parameters; `requires spec.hdr_ok(src, src.len) == 1` was rejected even though `establish` and `suppose` already handle `.value (SCall ...)` facts in `s.spec`.

The goal is to support all four cleanly with **minimal verifier growth** (Meter 2), **zero changes** to the 11 protected theorems in `proof-core/test_sound.py`, **zero changes** to `symCall`'s signature (`symCall_sound` untouched), and **exact 1-to-1 parity** between Lean 4 (`Core.lean` + `Sound*.lean`) and Rust (`verify2-rs/`).

## 2. Design Overview

### 2.1 Front-End Lowering (`lang/ode2_lower.py`, +0 kernel lines)
- Split top-level `BinExpr("&&", a, b)` recursively in `requires`, `ensures`, and `invariant` (and drop literal `BoolLit(True)`). Inner `&&` under `||` stays intact.
- Desugar scalar `a != b` in assertions to `(a < b) || (a > b)` (refusing `!=` on `.tail` / list operands).
- Desugar assertion-level `if c { P } else { Q }` (for comparison `c`) to `(c && P) || (complement(c) && Q)`, where `complement` flips `<`/`>=`, `<=`/`>`, `==`/`!=` (2 branches, never 4!).
- Keep all existing lowering paths (`result == E`, `out == E`, `out.field == E`, `out.field < B`, `aligned`, `disjoint`, linear `requires`) byte-identical; emit `prefact` / `postfact` only for clauses existing fields cannot express.

### 2.2 Three-Case Boolean Assertions in `establish` and `supposeList` (`Core.lean`, `verify2-rs`)

Reuse existing `SExpr` with **zero new `SExpr` or `SFact` constructors** and **three cases only** (`.ifx` and `!=` never enter kernel assertions):

```
Assert ::= Atom                                           -- existing `assertion`: ==, <=, <, >=, >
         | .bin "&&" Assert Assert
         | .bin "||" Assert Assert
```

**Concrete semantics (`Contract.lean`):** Define `AssertHolds` independently of `entail`/`specGoal`:
- `AssertHolds env mem (A && B)` := `AssertHolds env mem A ∧ AssertHolds env mem B` (both defined and true).
- `AssertHolds env mem (A || B)` := `AssertHolds env mem A ∨ AssertHolds env mem B` (so `t left` never evaluating `B` is sound; `supposeList` refusing when `B` is not well-defined in `s` without `¬A` is incomplete but sound, documented for authors to guard with `&&`).

**Checking (`establish : Ctx → Env → Sym → SExpr → V Sym`):**
- Atomic `==`, `<=`, `<`, `>=`, `>`: existing `assertion` + `entail` + `specGoal` (0 change on existing proofs).
- Conjunction `A && B`: `let s1 ← establish ctx env s A; establish ctx env s1 B` (left-to-right).
- Disjunction `A || B`: pop mandatory tag (`t left` -> `establish ... A`, `t right` -> `establish ... B`; missing tag emits `need disj` for `prove.py` to try left then right from the same state & cursor; verifier never backtracks).
- **Soundness:** `establish_sound` proves that if `Holds s ρ st`, then `AssertHolds ... e`, `∃ ρ' extending ρ, Holds s' ρ' st`, and `s'.q = s.q`.
- **No `t split` inside `establish`:** `symReturnSplit` already wraps `symReturnBody`; adding `t split` to `V Sym` would wrongly leak a half-branch's state.

**Assuming (`supposeList : Nat → Ctx → Env → Sym → SExpr → V (List Sym)`):**
- Atomic: existing `assertion` -> `[{ s1 with facts := rows ++ s1.facts, spec := facts ++ s1.spec }]` (0 extra tokens on existing proofs).
- `A && B`: evaluate `A` from `s`, then flat-map `B` over each surviving branch (deterministic order: `A` outer, `B` inner, identical in Lean and Rust).
- `A || B`: evaluate `A` from `s` and `B` from the **same** `s` (no cross-arm variable leakage), concatenate left before right.
- **Immediate dead-branch pruning (covering entry, call, place, and join BEFORE `decreases`!):** After each branch finishes an atom/clause, drop it automatically if `plain g.facts (Lin.const (-1))` holds (0 proof tokens), OR if the proof supplies an explicit `t dead` followed by a valid `q ...` refutation of `-1 ≥ 0` (bad certificate = refusal, never silent omission!).
- **Hard cap `MAX_DISJ_BRANCHES := 8`:** Checked across the whole clause list at each site AFTER pruning (refuse on overflow, never truncate).
- **Soundness:** `supposeList_sound` proves that if `Holds s ρ st` and `AssertHolds ... e`, then `∃ g ∈ gs, ∃ ρ' extending ρ, Holds g ρ' st`, and `∀ g ∈ gs, g.q = s.q`.

**Wiring into `generalize`, `generalizeJoin`, and `onward` (`Core.lean:8940–9215`):**
- `buildGeneralPlace` builds `g0`, runs `supposeList` over `p.facts` (pruning dead branches before `decreases`!), then applies `supposeLanes`/`supposeCell`/`supposeRange`/`supposeMut` on each live branch `g_i` and computes `(d_i, g_i)` with `entail g_i.facts d_i`.
- **Loop soundness (`SoundTop.lean`):** One induction on the concrete measure quantified over **all** states satisfying the full `p.facts` disjunction (not per branch): cover lemma gives some live `g_i`, `seval_sound` proves `⟦d_i⟧ = concrete_measure`, and `arrive` establishes the full `p.facts` against the common `first` and checks `d_i - d' - 1 ≥ 0`.
- **Joins (`isJoin`):** Explore all live generalized branches `g_i` from `pc'` keeping branch-local nested joins local, and publish `⟨p, first⟩` into `jdone` **only after every branch succeeds**.

### 2.3 Helper `preFacts` and `postFacts` on `Contract` (`Contract.lean`, `Reader.lean`, `Core.lean`, `verify2-rs`)

Add two optional fields to `Contract` (default `[]`) with deliberately minimal, distinct scopes:
```lean
preFacts  : List SExpr := []   -- `.statement`: `prefact EXPR` (atomic only — NO `||`, NO entry fan-out!)
postFacts : List SExpr := []   -- `.statement`: `postfact EXPR` (scalar-only: atomic, `&&`, `||`)
```

1. **Syntactic enforcement in BOTH `Reader.lean` and Rust `verify2-rs/src/parser.rs`:**
   - `preFacts`: atomic only (no `||` — zero entry fan-out!); may name scalar parameters, `.len`, and `spec fn` calls over read-only regions; `result` refused.
   - `postFacts`: scalar-only (`result` / `c.result`, scalar parameters, `.len`, constants, arithmetic — **no buffer/region reads at all**, eliminating all entry-vs-return memory-aliasing hazards!); `result` refused on void functions; parameter names colliding with `result` or `c.result` refused.
2. **Typed entry-vs-return binding (one rule, four sites):**
   - Callee entry (`verify`): `fold (suppose ctx (symEnv ctx.contract)) s0 ctx.contract.preFacts` (single state, zero branching).
   - Callee return (`symReturnBody`, inside existing `symReturnSplit`): `fold (establish ctx (retPostEnv ctx s)) s ctx.contract.postFacts`, where `retPostEnv` binds args to entry symbols (`symEnv ctx.contract`) and `result` / `c.result` to `.lin (s.reg ctx.contract.retReg)`.
   - Caller before call (`callPreOk`): `fold (establish ctx (calleeEnv ...)) s c.preFacts` (reusing existing `calleeEnv`).
   - Caller after call (`symNext` right after `let s' ← symCall ctx s name c`): `supposeMany ctx (callPostEnv ctx c s s') s' c.postFacts`, freezing caller actual scalar args & `.len` from pre-call `s` (valid in `s'` since `symCall` preserves `s'.nvars >= s.nvars` monotonically) and binding `result` / `c.result` to `.lin (s'.reg c.retReg)`. When `postFacts` yields multiple branches, `trunk` becomes false in `exploreNexts` (documented and tested with a downstream `join place`).
3. **Tail calls, second trace pass, and `ExecVerify`:**
   - **Direct tail-call shortcut (`SoundTail.lean`):** gated on **all four** empty (`c.preFacts.isEmpty && c.postFacts.isEmpty && ctx.contract.preFacts.isEmpty && ctx.contract.postFacts.isEmpty`).
   - **Second trace pass (`forResult` in `SoundTop.lean`):** `(c.forResult rh).preFacts = c.preFacts` and `(c.forResult rh).postFacts = c.postFacts`; both passes run `verify` over the same `Contract`, exploring identical branches in identical order.
   - **`ExecVerify.lean` & Rust `exec.rs`:** reject non-empty `preFacts` or `postFacts` on executable roots (`ExecVerify` uses Core's `verify` directly for helper proofs).
   - **Future Meter 2 cleanup noted:** `preFacts` subsumes `preLines` and `postFacts` subsumes `retRange`; keep legacy fields now so all 11 protected theorem statements stay unchanged, and note retiring them in a follow-up once proven out.

### 2.4 Prover Support (`proof-core/prove.py` + `proof-core/ProveMain.lean`)
- On `need disj`, `prove.py` tries `t left`, restarting cleanly at the saved proof cursor and trying `t right` on failure.
- On an infeasible branch inside `supposeList` not caught by `plain -1`, `prove.py` emits `t dead` + `q ...` before `decreases` / continuation.

### 2.5 What Remains Out of Scope (Explicit Non-Goals)
- **List/buffer equality in `requires` / `invariant` (`buf == spec.raw_payload(src, src.len)` or `buf != spec.raw_payload(...)`):** Deliberately NOT added here. Buffer equality preconditions would require a symbolic read-only region-to-spec alias table in `Sym` and `SoundState`; instead, improve `ode2_lower.py`'s error message on `requires buf == spec.f(...)` / `buf != spec.f(...)` to tell the author directly: *"express the helper's `spec fn` over its own parameter `buf` rather than `src`, or fill `buf` inside the helper."*
- **Non-linear products (`x * y`) or arbitrary quantifiers:** Out of scope.

## 3. Meter Impact & Verification Plan

- **Meter 1 (Language Report & EBNF):** Small net simplification — removes artificial bans on `&&` in `ensures`, `||`/`!=` in `invariant`, scalar relational `ensures`, and scalar `spec fn` `requires`.
- **Meter 2 (`Core.lean`, `Sound*.lean`, `verify2-rs`):** Exact line counts to be measured and reported in the landing commit (expected ~70–90 lines in `Core.lean`, ~180–260 lines in `Sound*.lean` including `AssertHolds` + `symCall_sound` `meets` threading, ~80–100 lines in `verify2-rs`). **All 11 protected theorem statements in `proof-core/test_sound.py` stay unchanged** (proof bodies in `SoundCall.lean`/`SoundTop.lean` are extended to thread `preFacts`/`postFacts`), and all existing `.proof` streams replay byte-for-byte unchanged.
- **Causal tests (cold `ODE_PROOF_CACHE=0`, `--verifier both`, WH x86-64 + M6 arm64):**
  1. `invariant found == 128 || found < i` + indexing `a[found]` after `if found != 128` (including cross-arm backedge and infeasible-branch pruning before `decreases`).
  2. 3-way disjunctive invariant with nested `&&` (`limit == n || (rle == 0 && ...) || (rle == 1 && ...)`) and `if c { P } else { Q }` lowering.
  3. Genuinely two-sided `postfact` (`ensures result == 128 || result < n` with `n <= 128` used by caller to index `a[result]`), plus relational `ensures result <= src.len`, `ensures start <= result`, overwritten-argument negative test (helper entered with `n = 2` overwrites arg reg with `100` and returns `50` -> refused!), custom return register, and disjunctive `postfact` followed by a `join invariant`.
  4. `ensures r.w0 == 0 && r.w1 == 0 && r.w2 == 0 && r.w3 == 0` and `ensures true`.
  5. Atomic `requires spec.hdr_ok(src, src.len) == 1` checked at call site and assumed on entry.
  6. **Negative controls (refused by BOTH `odeverify` and `ode-verify2`):** false `||` invariant, wrong/missing `t left`/`t right` tag, violated `postfact` at return, violated `prefact` at call, `postfact` naming a buffer or `result` in a void fn or `result` in `prefact`, `MAX_DISJ_BRANCHES = 8` exceeded, tail-call from a caller with `postfact`, kept-out-of-trace branch smuggling (plus `forResult` second trace pass test), and `ExecVerify` rejecting `prefact`/`postfact` on executables.

## Dual-Wirth Review

A 4-auditor zero-history Niklaus Wirth review (`$1.0693`: `cc_delta_opus`, `cc_fresh_opus`, `cc_delta_astra`, `cc_fresh_astra` across `anthropic/claude-opus-5.5` and `openai/gpt-6.2-astra`; 2 `APPROVE WITH EDITS`, 2 `REVISE`) audited the initial draft. Every blocking finding is resolved above:

1. **Shrunk kernel grammar to 3 cases (`Atom`, `&&`, `||`) (4/4):** Removed `.ifx` and `!=` from kernel assertions; front end desugars `if c { P } else { Q }` to `(c && P) || (complement(c) && Q)` (2 branches, not 4) and `a != b` to `a < b || a > b` (no new `.neq` `SFact` constructor).
2. **Mandatory `t left`/`t right` tags & no `t split` inside `establish` (3/4):** Kept deterministic `t left`/`t right` tags (`entail`/`specGoal` consume proof items, ruling out backtracking `orElse`) and kept `t split` out of `establish : V Sym` (return already has `symReturnSplit`).
3. **Immediate dead-branch pruning before `decreases` & `MAX_DISJ_BRANCHES = 8` (4/4):** Added automatic `plain -1` + optional certified `t dead` + `q ...` pruning inside `supposeList` (preventing false `decreases` failures on contradictory branches at `generalize`), counted the 8-branch cap across the full clause list after pruning, and fixed deterministic branch order in both Lean and Rust.
4. **Strict reader-enforced scopes for `preFacts` and `postFacts` (4/4):** Restricted `preFacts` to atomic clauses (zero entry fan-out) and `postFacts` to scalar-only expressions (`result`, entry scalar params, `.len` — zero buffer reads, zero memory-aliasing/snapshot hazards), enforced in both `Reader.lean` and Rust `parser.rs`.
5. **Loop induction, joins, tail calls, and second trace pass (4/4):** Specified full-disjunction loop induction across arms against common `first`, delayed join publication in `jdone` until all branches finish, fixed the tail-call gate to check both caller and callee (`c.preFacts`, `c.postFacts`, `ctx.contract.preFacts`, `ctx.contract.postFacts` all empty), specified `forResult` second-pass preservation and `ExecVerify` gating, and added the missing positive/negative tests (overwritten arg reg, genuinely two-sided `result == 128 || result < n`, cross-arm backedge, downstream `join place`).
