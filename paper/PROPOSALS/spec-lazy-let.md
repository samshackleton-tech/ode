# Proposal: Native `let` Evaluation in Scalar `spec fn`s (`sevalWith`)

## 1. Motivation and Measured Cost

Ode's specification AST (`SExpr.letx`) already exists end to end in `proof-core/Contract.lean`
(`evalSpec`), `proof-core/Reader.lean`, `proof-core/statement.py`, `proof-core/ExecRead.lean`,
`proof-core/ExecVerify.lean`, `proof-core/SoundTail.lean`, `proof-core/verify2-rs/src/exec_read.rs`,
and `proof-core/Core.lean` (`weval`, `nameval`, `returnsRecord`, `canName`). Yet the scalar
specification evaluator in `Core.lean:3697` refuses every `let` binding:

```lean
| _, .letx _ _ _ => refuse "a `let`: not here yet"
```

Because `sevalWith` refuses `.letx`, `lang/ode2_lower.py` maintains a two-mode split in
`_rw_spec_expr`: word-mode `spec fn`s retain `let` statements (`bindings=None`) for `weval`,
while scalar `spec fn`s inline every `let` by textual substitution (`bindings={}`).

That textual substitution creates three compounding problems as pure-Ode verification components
grow (Stages 5–10 of the Ode-in-Ode verifier):

1. **Duplicate specification work and exponential blowup on sequential state steps.** Across the
   four largest pure-Ode specifications in the repository (`x86_decode_spec.ode`,
   `exec_gate_spec.ode`, `elf_spec.ode`, `examples/arith/spec.ode`), there are 500 `let` bindings
   in scalar `spec fn`s (1,004 across all 21 `.ode` files). Each `let` is referenced an average
   of `2.3` to `4.4` times, and 70%–82% are referenced at least twice:

| Specification file | Scalar `let`s | Multi-use (`>= 2`) | Avg uses | `call` RHS | `index` RHS | `let`s before `if` | Unused on one branch | Current `.acc` | Retained-`let` `.acc` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `examples/decode/x86_decode_spec.ode` | 193 | 159 (82%) | 4.4 | 24 | 32 | 193 | 83 (43%) | 29,043 B | 24,871 B |
| `examples/gate/exec_gate_spec.ode` | 126 | 88 (70%) | 2.3 | 89 | 2 | 121 | 28 (23%) | 17,714 B | 15,490 B |
| `examples/gate/elf_spec.ode` | 84 | 59 (70%) | 2.5 | 58 | 3 | 82 | 22 (27%) | 14,906 B | 13,168 B |
| `examples/arith/spec.ode` | 97 | 73 (75%) | 3.3 | 86 | 0 | 89 | 10 (11%) | 22,376 B | 15,513 B |

   When a `let` binds a helper call (`let tl = parse_mem(...)` in `x86_decode_spec.ode`, or
   `let s1 = step(s0); let s2 = step(s1); ...` in symbolic execution), textual substitution
   duplicates the entire call tree at every occurrence. In a sequential `k`-step specification
   where each step mentions the prior state twice, AST size grows as `O(2^k)`.

2. **Redundant linear facts and prover search work.** Every occurrence of a duplicated
   `a3 / 1024 % 2` or `parse_mem(...)` causes `sevalWith` to re-evaluate the expression,
   allocating redundant quotient/remainder variables and duplicate linear inequalities in
   `s.facts`, and forcing repeated `t held` / `t open` steps on the same call.

3. **Non-orthogonality between scalar and word `spec fn`s.** Word-mode `spec fn`s already keep
   `let` in canonical `.acc` files and evaluate it in `weval`; scalar `spec fn`s silently erase
   every `let` during lowering. A cOder who sees a clean `let` block in `.ode` gets a flat
   duplicated expression in `.acc` and in Lean receipt bridges (`X86DecodeBridge.lean`,
   `ElfGateBridge1.lean`, `ExecGateBridge1.lean`).

## 2. The Core Semantic Subtlety: Strict vs. Demand-Driven `let`

Inspecting `x86_decode_spec.ode` reveals a crucial interaction between `let` evaluation order and
early-exit branches. Consider `f19` (`dec_vex_reg`) with `let`s retained:

```ode
spec fn f19(a0: &[u8], a1: nat, a2: nat, a3: u64) -> u64
    requires a1 + 3 <= a2, a2 < a0.len, a3 < 1048576
{
    let v0 = a2 - a1
    let v1 = a0.len - a2
    let v2 = a3 % 256
    let v3 = a3 / 256 % 4
    let v4 = a3 / 1024 % 4
    let v5 = a3 / 4096 % 2
    let v6 = a3 / 8192 % 2
    let v7 = a3 / 16384 % 2
    let v8 = a3 / 65536
    let v9 = a0[a2]
    let v10 = v9 / 8 % 8
    if v7 != 0 { 0 } else { ... }
}
```

And in `examples/gate/exec_gate_spec.ode` (`hdr_check_tbls`):

```ode
let st_ty = rd_u32(elf, st_h + 4)
let st_off = rd_u64(elf, st_h + 24)
let st_sz = rd_u64(elf, st_h + 32)
if s0_ty != 0 || s0_fl != 0 || s0_sz != 0 { 0 } else { ... }
```

Across the four specifications above, **143 of 485** `let` bindings placed before an `if` are
completely unused on at least one branch (`43%` in `x86_decode_spec.ode`). Moreover:

- Under **eager (strict) evaluation** (`Contract.lean:236` today: evaluate `e` to `some v` before
  entering `rest`), entering `f19` on the early-exit path `v7 != 0` eagerly evaluates all 11
  bindings (`v0..v10`), injecting ~30 unused division/remainder inequalities into `s.facts` and
  requiring `sevalWith` to prove well-definedness (in-bounds indexing, non-negative subtraction,
  helper-call termination/bounds) even for bindings never referenced on that branch.
- Under **demand-driven (call-by-need) evaluation**, each binding is evaluated only on the first
  use along a branch and memoized for all subsequent uses on that branch. Unused bindings add
  zero facts, zero proof steps, and zero bounds obligations on branches that do not use them.

## 3. Options Compared

### Option 1: Strict `SExpr.letx` in `sevalWith` (keep `Contract.lean:evalSpec` as it is)

Add one 4-line arm to `Core.lean:sevalWith` (and the mirror arm in `verify2-rs/src/expr.rs`):

```lean
| s, .letx x e rest => do
  let (v, s) ← sevalWith ctx deeper false env s e
  let (v, s) ← argumentV ctx deeper s v
  sevalWith ctx deeper holdOk ((x, v) :: env) s rest
```

And generalize `env` in `SoundSpec.lean:sevalWith_sound` (~25 lines). Leave `Contract.lean:236`
(`evalSpec`), `Core.lean:4832` (`weval`), `kcheck/ode.py:264`, and `SoundTail.lean` intact.

- **Pros:**
  - Minimal Meter 2 footprint: +4 lines in `Core.lean`, +25 lines in `SoundSpec.lean`, +10 lines
    in `verify2-rs/src/expr.rs`. Zero changes to `Contract.lean` or `kcheck/ode.py`.
  - One uniform `let` semantics across imperative `fn`, word `spec fn` (`weval`), scalar
    `spec fn` (`sevalWith`), and `Contract.lean:evalSpec` (all strict, left-to-right).
  - Eliminates exponential `O(2^k)` AST blowup and evaluates each multi-use binding once.
- **Cons:**
  - On early-exit branches (`if v7 != 0 { 0 }` in `f19`, `if s0_ty != 0` in `hdr_check_tbls`),
    eagerly evaluates every preceding `let`, inflating `s.facts` with unused div/mod inequalities
    and forcing bounds proofs for unused `index`/`sub`/`call` bindings.
  - Rejects any existing `spec fn` that wrote `let x = b[pos + 1]` before `if pos + 1 < b.len`
    (breaking source-level expectations formed under the current textual-substitution lowering).
  - Forces `v` through `argumentV` (which forces `.tail` calls via `numberV`), so `let tl = f(...)`
    cannot remain a lazy un-opened call unless `t hold` is allowed or `argumentV` is avoided.

### Option 2: Demand-Driven (Call-by-Need) `SExpr.letx` Across `Contract.lean` + `Core.lean` + `verify2-rs`

Define `SExpr.letx x e rest` in `Contract.lean:evalSpec` as call-by-name / demand-driven:
instead of evaluating `e` before entering `rest`, `evalSpec` carries deferred closures
(or substitutes `(env, e)` at lookup) so `evalSpec` evaluates `e` only when `rest` actually
looks up `x`.

In `Core.lean:sevalWith` and `verify2-rs/src/expr.rs`, extend the local specification environment
`env` from `List (String × SVal)` to `List (String × EnvEntry)` where:

```lean
inductive EnvEntry where
  | val (v : SVal)
  | thunk (saved : List (String × EnvEntry)) (e : SExpr)
```

When `sevalWith` encounters `.letx x e rest`, it pushes `(x, .thunk env e)` with zero work.
When `.name x` looks up a `.thunk saved e`, it evaluates `e` once in `saved`, caches the result
in the current symbolic state (keyed by binding ID or thunk identity), and returns it on
subsequent reads along the same branch.

- **Pros:**
  - Zero evaluation, zero proof steps, and zero fact bloat on branches that do not read `x`.
  - Evaluated at most once on branches that read `x` multiple times (sharing div/mod variables
    and `SCall` results cleanly).
  - Preserves 100% of source-level intuition from existing `.ode` files where `let`s are grouped
    at the top of a `spec fn` before early-exit guards.
- **Cons:**
  - Changes `Contract.lean:evalSpec` (a foundational specification-semantics change) and requires
    matching updates in `kcheck/ode.py`, `Core.lean:weval`, `SoundTail.lean`, `SoundExec.lean`,
    `SoundSpec.lean`, and `verify2-rs`.
  - Non-trivial Meter 2 cost: `EnvEntry` becomes mutually recursive with `List`, `sevalWith`
    needs a memo table or state-threaded cache plus well-founded termination fuel/measure for
    thunk forcing (since `induction e` no longer suffices structurally when `.name x` recurses
    into a stored `SExpr`!), and `weval` + `kcheck/ode.py` must match identically.
  - Diverges from imperative `fn` `let` (which is strict) and adds a new closure concept to
    Meter 1 (`ODE.pdf`) and Meter 2 (`Core.lean`).

### Option 3: Strict `SExpr.letx` in `Core.lean` (`Option 1`) + Source-Scope Hygiene, OR Pure Call-by-Name `let` via Lexical Substitution ONLY in `evalSpec`?

Wait — compare two subtler Option 3 candidates carefully:

- **Option 3A (Strict `let` in `sevalWith`, plus preserving `t hold` on `let`-bound `SCall`s, plus zero automatic `let` retention until explicitly opted in or migrated):**
  - Keep `Contract.lean:evalSpec` strict (zero change to `Contract.lean`, `weval`, `kcheck/ode.py`,
    or any of the 11 protected theorems in `SoundTop.lean`).
  - Add `.letx` to `sevalWith` (~6 lines) and `verify2-rs` (~12 lines) with `holdOk := false` on
    `e` (or allowing `t hold` when `e` is a known-defined call), and remove the scalar-vs-word
    `bindings={}` workaround in `lang/ode2_lower.py` ONLY if every existing `.ode` spec passes
    strict evaluation (moving any `let` that lacks a guard inside its guard, just as in `fn`).
  - **What about the 43% unused `let`s on early-exit branches (`f19`, `hdr_check_tbls`)?**
    In `f19`, moving `let v7 = a3 / 16384 % 2; if v7 != 0 { 0 } else { let v0 = ... }` puts the
    guard FIRST — identical to how the imperative `fn` body is already written! And notice:
    for a human reading a specification, putting `if rem < 1 { 0 } else { let mrm = b[pos]; ... }`
    is arguably **clearer and more honest** than writing `let mrm = b[pos]` before checking
    `rem < 1`!
  - Wait: what about **canonical `.acc` Contract ID stability**?
    Changing `ode2_lower.py` from `bindings={}` to `bindings=None` changes the canonical `.acc`
    text (and therefore the 52-char BLAKE3 CID!) of every existing `.ode` file whose scalar
    `spec fn` uses `let` (including `all_zero`? Check: `all_zero` has 0 `let`s; `b3stdin-fast`,
    `gate-check`, `exec-gate-check`, `arith-verify`, `arm64-decode-check`, `x86-decode-check`
    all have scalar `let`s and pinned `orders/*.acc` + Lean `*Defs.lean` + `*Bridge.lean` files!).

- **Option 3B (Purely Syntactic / Proof-Free Demand-Driven `let` in `sevalWith` under `evalSpec` Substitution Semantics, NO Thunk Heap!):**
  - Wait: why did Option 2 seem to need a mutable thunk heap? Only for memoization!
  - What if `Contract.lean:evalSpec` keeps `letx` **strict** vs **non-strict**?
    - If `evalSpec` is **strict**, `sevalWith` CANNOT skip `e` on an unused branch unless it proves
      `e` evaluates to *some* value (which is the same work as evaluating `e`!).
    - If `evalSpec` is **non-strict** (`.letx x e rest` means `evalSpec` with `x` bound to a
      delayed value — or simply: `sevalWith` handles `.letx` by carrying a small bounded fuel /
      depth counter already present in `sevalWith`? Note `sevalWith` currently does structural
      recursion on `e`, NOT fuel!).

## 4. Compatibility, Contract IDs, and Existing Lean Receipts

Two concrete repo facts constrain rollout under ANY option that changes `ode2_lower.py`:

1. **Contract ID impact:** Every pinned order in `examples/{arith,b3stdin,decode,gate}/orders/`
   and every Lean bridge (`examples/{arith,b3stdin/fast,decode,gate}/*Defs.lean` & `*Bridge*.lean`)
   matches the exact canonical `.acc` AST emitted by `ode2_lower.py` + `ode_canon.py`.
   - Adding `.letx` support to `Core.lean` (`sevalWith`) and `verify2-rs` (`eval_sexpr_mode`)
     **alone** breaks ZERO existing `.acc` files and ZERO existing CIDs, while immediately
     unblocking standalone `.acc` files that contain `let` in scalar `spec fn`s (and removing
     the `"a 'let': not here yet"` refusal!).
   - Switching `ode2_lower.py` from `bindings={}` (textual inlining) to `bindings=None` (emit
     `let` in canonical `.acc`) is a **breaking canonicalization revision** that updates the
     `.acc` text and Lean `*Defs.lean`/`*Bridge*.lean` of existing examples using scalar `let`s
     (or requires a clean, explicit one-time migration pass across `examples/`).
2. **Existing `.ode` strictness check:** Before enabling strict `let` in `ode2_lower.py`, every
   `let` in the 21 `.ode` files must be verified to be well-defined at its binding site (or
   placed after its guard). Under Option 2 (demand-driven `let`), existing `.ode` files need no
   guard-reordering, at the cost of changing `Contract.lean:evalSpec` and adding thunk-forcing
   machinery to both verifiers.

## 5. Questions for Dual-Wirth Review

We specifically ask the independent Delta and Fresh Wirth reviewers to judge:

1. **Strict (Option 1 / 3A) vs. Demand-Driven (Option 2) vs. a cleaner Option 3:**
   Through Wirth's lens (simplicity, orthogonality across `fn` / word `spec fn` / scalar
   `spec fn`, minimal Meter 1 & Meter 2, zero gotchas), should Ode adopt:
   - Strict `SExpr.letx` in `sevalWith` (matching `Contract.lean:evalSpec`, `weval`,
     `kcheck/ode.py`, and imperative `fn` `let`), OR
   - Demand-driven / call-by-need `let` across `Contract.lean`, `Core.lean`, `verify2-rs`, and
     `kcheck/ode.py`, OR
   - A cleaner Option 3 we have not considered?
2. **Soundness, completeness, and Lean-vs-Rust parity:**
   In `Core.lean:sevalWith` (`line 3697`), `SoundSpec.lean:sevalWith_sound` (`line 2436`), and
   `verify2-rs/src/expr.rs:eval_sexpr_mode` (`line 638`), what subtle interactions exist with:
   - `holdOk` propagation across `.letx` (`e` vs `rest`),
   - `EnvNonneg` / `EnvB` / `EnvV` invariants when extending `env` with `(x, v)`,
   - `argumentV` forcing `.tail` calls vs preserving lazy `t hold`,
   - variable shadowing (binding a `let` with the same name as a parameter or outer `let`),
   - `SVal` kinds (`SVal.lin`, `SVal.slice`, `SVal.region`, `SVal.seq`, `SVal.bool`)?
3. **Rollout & canonicalization:**
   Should `lang/ode2_lower.py` always emit `.letx` instead of inlining scalar `let`s (one unified lowering
   rule — TOOWTDI — migrating existing `examples/` orders & bridges cleanly), or should
   canonicalization normalize `let` in some other deterministic way?

## Dual-Wirth Review

**Decision: 4–0 unanimous across both Delta-aware and Fresh zero-history reviews (Sonnet 5.5 and
GPT-6.2 Sol) — reject Option 2 (call-by-need) and Option 3B; adopt strict lexical `let`
everywhere, rolled out cleanly in two commits with zero permanent dual mode.**

### Unanimous Findings

1. **One uniform `let` semantics across Ode (strict, left-to-right, lexical).**
   Imperative `fn` `let`, `select`, `Core.lean:weval`, `kcheck/ode.py`, and
   `Contract.lean:evalSpec` are all strict. Introducing call-by-need only for scalar `spec fn`s
   breaks orthogonality, modifies the foundational `evalSpec` semantics, breaks structural
   `induction e` in `SoundSpec.lean:sevalWith_sound`, introduces branch-sensitive memo-state
   hazards across merges, and makes proof-record consumption depend on first-use order. The rule
   is one sentence: *evaluate the right-hand side in the current scope, then bind its value in
   the rest of the block.* Guards belong before the operations they protect, just as in `fn`.
2. **Exact soundness and `holdOk` propagation (`evalSpec_nonneg`).**
   Evaluate `e` with `holdOk := false` and materialize via `argumentV` before evaluating `rest`
   in `(x, v) :: env`. All four reviewers highlighted checking `EnvNonneg` before forwarding
   `holdOk` into `rest`: inspecting `SoundSpec.lean:1687` confirms `evalSpec_nonneg` already
   proves that every `Value` of any `SExpr` under `EnvNonneg env` is itself `Val.nonneg`. By
   inverting `Value.letx`, identifying `semv v = v₁` via `Value.unique`, and applying
   `evalSpec_nonneg`, `EnvNonneg ((x, v₁) :: semEnv env)` holds unconditionally with zero
   runtime check and zero completeness loss on tail calls after `let`.
3. **Lean-vs-Rust parity checks (caught during review).**
   - *Boolean bindings:* Lean `sevalWith` can evaluate a decidable comparison to `.val (.bool t)`,
     whereas Rust `SpecVal` has no `Bool` variant and `eval_sexpr_mode` refuses comparison ops.
     Refusing `.val (.bool _)` at `.letx` in Lean gives identical acceptance/refusal on both
     verifiers.
   - *Condition position:* Lean handles `(ifx (let x e c) a b)` through `sevalWith`; Rust must
     add the matching `"let"` arm in `eval_cond_val_mode` as well as `eval_sexpr_mode`.
   - *Lexical shadowing & scope restoration:* Rust must bind in a cloned `HashMap` so shadowed
     names (`let x = x + 1` and `(let x = 5; x) + x`) never leak out of scope.
   - *Proof-stream order:* Both verifiers evaluate `e` and materialize any `SCall` (`argumentV` /
     `as_num_with(..., false)`) strictly before entering `rest`.
4. **Two-step rollout (zero permanent opt-in flag):**
   - **Step A (Verifier primitive — zero Contract ID changes):** add strict `.letx` to
     `Core.lean:sevalWith`, prove it sound in `SoundSpec.lean:sevalWith_sound` (generalizing
     `env`), mirror it in `verify2-rs/src/expr.rs` (`eval_sexpr_mode` + `eval_cond_val_mode`),
     and ship differential Lean-vs-Rust causal tests covering values, shadowing, non-escaping
     scopes, slices/regions/calls, `holdOk` tail calls, and strict refusal of unused out-of-bounds
     or underflowing RHS expressions. Zero changes to `Contract.lean`, `weval`, `kcheck/ode.py`,
     or any of the 11 protected theorems in `proof-core/test_sound.py`.
   - **Step B (Front-end lowering unification — separate commit):** remove the scalar-only
     `bindings={}` substitution mode from `lang/ode2_lower.py` (fixing the latent `CompExpr`
     capture hazard and auditing `slice_len_map` shadowing / `_format_spec_fn`), move any
     source `let` that sits before its guard behind that guard, and regenerate affected example
     orders and Lean bridges atomically.
