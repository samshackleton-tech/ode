# Proposal: Lazy Abstraction (`t hold`) for Defined Specification Calls

## 1. Motivation

Two closely related rough edges appeared in Crucible Run 5 (`chacha20_poly1305`):

1. **Inconsistent byte-run reads (`SVal.seq` vs `SVal.region` / `SVal.slice`):** Ode has three symbolic byte-run representations in `Core.lean`. Reading a byte `b[i]` from an input `region` or `slice` allocates a lazy byte variable `v` (`0 <= v < 256`) without unfolding anything. Reading a byte `b[i]` from a verified local-frame sequence `SVal.seq len f args` returns `.tail ⟨f, args[none := i]⟩`, forcing eager recursive unfolding of `f` (and any inner `SVal.seq` it reads) whenever `b[i]` sits inside arithmetic (`+`, `*`, `%`, `&`, `^`, `if`). On two-layer compositions (`rk` from `clamp_key` over `key` from `chacha20_block`), evaluating `rk[15]` eagerly unfolds `r_byte → cc_ks_byte → cc_word → cc_state → cc_rounds → cc_dr → cc_qr` and hits `DEEP = 8`.
2. **Non-orthogonal `returns` contracts in `symCallPlain`:** A helper with `returns data_l0(b, 0)` stays lazy at call sites (recording `SFact.value ⟨"data_l0", [rk, 0]⟩ rv`), whereas the same expression written inline as `returns spec.u32_le(b, 11) + 4294967296 * (b[15] % 16)` eagerly unfolds every inner `def` call and `b[i]` read at every call site.

Documenting a rule such as "always wrap compound `returns` in a single-call `def`" is a gotcha rather than a clean design. Both problems share one root cause: `heldForWith` currently lets a proof either match an existing held value (`t held k`) or eagerly unfold (`t open`), with no way to name a known-defined specification call as an opaque value and unfold it later only when needed.

## 2. Design: One Deterministic Proof Action (`t hold`)

Add one third deterministic branch to `heldForWith` (`Core.lean` and `verify2-rs/src/expr.rs`):

- `t held k` — equate `c` to the `k`-th existing `SFact.value` in `s.spec` via `sameUse` (existing).
- `t open` — unfold `c`'s definition body via `deeper` (existing).
- **`t hold`** — allocate one fresh symbolic variable `v := s.nvars`, record `SFact.value c (Lin.var v)` in `s.spec`, add `0 <= v` (and `v <= 255` when `c` is an in-bounds byte of a verified `SVal.seq`) to `s.facts`, and return `(Lin.var v, s')` without unfolding `c`.

If a later proof step needs `c`'s definition body, `openCallWith` (`Core.lean:3284`) already checks `knownValue s.spec c` and automatically equates `Lin.var v` with the opened body. Existing `.proof` files are 100% compatible because `t hold` is only taken when explicitly present in the proof stream.

### Where `t hold` Is Permitted (Soundness Boundary)

Because Ode `def` bodies are not checked for totality at definition time (a `def` could diverge or read out of bounds), blindly assuming `SFact.value c v` for an arbitrary `SCall` would be unsound. The verifier permits `t hold` **only** where its own invariants already guarantee `∃ n : Nat, CallValue ctx s0 ρ c (.int n)`:

1. **In-bounds byte reads of verified `SVal.seq` (`seq[o]` with `0 <= o < len`), anywhere in a proof (`isByte = true`):**
   - Every `SVal.seq` originates from `s.frameRuns` (a verified byte-ensuring call into the local stack frame). Every machine byte satisfies `0 <= mem[a] < 256`, so strengthening `SVal.valid` (`SoundState.lean:432`) by one conjunct `b < 256` proves `∃ b : Nat, b < 256 ∧ CallValue ctx s0 ρ ⟨f, args[none := k]⟩ (.int b)`.
   - `SRes.tail` carries `isByte : Bool` (true only when produced by `.index (.val (.seq ...)) o`). When `isByte = true`, `t hold` is permitted regardless of outer context and adds both `0 <= v` and `v <= 255`.
   - All three byte-run representations (`region`, `slice`, `seq`) now behave uniformly as lazy `0..255` bytes, while `seq` retains its `SFact.value` link so proofs can still open it on demand.

2. **Unconditionally evaluated integer sub-calls on the spine of a verified callee's `returns` expression in `symCallPlain` (`holdOk = true`):**
   - In `symCallPlain_sound`, the callee's verified postcondition gives `Value ctx.defs (c.env s1) e (.int retVal)`.
   - By `evalSpec` (`Contract.lean:67–90, 181–226`):
     - Every `.int n` produced by `evalSpec` from a non-negative environment satisfies `0 <= n` (`evalSpec_nonneg`).
     - `evalSpec` is strictly call-by-value on `.bin`, `.index`, `.slice`, `.call`, and `.ifx` condition + concrete taken branch.
     - `binop op x y = some (.int z)` and `binop op x y = some (.bool t)` both hold **only** when `x = .int a` and `y = .int b` (never `.word`, `.counter`, `.list`, or `.bool`).
   - Therefore `sevalWith` threads `holdOk : Bool` with strict scoping:
     - `symCallPlain` calls `sevalWith` with `holdOk := true` on `c.returns`.
     - `.bin`, `.index`, `.slice`, `.ifx` condition, and `.ifx` concrete `.val (.bool t)` taken branch preserve `holdOk`.
     - **Symbolic `.bit r` branches of `.ifx` reset `holdOk := false`** so a branch not taken is never assumed defined.
     - **Non-byte `argumentV` calls reset `holdOk := false`** so a `.bool`- or `.list`-returning inner call passed as a `def` argument is never assumed to be an integer. (Byte reads `isByte = true` remain allowed in `argumentV` because `SVal.valid` guarantees `0 <= b < 256`.)
     - Everywhere outside `symCallPlain` (such as `ret`, `openCall`, `entail`, `place`), `holdOk := false` (so only `isByte = true` `.seq[o]` reads may use `t hold`).

## 3. Extensibility

Any future Ode construct whose invariant guarantees definedness of an `SCall` — such as verified word-sequence `frameRuns`, compound assumptions in `requires`/`ensures`, or a totality attribute on `def`s — plugs directly into the same `t hold` action and `holdOk` flag without adding new proof tags or special-case evaluators.

## 4. Scope & Meter 2 Impact

- **Lean 4 verifier (`proof-core/Core.lean`):** ~25–35 net lines (`SRes.tail (c : SCall) (isByte : Bool)`, `holdOk : Bool` in `sevalWith`/`numberV`/`heldForWith`, `t hold` branch, `h 1` hint on `need held` for `odeprove`).
- **Lean 4 soundness (`SoundState.lean`, `SoundSpec.lean`, `SoundCall.lean`):**
  - Strengthen `SVal.valid` (`b < 256`) and update its construction sites in `SoundCallB`/`SoundState`.
  - Prove `evalSpec_nonneg` and `binop_int_args` / `binop_bool_args` in `SoundSpec.lean`.
  - Extend `sevalWith_sound` with an explicit assumption predicate `(holdOk = true → ∃ v, Value ctx.defs (semEnv ctx s0 ρ env) e v ∧ (expectedInt → ∃ n, v = .int n))` discharged directly by `pret` in `symCallPlain_sound`.
  - Complete proofs with standard Lean axioms only and all 11 top-level theorems in `proof-core/test_sound.py` preserved verbatim.
- **Independent Rust verifier (`proof-core/verify2-rs/src/expr.rs`, `calls.rs`):** Exact 1-to-1 mirror (~30 lines) of `isByte`, `holdOk`, and `t hold`, plus unit tests.
- **Prover (`proof-core/prove.py`):** When `need held` reports `h 1` (`can_hold`) and no existing `held k` matches, try `t hold` first (zero unfolding), falling back to `t open` only if subsequent arithmetic/branching needs the body.
- **Diagnostics & docs:** Remove the temporary "wrap compound `returns` in a single-call `def`" workaround hint in `lang/ode_tool.py` once compound `returns` works cleanly, and refresh `paper/facts.json` + `paper/ODE.pdf`.

## 5. Verification & Causal Testing Plan

1. **Positive dual-verified tests (`x86_64` and `arm64`, `odeverify` + `ode-verify2`, Linux x86-64 + Apple Silicon):**
   - Compound `returns` over a 2-layer `SVal.seq` (`seal_block` → `clamp_key` → `read_r2` with `returns spec.u32_le(b, 11) + 4294967296 * (b[15] % 16)`), verified without exceeding `DEEP = 8` and linked to a caller spec equating `r2 == spec.otk_r_limb(...)`.
   - Compound `returns` over deep non-`.seq` scalar `def`s (depth > `DEEP`) combined linearly / via `%` and `/` at a call site.
   - Compound `returns` with a concrete `if` branch and a `def` that requires `t open` fallback (e.g., `if f(x) < 10 then ...`).
   - `.seq[o]` read followed by a later on-demand `t open k` proving equality with the inner `def` body.
2. **Negative soundness tests (both `odeverify` and `ode-verify2` MUST refuse):**
   - `t hold` used on a non-byte `SCall` outside `symCallPlain` (e.g., at `ret` on a diverging or non-byte `def`).
   - `t hold` used on a non-byte `SCall` inside a symbolic `.bit` branch of `ifx` in `symCallPlain`.
   - `t hold` used on a non-byte `SCall` in `argumentV` inside `symCallPlain`.
3. **Isolated clean-copy fault kills (`PYTHONDONTWRITEBYTECODE=1`):**
   - Fault-kill both Lean and Rust `holdOk` guards (symbolic `.bit` `if` reset, non-byte `argumentV` reset, and `t hold` outside `symCallPlain`) and verify the negative tests catch every injected fault, then `PRISTINE_AGAIN: GREEN`.
