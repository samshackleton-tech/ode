# Proposal: Preserve Spine Definedness When Opening Known-Defined Calls (`openCallWith`)

## 1. Motivation

When a verified helper function returns a local specification wrapper `def` such as:

```ode
def block_length(s, n, start) {
    (spec.blks_pack(s, n, start, 0) / 2) % 512
}
```

the caller's `symCallPlain` records both `SFact.value (block_length(s, n, start)) r` and
`SFact.definedNat (block_length(s, n, start)) (some 257)` in `s.spec`.

Later, when a proof opens `block_length(s, n, start)` via `openCallWith` (`proof-core/Core.lean`),
the body evaluates `(spec.blks_pack(s, n, start, 0) / 2) % 512`. Currently `openCallWith` invokes
`sevalWith ctx deeper false (d.params.zip c.args) s d.body` with `holdOk := false`. Because
`spec.blks_pack` has no `below` bound in the specification and is not yet held in `s.spec`,
`heldForWith` computes `canHold = false` and refuses `t hold`. The proof is forced to unfold the
recursive `spec.blks_pack` body instead of holding `spec.blks_pack(s, n, start, 0)` as a fresh
non-negative unknown `v` linked by `r == (v / 2) % 512`.

This directly blocked Crucible Run 10's `zstd_frame_decode` x86-64 candidate
(`bounded_length` returning `block_length` at line 409).

## 2. Proposed Rule (`proof-core/Core.lean` and `proof-core/verify2-rs`)

In `openCallWith` (`proof-core/Core.lean`), when opening a call `c` whose definition `d` has
matching arity:

```lean
let holdOk := ((knownDefinedNat s.spec c).isSome || (knownValue s.spec c).isSome) &&
  c.args.all (fun | .lin r => knownNonneg s r | _ => true)
let (res, s) ← sevalWith ctx deeper holdOk (d.params.zip c.args) s d.body
```

Mirror the exact same predicate in `proof-core/verify2-rs/src/expr.rs` at every `openCallWith`
site (`t open` in `spec_goal` and `t open` / `t open_eq` in `held_for`).

## 3. Soundness Proof Plan (`proof-core/SoundSpec.lean`)

`sevalWith_sound` already proves that `holdOk = true` is sound whenever:

1. `EnvNonneg (semEnv ctx s0 ρ env)`: follows directly from `c.args.all (fun | .lin r => knownNonneg s r | _ => true)` via `knownNonneg_sound` (non-linear `SVal`s carry no negative integers in `EnvNonneg`).
2. `∃ v, Value ctx.defs (semEnv ctx s0 ρ env) d.body v ∧ v.isScalar`: follows directly from either `knownDefinedNat_sound` (giving `CallValue ctx s0 ρ c (.int n0)`) or `knownValue_sound` (giving `CallValue ctx s0 ρ c (.int (ev ρ v0))`), since `CallValue` with `findDef ctx.defs c.f = some d` unfolds directly to `Value ctx.defs (semEnv ctx s0 ρ (d.params.zip c.args)) d.body (.int _)` and `Val.isScalar (.int _) = true`.

No new axioms, no new `Node`/`SExpr`/`SFact` constructors, and all 11 top-level theorems in
`proof-core/test_sound.py` remain verbatim.

## 4. Discipline Meters & Verification Plan

- **Meter 1 (`ODE.pdf` / language syntax):** `+0` productions, `+0` keywords.
- **Meter 2 (`Core.lean` / `verify2-rs`):** `+3` lines in `Core.lean`, `+10` lines in `verify2-rs`.
- **Causal verification:**
  - Dual-ISA (`x86_64` and `arm64`, `--verifier both`) positive test where a helper returns a
    scalar projection `def proj(s, n) { (inner(s, n) / 2) % 256 }` and the caller links `r` to
    `outer(s, n)` calling `inner(s, n)` without unfolding `inner`.
  - Negative control where a non-defined (open goal) call tries `t hold` on an inner call with no bound -> must still be refused (`holdOk = false`).
  - Negative control where a held call has a wrong formula -> must still be refused.
  - Full `proof-core/test_sound.py` (11/11 Lean theorems), `cargo test` in `verify2-rs`,
    `test_agree.py`, `paper/test_paper.py`, and isolated causal fault kills on both `Core.lean`
    and `verify2-rs`.
