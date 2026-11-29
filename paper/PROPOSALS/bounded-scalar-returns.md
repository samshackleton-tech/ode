# Proposal: Bounded Scalar Return Contracts (`-> u32`, `-> u8`, `returns E below N`)

## 1. Motivation

When a function in Ode calls a helper `fn` that returns a bounded scalar value—for example, a 32-bit scaled lane (`scale_lane -> u32`), a decoded Base64 sextet (`b64_val -> u8`), or a 32-bit virtual register (`read_reg -> u32`)—the callee contract currently carries only the exact return specification (`returns spec.scale_u32(v, w)`) and the machine word bound (`0 <= ret < 2^64`).

In callers, the verifier does not open the callee's opaque specification definition during arithmetic bounds checks. As a result, expressions that combine two helper results such as:

```ode
fn scale_lane(v: u64, w: u64) -> u32
    requires 1 <= w, w <= 8, v <= 4294967295
    returns spec.scale_u32(v, w)
    trace depends on v, w
{
    if w == 1 { return v }
    else if w == 2 { return (v + v) & 4294967295 }
    ...
}

fn combine(av: u64, wa: u64, bv: u64, wb: u64) -> u32
    requires 1 <= wa, wa <= 8, 1 <= wb, wb <= 8
    requires av <= 4294967295, bv <= 4294967295
    returns (spec.scale_u32(av, wa) + spec.scale_u32(bv, wb)) % 4294967296
    trace depends on av, wa, bv, wb
{
    return (scale_lane(av, wa) + scale_lane(bv, wb)) & 4294967295
}
```

fail with `cannot show: sa + sb <= 2^64 - 1` even though both operands are known `< 2^32` inside `scale_lane`. Across recent benchmark runs (`hl-default-v13` and `hl-default-v14`), missing helper return bounds caused a large share of arithmetic overflow refusals on `verifier_farkas_arena`, `ct_base64_decode`, `ebpf`, and `der_valid`.

Input parameters already carry integer upper bounds via `u8` (`< 256`), `word` (`< 2^32`), and `requires x < N`. Adding the exact symmetric mechanism for scalar return values closes this gap with minimal surface syntax and minimal verifier code.

## 2. Surface Syntax & Canonical `.ocl` Form

1. **Optional `below N` bound on `returns`:**
   A contract's `returns` clause may carry a strict upper bound:

   ```text
   returns E below N
   ```

   where `N` is a positive integer literal with `1 <= N <= 2^64`. When `N == 2^64`, the bound is redundant with machine registers and is omitted.

2. **Return type shorthands on `fn` headers:**
   - `fn f(...) -> u8` adds `below 256` to `f`'s `returns` clause (taking `min(256, N)` if an explicit `below N` is also written).
   - `fn f(...) -> u32` adds `below 4294967296` (`2^32`) to `f`'s `returns` clause (taking `min(2^32, N)` if an explicit `below N` is also written).
   - `fn f(...) -> u64`, `fn f(...) -> number`, `fn f(...) -> void`, and omitted return types add no `below` bound.
   - Writing `-> u8` or `-> u32` on a `fn` without a `returns` clause is a compile-time error.

3. **Canonical `.ocl` identity:**
   `lang/ode_canon.py` emits `returns <expr> below <N>` whenever `ret_below` is set (`< 2^64`). Existing contracts without `-> u8`, `-> u32`, or `below N` emit identical canonical `.ocl` text and keep identical 52-character BLAKE3 contract digests.

## 3. Statement Format & Verifier Semantics

- **`.statement` wire line:** `retbelow N` (emitted by `proof-core/statement.py` when `ret_below` is set; parsed by `proof-core/Reader.lean` and `proof-core/verify2.py` into `Contract.retBelow : Option Nat := none`).
- **Contract postcondition (`proof-core/Contract.lean`):**
  Append one conjunct to `Contract.post`:

  ```lean
  (∀ n, c.retBelow = some n → s'.reg c.retReg < n)
  ```

- **Callee return check (`symReturnBody` in `Core.lean`, and `verify2.py`):**
  Immediately after `symEnsure` and before checking `ctx.contract.returns`:

  ```lean
  match ctx.contract.retBelow with
  | none => pure ()
  | some n => entail s.facts (Lin.sub (Lin.const ((n : Int) - 1)) (s.reg ctx.contract.retReg))
  ```

  This checks `s.reg retReg <= n - 1` (hence `s'.reg retReg < n`) using the standard linear Farkas entailment check. It applies uniformly to `returns E` (both linear and specification-call forms), `returns r`, and tail calls (which run `symCall` followed by `symReturn`).

- **Caller assumption (`symCallPlain` in `Core.lean`, and `verify2.py`):**
  After `let s2 := s.afterCall c sp`, let `rv := s.nvars + c.retReg`. Whenever `c.retBelow = some n`, add the linear fact `Lin.sub (Lin.const ((n : Int) - 1)) (Lin.var rv)` (`rv <= n - 1`) to `s2.facts`.

## 4. Soundness, Bob's Reliance Set, & Discipline Meters

- **Soundness:** All 11 top-level theorems in `proof-core/test_sound.py` remain unchanged in statement and proved with zero `sorry`, zero `set_option maxHeartbeats`, and standard axioms only.
  - `symReturnBody_sound` (`SoundTop.lean`) establishes the new `Contract.post` conjunct directly from `entail_sound` on `(n - 1) - s.reg retReg >= 0` and `H.reg`.
  - `symCallPlain_sound` (`SoundCall.lean`) and `symTail` (`SoundTail.lean`) justify the caller's added linear fact `(n - 1) - rv >= 0` directly from the callee's `Contract.post` conjunct (`s2.reg c.retReg < n`).
- **Bob's reliance set & Meter 2 (`Core.lean` size):** Adds ~15 lines to `Core.lean`, ~5 lines to `Contract.lean` + `Reader.lean`, and ~15 lines to `verify2.py`. No new instructions, no hidden compiler spills, and full parity between `odeverify` and `verify2.py`.
- **Anti-Cleverness Ratchet:** Zero change to 1-to-1 instruction lowering (`EXPLICIT_MULTI_INSN_OPS` remains empty).
