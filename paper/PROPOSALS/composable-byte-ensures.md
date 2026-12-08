# Proposal: Composable Byte-Output Helpers (`outRangeOf` + `symEnsureRangeEquiv`)

## 1. Motivation

Two independent Crucible Run 10 Step 7/9 blockers stem from the same gap in Ode's byte-output
verification rules:

1. **Helper-to-caller output composition in `zstd_frame_decode`:** A helper `clear_output(out)`
   with `ensures out = zero_output()` (`[0 for i in 0..256]`) or `emit_payload(out, src, sn, start)`
   with `ensures out = scanned_output(src, sn, start)` writes a caller's output run `out` via
   `symCallB'`. Today `Sym.afterCallW` records only opaque word-level `Known.heldB` entries and
   sets `s.range := none`. At the caller's `return`, `symEnsureBytesW` fails because the caller's
   `ensures out = spec.zstd_frame_out(src, sn)` names a different `def`, and `symEnsureFilled`
   fails with `a byte of the run is not known written` because `s.wrote` is empty.
2. **Multi-word byte-buffer helpers in `x25519`:** Composing `emit_field(out, w0, w1, w2, w3)`
   (`ensures out = field_bytes(w0, w1, w2, w3)`) inside `finish51` (`ensures out = finish51_bytes(...)`)
   -> `refold51` -> `normalize51` -> `x25519` hits the exact same wall, forcing every passing
   Crucible 10 X25519 submission to recompute whole 255-bit field operations and Montgomery ladders
   once per output word (4x–32x redundant runtime work).

## 2. Proposed Rules (`proof-core/Core.lean` and `proof-core/verify2-rs`)

Two small, orthogonal rules with **zero new syntax** (Meter 1 = `+0`) and **zero new AST or state
constructors**:

### 2.1 Preserve `RangeF` on Full-Run Byte-Output Calls (`outRangeOf`)

In `proof-core/Core.lean`, add `outRangeOf` alongside `frameRunOf`:

```lean
def outRangeOf (ctx : Ctx) (s : Sym) (w first n : Nat) (g : String) (keys : List Key) : Option RangeF :=
  if first != 0 || !ctx.contract.valArrays.isEmpty then none
  else match listMapOption (keyToSVal ctx s) keys with
    | none => none
    | some svals =>
      match eachOf ctx g svals.length with
      | some (_, _, _, hi) => if hi == n then some ⟨w, Lin.const (n : Int), g, svals, true⟩ else none
      | none => none
```

When `callB` targets caller output run `w` at word offset `first == 0` for `n` bytes, attach
`outRangeOf ctx s w first n g keys` to `CallBPlan.out` and pass it into `Sym.afterCallW`,
setting `s.range := rg`. (Existing callers of `Sym.afterCallW` pass default `rg := none`.)

### 2.2 Universal Pointwise Range Equivalence (`symEnsureRangeEquiv`)

In `symEnsure` (`proof-core/Core.lean`), when `rangeFor s e.value` returns `none` (the caller's
`ensures out[0..hi] = f(args)` names a different `def` `f != rg.f`), `isEachCall ctx e.value`
matches `f`, and `s.range = some rg` satisfies `rg.w == w`, `rg.fromStart == true`, and
`s.wrote.isEmpty`:

1. Evaluate `args` to `.list vs`, resolve `eachOf ctx f vs.length = some (paramsE, xE, bE, hiE)`
   and `eachOf ctx rg.f rg.args.length = some (paramsR, xR, bR, hiR)`.
2. Require `hiE == hiR`, `hiE <= n`, reject `.seq` arguments in `rg.args`, and verify every
   `.lin r` in `rg.args` is non-negative (`isWord32 s r`, or via `entail s.facts r` — checked by
   `checkRangeArgsNonneg`).
3. Check `evalEnsureBounds ctx env s e hiE` (`lo == 0`, `top == hiE`) and
   `entail s.facts (Lin.sub rg.lo (Lin.const hiE))` (the written range covers `[0 .. hiE)`).
4. If `hiE > 0`, allocate **one** fresh universal byte-index unknown `idx := Lin.var s.nvars` with
   `0 <= idx` and `hiE - 1 - idx >= 0` in a scratch symbolic state `s1`:
   - Evaluate the written element `bR` under `(xR, .lin idx) :: paramsR.zip rg.args` with
     `sevalAssume` (sound because `RangeHolds` guarantees `bR[j]` evaluates to byte
     `mem[out + j] < 256` for every `0 <= j < hiE`):
     - `.val (.lin vR)` yields `vR`;
     - `.tail cR _` allocates one fresh byte unknown `bv := Lin.var s2.nvars` with
       `0 <= bv <= 255`, `SFact.value cR bv`, and `SFact.definedNat cR (some 256)`.
   - Evaluate the required element `bE` under `(xE, .lin idx) :: paramsE.zip vs` with `seval`:
     - `.val (.lin vE)` checks `entail (vR - vE)` and `entail (vE - vR)`;
     - `.tail cE _` checks `specGoal ctx 32 s4 (.value cE vR)`.
5. Return `pure s` (discarding the temporary universal index `idx` so later clauses and `returns`
   keep `s` clean).

Mirror both 2.1 and 2.2 verbatim in `proof-core/verify2-rs/src/{calls,verify}.rs`.

## 3. Soundness Proof Plan (`SoundCallW.lean`, `SoundList.lean`)

1. **`outRangeOf_sound` (`SoundCallW.lean`):** Follows the exact proof structure of
   `frameRunOf_sound`: `valArrays = []` makes `preVals` vacuous; `listMapOption_keyToSVal` bridges
   `keys` to `svals`; `eachOf_spec` + `evalEach` on `c.post` yields `RangeHolds ctx s0 ρ rg s2.mem`
   and `bounded s.nvars` for `rg.lo` and `rg.args`.
2. **`symEnsureRangeEquiv_sound` (`SoundList.lean`):** For any concrete `j : Nat` with `j < hiE`,
   instantiate the fresh index variable `s.nvars` with `(j : Int)` (leaving all variables `< s.nvars`
   agreed with `ρ`). `RangeHolds` at `j` supplies the scalar `Value` witness for `sevalAssume_sound`
   on `bR`, yielding `ev ρ3 vR = (st.mem (s0.reg r + j) : Int)` (using `Byte.val < 256` in the
   `.tail` branch). `seval_sound` + `entail_sound` / `specGoal_sound` then establishes
   `Value ctx.defs ((xE, .int j) :: ...) bE (.int (st.mem (s0.reg r + j)))`. Since `j < hiE` is
   arbitrary, `Value.each_bytes` establishes `e.holds`. Returning `pure s` makes `Carried` hold by
   reflexivity (`Carried.refl`).

Zero new axioms; all 11 top-level theorems in `proof-core/test_sound.py` remain verbatim.

## 4. Discipline Meters & Verification Plan

- **Meter 1 (`ODE.pdf` / syntax):** `+0` productions, `+0` keywords.
- **Meter 2 (`Core.lean` / `verify2-rs`):** ~`+45` lines in `Core.lean`, ~`+60` lines in `verify2-rs`.
- **Causal verification:**
  - Positive dual-ISA (`x86_64` and `arm64`, `--verifier both`) tests:
    1. `clear_output(out)` (`zero_output()`) + `emit_payload(out, ...)` (`scanned_output(...)`)
       composing into `caller` (`ensures out = combined_out(...)`);
    2. Multi-word helper chain `emit_words(out, w0, w1, w2, w3)` -> `stage1(out, ...)` ->
       `entry_words(out, ...)` (the exact X25519 multi-word byte-buffer pattern);
    3. Loop writing `zero_output()` returning under a different conditional `def` name.
  - Negative controls:
    1. Wrong element value under `clear_output` (returns on valid branch where `combined_out != 0`) -> refused;
    2. Partial write (loop stops at `hi - 1` instead of `hi`) -> refused;
    3. Mismatched length (`clear_16` called for 32-byte `ensures`) -> refused.
  - Full `Sound` + `test_sound.py`, `cargo test` in `verify2-rs`, `test_agree.py`, `paper/test_paper.py`,
    and isolated causal fault kills on `verify2-rs` + `PRISTINE_AGAIN: GREEN`.
