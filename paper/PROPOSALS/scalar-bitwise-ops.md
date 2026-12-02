# Proposal: Scalar Bitwise `^`, `&`, and `|` on Integers in Ode

## Motivation

In `hl-default-v28`, the single largest source of language/verifier failures
(Bucket 5: 10/26 = 38.5%) was the absence of general scalar bitwise operations
on bytes and 64-bit integers. Every failing `aes_sbox16` run (5/5) naturally
wrote scalar `a ^ b` on Round 1 and was rejected by the compiler, forcing coders
into multi-round bit-doubling loops (`p := p * 2`, `xorb_acc`) or `(a | b) - (a & b)`
workarounds that then hit `and64`'s 1-bit-only restriction (`cannot show a <= 1`).
Even when solved, `aes_sbox16` and `aes128_encrypt` currently pay ~40 instructions
per byte XOR instead of a single hardware `xor` / `eor` instruction.

Adding scalar `^`, general `&`, and symmetric `|` across the ISA tables, the
Lean verifier (`Core.lean` + `Sound*.lean`), the independent Rust verifier
(`verify2-rs`), the specification evaluator (`kcheck/ode.py`), and High-Level
Ode (`lang/ode_hl.py`) eliminates this barrier while keeping Bob's reliance set
small and 1-to-1 lowering intact.

## Exact Design

### 1. ISA Tables (+2 x86-64 rows, +1 AArch64 row)

- **`core/x86.tab` (`115 -> 117` rows):**
  Add `xor64_rr` and `xor64_ri` directly after `xor64_same` (preserving first-match
  decoding so `xor D64, D64` continues to decode as `xor64_same` with `D = 0` and
  zero trace dependence on old `D`):
  ```text
  xor64_rr     | xor D64, S64            | .xor 64 (.reg .D) (.reg .S)   | D = xor64(D, S); zf = unknown; cf = unknown
               = REX.W 31 /r ; rm=D reg=S
  xor64_ri     | xor D64, I              | .xor 64 (.reg .D) (.imm I)    | D = xor64(D, I); zf = unknown; cf = unknown
               = REX.W 83 /6 sb ; rm=D imm=I
               = REX.W 81 /6 sd ; rm=D imm=I
               = REX.W 35 sd ; D=rax imm=I
  ```
- **`arm64/arm64.tab` (`73 -> 74` rows):**
  Add `eor_rrr` directly after `and_rrr` (`opc = 10`, disjoint from all existing
  rows), plus `ArmAgree.agree_eor_rrr` in `arm64/agree/Agree.lean`:
  ```text
  eor_rrr      | eor D64, S64, P64            | .eor64 .D .S .P      | D = xor64(S, P)
               = 1 10 01010 00 0 PPPPP 000000 SSSSS DDDDD
  ```
- **Concrete semantics (`core/conc.py`, `proof-core/Machine.lean`, `verify2-rs`):**
  `xor64(a, b) = (a ^^^ b) % 2^64`.

### 2. Verifier Semantics (`Core.lean`, `Sound*.lean`, `verify2-rs`)

All rules below are symmetric across `Core.lean` and `verify2-rs` and add zero
new axioms and zero `sorry`:

1. **`Known.xor (v : Nat) (x y : Row)` and `symXor`:**
   - Denotation in `SoundState.lean`:
     `0 <= ev rho x /\ 0 <= ev rho y /\ rho v = ((ev rho x).toNat ^^^ (ev rho y).toNat : Int)`.
   - Exact algebraic simplifications (zero new variables):
     - `xor64(x, 0) = x` and `xor64(0, y) = y`;
     - `xor64(x, x) = 0`;
     - two known constants fold to `(c1.toNat ^^^ c2.toNat) % 2^64`;
     - self-cancellation: if `x = Lin.var u` with `Known.xor u a b` and `y = b`
       (or `y = a`, and symmetric with `x`/`y` swapped), return `a` (or `b`).
   - Otherwise reuse an existing commutative `Known.xor v x y`, or allocate one
     fresh unknown `v = s.nvars` with:
     - `0 <= v <= 2^64 - 1`, `v <= x + y`;
     - `bitBound`: if both `x` and `y` are plainly `<= 2^k - 1` for
       `k in [1, 8, 16, 32]`, add `v <= 2^k - 1`;
     - exact `{0, 1}^2` convex hull when both `x` and `y` are plainly `0/1`:
       `x - y <= v`, `y - x <= v`, `v <= x + y`, `v <= 2 - x - y` (zero splits,
       uniquely pins `v = x ^^^ y` on `{0, 1}^2`).

2. **Generalize `symAnd` beyond 1-bit-only operands:**
   - Keep `symAndConst` unchanged for known-constant masks (`(2^w - 1) << k` and `0`).
   - When neither operand is a known constant:
     - If both are `0/1` (`isBit`), keep the existing exact 4-inequality `{0,1}^2`
       `Known.and` encoding (`v <= 1`, `v <= x`, `v <= y`, `x + y - 1 <= v`).
     - Otherwise (non-negative 64-bit operands, discharged by `entail s.facts x` and
       `entail s.facts y`), reuse or allocate `Known.and v x y` with `0 <= v < 2^64`,
       `v <= x`, `v <= y`, and `bitBound` (`v <= 2^k - 1` for `k in [8, 16, 32]`).
     - Soundness invariant: non-0/1 operands NEVER receive `v <= 1` (preserving the
       existing `test_bool_bitops.py` adversarial check).

3. **Scalar integer `^`, `&`, `|` in specifications (`kcheck/ode.py`, `Core.lean`, `verify2-rs`):**
   - Preserve existing 32-bit `Word` semantics whenever either operand is a `Word`.
   - When both operands are integers / symbolic rows (`WVal.int` / `WVal.num` / `SRes.num`):
     - `^` evaluates by `(a.toNat ^^^ b.toNat)` on constants and matches `Known.xor`
       (plus `x ^ 0 = x`, `x ^ x = 0`, and `(a ^ b) ^ b = a`).
     - `&` evaluates by `(a.toNat &&& b.toNat)` on constants and matches `Known.and`
       (plus `x & 0 = 0`, `x & x = x`, and contiguous constant masks via `lowOf`/`quotOf`).
     - `|` keeps existing `Known.or` / `orSmall` / `disjointOr` matching and adds
       symmetric `int | num` lookup.
   - In `SRes` (`sbin`), two `0/1` symbolic bits compose through `^` via `symXorBitKnown`
     (zero path splits, matching `symAndBitKnown` and `symOrBitKnown`).

### 3. High-Level Ode Lowering (`lang/ode_hl.py`)

- Lower scalar `a ^ b` 1-to-1 (one instruction, zero hidden spills or multi-instruction
  synthesis):
  - `x86_64`: `xor dst, imm` (32-bit signed immediate) or `xor dst, src`.
  - `arm64`: `eor dst, lhs, rhs` (register-register; immediate materialized via existing
    explicit scalar constant rules just like `&`/`|`).
- Update `lang/ode_hl.py` `_validate_spec_expr` to allow scalar `^`, `&`, `|` in
  `maintains` / `check` / `decreases` clauses once the verifier supports them.

### 4. Follow-Up (Phase 2 — Optional Byte Bit-Decomposition Tag)

Phase 1 makes every specification written directly with scalar `^`, `&`, `|` verify
in a single hardware `xor`/`and`/`or` instruction with zero splits and zero loops.
As an optional Phase 2, adding a small proof-stream tag (`t bitxor` / `t bitand` /
`t bitor` for `0 <= x, y <= 255`) decomposes a byte-bounded `Known.xor`/`and`/`or`
into 8 bit variables pinned by the exact linear `{0,1}^2` hull, allowing a single
hardware `xor`/`eor` instruction to prove even against legacy arithmetic-loop specs
such as `aes_sbox16_spec.ode` (`xorb_acc`) and `aes128_encrypt_spec.ode` with zero
branch splits.

## Soundness & Verification Plan

1. Prove `symXor_sound`, generalized `symAnd_sound`, `wbin` scalar `^`/`&`/`|`,
   `SRes` bit-XOR, trace non-interference (`SoundTrace.lean`), and `s.tab` preservation
   (`SoundCallL.lean`) in Lean 4 with zero `sorry`, zero `set_option maxHeartbeats`,
   and all 11 top-level theorems in `proof-core/test_sound.py` unchanged.
2. Mirror every rule identically in `proof-core/verify2-rs` and verify both `x86.tab`
   and `arm64.tab` against real silicon (`core/cross.py`, `arm64/cross.py`,
   `arm64/agree/Agree.lean`).
3. Causal tests + adversarial soundness tests (confirming non-0/1 `a & b` and `a ^ b`
   refuse false `<= 1` / `<= 255` bounds when inputs exceed those ranges).
