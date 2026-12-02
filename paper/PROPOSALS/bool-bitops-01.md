# Proposal: Non-Splitting `0/1` Bitwise `&` and `|` in `Core.lean` and `verify2-rs`

## Motivation

In constant-time decoders and validators (`ct_base32_decode`, `ct_base64_decode`,
and similar multi-byte codecs), a function checks 4–8 input bytes per group and
combines the resulting `0/1` validity flags into one accumulator without branching
on values kept out of the trace.

Previously, combining eight `0/1` flags required chaining conditional selects
(`cmov*` / `csel`), which splits symbolic execution into up to `2^8 = 256` paths
for a single group. Across `hl-default-v26` and `hl-default-v26-r2`, 100% (13/13)
of constant-time task failures hit branch/select split exhaustion. Meanwhile,
writing the natural constant-time hardware idiom `ok := ok & flag` failed because
`symAnd` refused any non-constant second operand, and `bad := bad | err` lost the
exact `0/1` upper bound (`v <= 1`) and sub-additivity (`v <= x + y`).

## Exact Specification

No ISA table rows or proof-stream tags change. Three minimal, sound rules are
added symmetrically to `Core.lean` (with full Lean soundness proofs in
`SoundState.lean`, `SoundStep.lean`, `SoundSpec.lean`, `SoundTrace.lean`) and
`verify2-rs`:

1. **`Known.and` and `symAndBit` on two non-constant operands:**
   When neither operand of `and64(x, y)` has a known constant value:
   - Discharge `0 <= x`, `x <= 1`, `0 <= y`, and `y <= 1` via `entail` (zero
     proof items consumed when already plainly in `s.facts`).
   - Reuse an existing `Known.and v x y` (commutatively), or introduce one fresh
     variable `v = s.nvars` recorded as `Known.and v x y` with linear facts
     `0 <= v`, `v <= M64 - 1`, `v <= 1`, `v <= x`, `v <= y`, and `x + y - 1 <= v`.
   - Soundness: for all `xa, xb in {0, 1}`, `(xa &&& xb) % M64 = xa &&& xb`
     uniquely satisfies all six inequalities (`1` iff `xa = 1 and xb = 1`, else `0`).

2. **`orBound` / `symOrBitKnown` for 1-bit values:**
   Extend `orBound`'s bit-width list from `[8, 16, 32]` to `[1, 8, 16, 32]`. When
   `k = 1` (both operands are plainly bounded by `1`), emit both `v <= 1` and
   `v <= x + y` alongside the existing `0 <= v`, `v <= M64 - 1`, `x <= v`, `y <= v`.
   - Soundness: for all `xa, xb in {0, 1}`, `xa ||| xb <= 1` and `xa ||| xb <= xa + xb`,
     uniquely determining `xa ||| xb` (`0` iff `xa = 0 and xb = 0`, else `1`).
   - Compatibility: existing 8/16/32-bit `symOrKnown` proof streams are identical.

3. **Non-splitting `0/1` specification conditionals (`SRes.bit` / `bitCmp`):**
   In `sbin` and `sevalWith` (and `verify2-rs` `eval_cond_val`), when comparing an
   symbolic `0/1` row (`constOf = none`, `0 <= r <= 1` plainly in `s.facts`)
   against `0` or `1` with `==` or `!=`, return a symbolic bit `SRes.bit r` (or
   `1 - r`) rather than demanding a `compare` proof token. In `ifx`, symbolic bits
   compose through `&&`, `||`, and `0/1`-valued branches (such as `if b32_ok(c) == 0 then 0 else ok`)
   via `symAndBitKnown` and `symOrBitKnown`, hitting the exact `Known.and`/`Known.or`
   variable produced by the machine `&`/`|` instructions with zero path splits.

## Effect on Verification and Performance

Combining `N` validity flags with `&` or `|` emits 1 native instruction per flag,
0 conditional selects, and 1 symbolic path (reducing verification work from
`O(2^N)` to `O(N)` while generating faster branchless native code on both x86-64
and AArch64).
