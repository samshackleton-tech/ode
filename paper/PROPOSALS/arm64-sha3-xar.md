# Proposal: ARMv8.2-A+SHA3 `xar_2d` Vector Instruction for Fast Verified AArch64 BLAKE3

## Motivation

In `b3-ode-verified`, the single-threaded AArch64 BLAKE3 kernel (`blake3_ode_aarch64.o`)
currently runs classic 4-lane NEON (`wide4_fast_arm64.ode` + `compress_arm64.ode`),
which emits 4 instructions per 32-bit rotation (`eor` + `ushr` + `shl` + `orr` for
rotations by 12, 8, and 7 bits) and measures `1.17 GiB/s` (64 B), `2.30 GiB/s`
(4 KiB), and `2.18 GiB/s` (1 MiB) on Apple M6 against `~7.07 GiB/s` for the
hand-written assembly backend.

AArch64 processors with the `FEAT_SHA3` extension (Apple M1–M6, AWS Graviton 3/4,
Neoverse V1/V2/N2) provide `XAR Vd.2D, Vn.2D, Vm.2D, #imm6`: exclusive-OR followed
by a 64-bit lane right-rotation by `imm6` (`0..63`) in one instruction. In the
"dup layout" — where each 32-bit BLAKE3 state word `w` is stored duplicated
`[w, w]` inside a 64-bit lane (`[w0, w0, w1, w1]`) — `xar vD.2d, vN.2d, vM.2d, #k`
computes `rotr32(vN ^ vM, k)` in **one single-cycle instruction** for all four
BLAKE3 rotation counts (`16, 12, 8, 7`) while `add vD.4s, vN.4s, vM.4s` continues
to add both 32-bit copies identically. That collapses a half-G from 20 instructions
(`~28` cycles) to 10 instructions (`~16–18` cycles) with zero temporary vector
registers, enabling both faster single-block compression and parallel 2-pair
(`wide4_sha3`) chunk hashing, while preserving runtime fallback (`needs sha3 if plat == 1`)
for baseline ARMv8.0 CPUs.

Adding `xar_2d` requires only **1 new row** in `arm64/arm64.tab` (`74 -> 75`),
**zero** new `Node` constructors in `proof-core/Core.lean`, and **zero** hidden
multi-instruction compiler lowerings.

## Exact Design

### 1. ISA Table (`arm64/arm64.tab`: `74 -> 75` rows)

Declare processor feature `+ sha3` and add one row under `# -- vectors of four 32-bit lanes`:

```text
+ sha3               # the SHA3 extension (`xar` 64-bit lane XOR-and-rotate)
...
xar_2d       | xar vX.2d, vY.2d, vZ.2d, I   | .xar_2d X Y Z I      | X = xar64(Y, Z, I)
             = 11001110 100 ZZZZZ IIIIII YYYYY XXXXX ; needs=sha3
```

- Encoding matches Arm ARM `A64.simd_dp.crypto3_imm6.XAR_VVV2_crypto3_imm6`
  (`bits[31:21] = 0b11001110100`, `Rm = Z`, `imm6 = I` in `0..63`, `Rn = Y`, `Rd = X`).
- Standalone `arm64/` package: `arm64/word.py` and `arm64/asm.py` already handle
  `vX.2d`, 6-bit immediates `I`, and `needs=sha3` without modification.
  `arm64/test_arm64.py` and `arm64/cross.py` assemble with `-march=armv8.2-a+sha2+sha3`
  and verify 100 random instances × 2 encodings directly on Apple Silicon hardware.

### 2. Concrete Semantics (`core/conc.py`, `proof-core/Machine.lean`)

On four 32-bit lanes `Y = [y0, y1, y2, y3]`, `Z = [z0, z1, z2, z3]`, and immediate
`I` (`s = I % 64`):

- Split into two 64-bit lanes `(l0, h0) = (y0 ^ z0, y1 ^ z1)` and `(l1, h1) = (y2 ^ z2, y3 ^ z3)`.
- For each 64-bit lane `u = lo + hi * 2^32`, compute the 64-bit right rotation
  `r = rotr64(u, s)` and unpack back into two 32-bit lanes `(r % 2^32, (r >>> 32) % 2^32)`.
- Equivalent split-32 formulation (proved identical for all `lo, hi < 2^32`, `0 <= s < 64`):
  - `s = 0`: `(lo, hi)`
  - `s = 32`: `(hi, lo)`
  - `0 < s < 32`: `((lo >>> s) | ((hi << (32 - s)) % 2^32), (hi >>> s) | ((lo << (32 - s)) % 2^32))`
    — which reduces to `(rotr32(lo, s), rotr32(lo, s))` whenever `lo = hi`.
  - `32 < s < 64` (`r = s - 32`): same formula with `(lo, hi)` swapped
    — which reduces to `(rotr32(lo, r), rotr32(lo, r))` whenever `lo = hi`.

### 3. Symbolic Verifier Semantics (`proof-core/Core.lean` & `proof-core/verify2-rs`)

Zero new `Node` constructors are added to `Core.lean` or `verify2-rs`.
`wXar64Pair(a0, a1, b0, b1, k, t)` computes `l = wXor a0 b0`, `h = wXor a1 b1`,
and applies the exact split-32 cases above using existing `wRotr`, `wShr`, `wShl`,
and `wOr`:
- When `l == h` (the hash-consed dup layout `[w, w]`), `wXar64Pair` directly emits
  `(wRotr l s, wRotr l s)` for `0 < s < 32` (and `(wRotr l (s - 32), wRotr l (s - 32))`
  for `32 < s < 64`), producing the exact `Node.rotr (Node.xor y z) s` term that
  BLAKE3's specification matches in one step.
- When `l != h` (general 64-bit lane rotation, e.g., SHA-3/Keccak or SHA-512),
  `wXar64Pair` emits the exact cross-word `wOr (wShr ..) (wShl ..)` terms, remaining
  100% sound and complete for all 64-bit lane values and all `0 <= I < 64`.

### 4. Proofs, Parity, and Reliance-Set Guarantees

- **Lean 4 verifier soundness (`proof-core/SoundVec.lean`, `Plain.lean`, `SoundTrace.lean`):**
  Prove `wXar64_sound` and wire `xar64` into `symLanes_sound`, `lanesPlain`, and
  `symLanes_trace_sound` with zero `sorry`, zero `maxHeartbeats`, standard axioms
  `[propext, Classical.choice, Quot.sound]`, and all 11 theorems in
  `proof-core/test_sound.py` unchanged.
- **LNSym ISA agreement (`arm64/agree/Agree.lean`):**
  Prove `ArmAgree.agree_xar_2d` against LNSym's `.cryptoXar` / `evalCryptoXar`
  (`75/75` rows verified, standard axioms only).
- **Independent Rust verifier (`proof-core/verify2-rs`):**
  Implement matching `w_xar64` in `word.rs` and `"xar64"` in `step.rs`; confirm
  100% `odeverify`/`ode-verify2` parity on both dup-layout and general-lane tests.
- **Feature-flag discipline:**
  `xar_2d` carries `needs=sha3`. Any function executing `xar_2d` without `needs sha3`
  or a proven `needs sha3 if plat == 1` guard is refused by both verifiers.
- **Compiler & HL Ode:**
  Zero hidden multi-instruction lowerings (`EXPLICIT_MULTI_INSN_OPS` stays empty).
  AArch64 assembly blocks (`for arm64`) write `xar vD.2d, vN.2d, vM.2d, #k` directly;
  `lang/test_hl_matrix.py`'s AArch64 row ratchet updates explicitly from `74` to `75`.
