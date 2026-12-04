# Proposal: 1-Byte Stores and Loads on Local Stack Buffers (`frameB`)

**Status:** Approved for implementation (7.4).  
**Motivation:** Byte-oriented crypto and parsers (ChaCha20-Poly1305 keystream/block staging, AES-GCM padding, Base32/Base64) naturally stage small 16–64 byte blocks in a local stack `buf tmp[64]` using 1-byte stores (`tmp[i] := b`) and 1-byte loads (`tmp[i]`). Previously `Core.lean` tracked only 8-byte scalar cells (`frame`) and 4-byte word cells (`frameW`), causing `lang/ode_hl.py` to reject `tmp[i] := b`.

---

## 1. Symbolic State Extension (`Core.lean`)

Add one minimal field to `Sym`:

```lean
frameB : List (Int × Row) := []   -- 1-byte scalar cell at entry-relative RSP offset `o`
```

And one 1-byte frame bounds predicate mirroring `inFrame`:

```lean
def inFrameB (ctx : Ctx) (s : Sym) (c : Int) : Bool :=
  match s.sp with
  | some sp => decide (sp ≤ c) && decide (c + 1 ≤ 0) && decide (-(ctx.contract.stack : Int) ≤ c)
  | none => false
```

No new ISA table rows are required: `x86.tab` already provides `mov8_mr` / `mov8_mi` / `movzx8_rm` and `arm64.tab` already provides `strb` / `ldrb`.

---

## 2. Store, Load, Invalidation, and Trace Rules

1. **1-byte frame store (`symMemStore` on `.frame c` with `memSize f = some 1`):**
   - Requires `inFrameB ctx s c = true`, `0 ≤ x` (`entail s.facts x`), and `x ≤ 255` (`entail s.facts (Lin.sub (Lin.const 255) x)`).
   - Stores `(c, x)` into `frameB`, replacing any existing `frameB` entry at `c`.
   - Invalidates overlapping entries in `frame` (`!(o + 8 ≤ c ∨ c + 1 ≤ o)`), `frameW` (`!(o + 4 ≤ c ∨ c + 1 ≤ o)`), and `spill := []`.
   - Trace marks (`SMarks`): clear any 8-byte `fq` cell overlapping `[c, c + 1)` (conservative and sound: a 1-byte write into an 8-byte frame slot drops its 8-byte clean-frame mark; trace-equal code reading/writing bytes kept out of the trace requires no clean mark on `frameB`).
2. **1-byte frame load (`symLoad` on `.frame c` with `size = 1`):**
   - Requires `inFrameB ctx s c = true`.
   - Looks up `c` in `s.frameB`; if present as `v`, returns `(.lin v, s)` (which carries `0 ≤ v ≤ 255` by invariant). Otherwise refuses with `"a read of the frame where nothing was written"`.
3. **Overlap invalidation by wider frame writes:**
   - Every 8-byte `symMemStore` to `.frame c`, 4-byte `symStore4` / `symStoreWords` to `.frame o` (width `4*w`), `symSpill` (64 B at `o`), and `symCallF` writing `[cw, cw + n)` filters `s.frameB` to drop entries overlapping the written byte span.
   - Loop/join generalization (`symPlace`) clears `frameB := []` (matching `frameW := []`), preserving full precision across straight-line code and `unroll` loops.
   - Standard calls (`symCall` / `symCallW`) preserve `frameB` because callees cannot touch caller frame bytes `[sp, 0)`.

---

## 3. Soundness Invariants (`SoundState.lean`, `Sound*.lean`)

- **`WF.frameB`:** `∀ o v, (o, v) ∈ s.frameB → bounded s.nvars v`.
- **`Holds.frameB`:**
  ```lean
  ∀ o v, (o, v) ∈ s.frameB →
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 1 ≤ 0 ∧
    (load st.mem ((s0.reg RSP : Int) + o).toNat 1 : Int) = ev ρ v ∧
    0 ≤ ev ρ v ∧ ev ρ v < 256
  ```
- **All 11 top-level Lean theorems** in `proof-core/test_sound.py` remain unchanged, proved completely with standard axioms only and no heartbeat overrides.
- **Independent Rust verifier (`proof-core/verify2-rs`):** Add matching `frame_b: HashMap<i64, Row>` with identical bounds, overlap invalidation, and `load 1` / `store 1` handling, verified by `test_verify2.py` and `test_verify2_soundness.py`.

---

## 4. High-Level Ode (`lang/ode_hl.py`)

Remove the `1-byte store ... to a stack buf is not supported` restriction in `ode_hl.py` so `tmp[i] := b` and `tmp[i]` lower 1-to-1 to `mov byte ptr [rsp + off], r8` / `movzx r32, byte ptr [rsp + off]` on x86-64 and `add tmp, sp, off; strb/ldrb` on AArch64 at constant offsets (including inside `unroll` loops). Note: `mov8_mr` writes `low8(S)`, so the value written must satisfy `0 ≤ v ≤ 255` (e.g. `u8`, `x & 255`, or a byte loaded from a buffer).
