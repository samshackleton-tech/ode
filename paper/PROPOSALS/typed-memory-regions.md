# Proposal: Typed Memory Regions for Ode (`bytes` vs. `u32` Words)

**Status:** Implemented (Lean kernel `Contract.lean`/`Reader.lean`/`Core.lean`, full 29/29 Lean soundness proof `Sound*.lean`, independent Rust verifier `verify2-rs`, statement generator `statement.py`, High-Level Ode compiler/diagnostics, and repo-wide migration to `N bytes` vs. `N u32`).  
**Adopted Syntax:** `n bytes` (dynamic byte run), `N bytes` (fixed byte run: 1 register, true bytes `a[i]`, unaligned `.u32(off)`, `len(a) == N`), and `N u32` (fixed 32-bit word run: `4 * N` bytes, automatic `align <name> 4`, word-modeled `fixed`/`inout`, direct word specs `a[0..N]` with zero `words()`/`bytes_of()` wrappers). Legacy `word_out_bytes` (`N bytes` as words) has been completely removed.  
**Motivation:** Across suites `v32`–`v36`, coders repeatedly hit the silent split between `a: 16 bytes` (a fixed-count word-run whose reads must be constant 4-byte-aligned word/vector loads and whose identifier cannot be indexed by byte `a[i]`) and `a: n bytes` (a variable-length byte-run whose reads are byte-addressed `a[i]` and `.u32(off)`). Writing the same word `bytes` for two different memory models causes surprise errors (`the name step stands for nothing here`, `a read of a run of a fixed count`).

---

## 1. Design Question: "All Bytes" vs. Typed Regions

Two options were considered:

1. **Byte-only flat model:** Treat `a: 16 bytes` as sugar for `a: n bytes` with `n == 16`, so every region supports byte, word, and vector access uniformly.
   - *Advantage:* One concept; zero mode errors.
   - *Drawback:* Blurs the distinction between byte-oriented slices (parsers, variable-length streams) and word/SIMD-oriented fixed arrays (hashes, block ciphers), and forces the verifier to bridge byte rows (`wrote`/`bytes`) and 32-bit word terms (`wroteW`/`tab`) on every buffer.

2. **Typed memory model (recommended — Wirth / Rust style):** Distinguish byte slices/arrays from word slices/arrays **in the parameter type itself**, so both coders and the compiler see immediately whether a region holds `u8` bytes or `u32` words:

| Meaning | Legacy syntax | Proposed typed syntax | Allowed operations | Specification view |
|---|---|---|---|---|
| Variable-length bytes | `a: n bytes, n: number` | `a: [u8; n], n: u64` *(or `a: n u8`)* | `a[i]`, `a.u32(off)`, `a.u64(off)` at any in-bounds `i` | Byte sequence `a[i]` (`0 <= a[i] < 256`), `len(a) == n` |
| Fixed-length bytes | *(forced awkward `a: n bytes` + `requires n == 16`)* | `a: [u8; 16]` | `a[i]`, `a.u32(off)`, `a.u64(off)` at any `0 <= i < 16` | Byte sequence `a[i]`, `len(a) == 16` |
| Fixed-length 32-bit words | `a: 64 bytes` *(misleading!)* | `a: [u32; 16]` | `a[i]` (32-bit word `i`), `a.u32x4(i)` (4 words at `4*i`), `a.u32x16(i)` | Word sequence `a[i]` (`0 <= i < 16`), no `words(a)` wrapper needed |
| Variable-length 32-bit words | *(unavailable)* | `a: [u32; n], n: u64` | `a[i]` at `0 <= i < n` (byte offset `4 * i`, aligned) | Word sequence `a[i]`, `len(a) == n` |

---

## 2. Why Typed Regions Fit Ode Better Than "All Bytes"

1. **No silent mode switch on a single keyword:** Today `a: 16 bytes` and `a: n bytes` look identical except for a literal vs. a variable, yet obey completely different verifier rules. With `[u8; 16]` vs. `[u32; 4]`, the type **is** the model:
   - `[u8; 16]` is genuinely 16 bytes (just `[u8; n]` with `n == 16` — zero surprise when a coder writes `a[i]`).
   - `[u32; 4]` is genuinely 4 little-endian 32-bit words (directly mapped to the verifier's word table `tab` and `wroteW`, removing the `words(a)` / `bytes_of(...)` ceremony).
2. **Natural C / Rust FFI mapping:**
   - `[u8; N]` / `[u8; n]` ↔ `const uint8_t *` / `uint8_t *` (`*const u8` / `*mut u8`).
   - `[u32; N]` / `[u32; n]` ↔ `const uint32_t *` / `uint32_t *` (`*const u32` / `*mut u32`, naturally 4-byte aligned, or explicit byte-offset view when reading from `[u8; N]`).
3. **Explicit, zero-cost view conversions when both are needed:**
   - Reading 4 little-endian bytes from `a: [u8; N]` as a `u32` remains `a.u32(byte_off)` (or `load_u32_le(a, off)`).
   - Writing a 32-bit word into `out: [u8; N]` remains `out.u32(byte_off) := w` (lowering to byte-mode `symStoreBytes` so mixed 4-byte + 1-byte tail writes work cleanly on `[u8; N]`).
   - A fixed `[u32; K]` output buffer stays strictly word-typed (`out[i] := w` or `out.u32x4(i) := v`), so `Core.lean`'s fast `wroteW` word verifier stays small (protecting Meter 2).

---

## 3. Impact on Verifier Soundness, Contracts, and Meter 1 / Meter 2

- **Meter 1 (`paper/ODE.pdf`):** Replaces two subtly conflicting meanings of `bytes` with one orthogonal `[T; len]` type rule (`T ∈ {u8, u32}`, `len` constant or parameter).
- **Meter 2 (`Core.lean`):** Very small delta — `[u8; N]` lowers to the existing `regions` byte-run with an implicit `len = N` bound (zero new Lean byte semantics!), while `[u32; K]` maps directly to existing `fixeds`/`outs` word-runs.
- **Canonical `.ocl` compatibility:** Existing `.ocl` contracts keep their exact canonical bytes unless migrated; new typed syntax can either canonicalize cleanly to `[u8; N]`/`[u32; K]` in a deliberate revision or desugar `[u8; N]` to `n bytes` + `requires n == N` on day one.

---

## 4. Open Decisions for Review

1. **Syntax:** Prefer Rust-like `[u8; N]` / `[u8; n]` / `[u32; N]` or Ode-like `N u8` / `n u8` / `N u32`?
2. **Migration (TOOWTDI):** Once chosen, migrate existing tasks/examples to the typed form and retire the ambiguous `16 bytes`-means-words rule rather than keeping both permanently.
3. **Word alignment on `[u32; N]`:** Should `[u32; N]` carry implicit 4-byte alignment in C/Rust FFI (matching `uint32_t *`), or remain safe at any byte offset like `vmovdqu`/`ldr`?
