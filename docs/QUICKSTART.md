# Ode Quickstart

*Language Report: [`paper/ODE.pdf`](../paper/ODE.pdf) (Revision 22); printable edition: [`paper/quickstart.pdf`](../paper/quickstart.pdf); auditor guide: [`docs/ODE-FOR-AUDITORS.md`](ODE-FOR-AUDITORS.md).*

An Ode file (`.ode`) pairs pure specification (`def`) with code (`fn`) lowered deterministically in written order with zero hidden spills. A prover (relied on for nothing) finds `.proof`, and `ode audit` checks ELF64 `.o` bytes against canonical contract `C` (embedded `.ode.ocl` or `--contract FILE`) via Lean 4 `odeverify`, standalone Rust `ode-verify2`, or `--verifier both`. Concluding that `.o` meets an ordered contract rests on three premises: (1) *verifier soundness*—accepted `.statement` + `.proof` implies conforming decoded instructions on table semantics; (2) *front-end binding & decoding (relied on, not Lean-proved)*—Python `ode audit` checks the ELF64 subset, resolves `C` (checking `ode_<BLAKE3(C)>` when `.ode.ocl` is embedded), translates `C` and local helper contracts into `.statement`, binds spans and relocated calls, and accounts for `.text` from offset `0` via verified spans plus validated NOP padding; and (3) *release expectation*—only match mode (`--expect-contract` / `--contract`) binds `C` to Bob's ordered contract alongside `TARGET` and `ABI`. `ode audit` stops at `.o`; linking relies on the linker/loader (mapped spans, direct in-range `.text` relocations, entry resolution, W^X). `shown` models wrapping ops modularly (`+%`/`-%` mod 2^64; vector `+%` mod 2^32) and never rules out contract omissions, post-link edits, or microarchitectural channels. Foreign C/Rust prototypes pass region params as pointers (`const uint8_t *`/`uint8_t *`; `*const u8`/`*mut u8`), declare every scalar param—including `u8`/`u32` of width `w`—as full-width `uint64_t`/`u64` in `[0, 2^w - 1]`, and declare scalar returns as `uint64_t`/`u64` (`void`/`()` for void exports).

---

## 1. A First Program: `all_zero`

`all_zero` tests whether every byte of an `n`-byte buffer is zero: on `[0, 0]` it returns `1`; on `[0, 7]`, `0`; on `[]`, `1`. One portable `.ode` file (`paper/examples/all_zero_hl.ode`) holds the specification (`def`), the contract (`fn`), and a single structured body that compiles and dual-verifies for both `x86_64` (13 instructions, 48 B) and `arm64` (13 instructions, 52 B):

```ode
def zero_from(a, at) {
    if at == len(a) then 1
    else if a[at] != 0 then 0
    else zero_from(a, at + 1)
}

def zeros(a) { zero_from(a, 0) }

fn all_zero(a: n bytes, n: number)
    returns zeros(a)
    trace depends on a, n
    stack 0
{
    for i in 0..n
        maintains zeros(a) == zero_from(a, i)
    {
        if a[i] != 0 { return 0 }
    }
    return 1
}
```

How to read it:

- Every `def` is pure mathematics over `nat`, modular 32-bit `word`s / 64-bit `counter`s, lists, and records; `fn` binds that specification to machine code.
- `a: n bytes` grants read-only access to `[a, a + n)` (`n: number` is a legacy alias for `u64`, `[0, 2^64)`; `u32` is `[0, 2^32)`, `u8` is `[0, 255]`). With no `ensures`/`writes` output region, any write to caller memory is refused.
- `returns zeros(a)` fixes the return value; `trace depends on a, n` permits early exit (§4 covers trace-equal code); `stack 0` caps stack use below the caller's return slot (computed automatically when omitted on non-recursive `fn`).
- With identical canonical contracts (`stack 0`, no `needs`), x86-64 and AArch64 share the exact same 52-char contract ID (`jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika`). When two targets change any emitted clause, signature, or reachable definition (`stack 8` vs. `16`, `needs avx`, alignment), their canonical bytes—and, subject to BLAKE3 collision resistance, their IDs—differ.

---

## 2. Checking, Packing, and Dual Auditing

Run all commands from the repository root (`python3 lang/ode_tool.py ...`, abbreviated `ode ...`). `--target` selects the target ISA (`x86_64` or `arm64`); `--arch NAME` or `--all-archs` selects calibrated microarchitecture pipeline models for static advice:

```sh
# Development: compile, prove, and verify one target
python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64

# Instant variable-to-register map, lowered assembly, and static pipeline advice (no Lean)
python3 lang/ode_tool.py advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs

# Release: emit ELF64 object (.o with embedded .ode.ocl) + separate .proof
# --fn defaults to the last fn in SRC; --c-abi exports the C ABI; --verifier both runs Lean + Rust
python3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \
  --verifier both --out /tmp/all_zero.o --proof /tmp/all_zero.proof

# Audit (mode 1: match independently expected contract ID obtained from your spec/registry, never the .o)
python3 lang/ode_tool.py audit /tmp/all_zero.o --proof /tmp/all_zero.proof --verifier both \
  --expect-contract jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika
```

Recorded output of `ode audit --verifier both --expect-contract ...`:

```text
BINARY:   /tmp/all_zero.o
  AUDIT MODE:        match independently expected contract
  TARGET:            arm64
  ABI:               AAPCS64 (arm64 C ABI)
  BLAKE3(binary):    nxg2iozru6ui6jwlmahegzri5gkveo3e552ne4lyz2ijwp55yl6a
  BLAKE3(contract):  jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika  (embedded .ode.ocl)
  SYMBOL:            ode_jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika
  OBLIGATIONS:       requires=0, needs=none, stack=0
  TRACE POLICY:      trace depends on a0, a1
  COVERAGE:          100% of .text (1 function, 13 instructions, 52/52 B; 1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)
  FRONT END:         ELF64 + decoder (Python)
  VERIFIERS:         odeverify (shown), verify2 (shown)
  VERDICT:           shown
```

After flag validation (`--glossary` requires `--show-contract`, else exit `2`), `ode audit` selects its mode: (1) `--expect-contract ID` or `--contract FILE` selects **match independently expected contract** (mismatch returns `refused`); (2) else `--show-contract` selects **review embedded contract** (`--glossary G` adds display names outside the hash); (3) else **validate embedded contract**. `--verifier verify2` runs standalone Rust `ode-verify2` without Lean (not backed by Lean's soundness proof); both verifiers check the same `.statement` and `.proof` (`r ...` rows are order-independent; control tags and bottom-up callee order remain ordered).

### Verifier Verdicts, Tool Outcomes, and Exit Statuses

| Outcome | Tool(s) & exit | Meaning | Next action |
|---|---|---|---|
| **`shown`** | `audit`, `pack` (`0`); `check` (`0`, or `2` if `budget FAIL`) | Every selected verifier accepted every path of `.statement` under the contract and table semantics. | Run `ode audit OBJ --proof PROOF --expect-contract EXPECTED_ID --verifier both`; confirm `TARGET`, `ABI`, `COVERAGE: 100% of .text`. |
| **`refused with a proof`** | `check`, `refute` (`1`) | Concrete table-semantics execution on an admissible input disagrees with the contract. | Fix code or contract using the printed failing input. |
| **`no proof found`** / `refused` | `check`, `pack`, `audit`, verifiers (`1`) | Prover stopped on an obligation (or `ODE_PROVE_MAX_FACTS`), or audit/verifier rejected proof, ELF, or ID. | Strengthen `maintains`/`writes`/`join`, factor a helper, or inspect the ELF/ID error. |
| **`budget FAIL`** / CLI or syntax error | `check`, `advise`, parser (`2`) | Syntax/type/register/CLI error, or author `budget`/`--max-*` exceeded. Never alters `ode audit`. | Fix syntax/flags or adjust `budget` (raising contract `stack` changes `.ode.ocl` ID). |
| **`run`** / sampled check | `spec-test` (`0`), `refute` no-hit (`0`) | Concrete execution without a proof (never a verification verdict). | Verify with `ode check` and `ode pack` / `ode audit`. |

---

## 3. Structured Language and Memory Model

High-Level Ode lowers statements deterministically in written order with lexical block scoping and explicit register/stack control (`ode advise SRC --asm` prints each variable's register or explicit stack slot):

| Construct | Syntax | Deterministic lowering & proof semantics |
|---|---|---|
| Scalar locals | `let x := e`, `var i: u64 := 0`, `var w: u32 := 0`, `var b: u8 := 0`, `{ ... }` | Allocates one hardware register (`u64`/`number` `[0, 2^64)`, `u32` `[0, 2^32)`, `u8` `[0, 255]`). `u32` and `u8` carry automatic bounds across loops and `join`; lexical `{ ... }` blocks and dead parameters free registers immediately. |
| Explicit stack slots | `stack(x86_64) a, b`, `stack var x: u64 := 0` (`u32`/`u8`/`u32x4`), `stack(x86_64) p: n bytes`, `buf tmp[64] align 64` | Explicit frame slots—zero hidden spills (`stack(arch)` stripped from `.ocl`). Grouped `stack(arch) a, b` moves params/locals in one line. Regs: `x86_64` 12 scalar (6 callee-saved), 14 `u32x4`; `arm64` 22 (10), 22. `buf align A` aligns to the 16 B frame base; byte-ensuring calls fill local `buf`s (`buf[i]`/`buf.u32(i)`/`buf.u64(i)` reads—including across `join`—& fixed-size read-only args; trace-clean `ensures` bytes may drive branches, indices, and trace-visible slices). |
| Exact & wrapping arithmetic | Exact: `+`, `-`, `a * K` (`K` a constant), `+=`, `-=`; Wrapping mod `2^64`: `+%`, `-%`, `+%=`, `-%=` | Exact ops prove no 64-bit unsigned overflow/underflow. Wrapping ops emit hardware wraparound (`wrap` marker), e.g., `(c -% 65) <= 25`. |
| Bitwise & shifts | `a & b`, `a \| b`, `a ^ b`, `a << k`, `a >> k` | Scalar `&`, `\|`, `^` work on bytes and `u64` in code and specs (`0/1` flags, byte and affine-sum width bounds, `(a ^ b) ^ b == a`, constant contiguous `&` masks); shifts take constant `k`. |
| Branchless select | `select(cmp, t, f)` | Lowers to `cmp` + `cmov*`/`csel`. **Eager evaluation:** both arms evaluate before selection and must meet all obligations (bounds, shift, preconditions, exact arithmetic, trace policy; register values kept out of the trace may be selected freely; use `-%`/`+%` in dead arms if exact `-` could underflow). |
| Scalar memory & modes | `a[i]`, `a.u32(i)`, `a.u64(i)`, `out[i] := v`, `out.u32(i) := v`, `out.u64(i) := v` | Read-only `a` reads `[a, a+n)`; write-only `out` forbids reads (`in-out` allows `wroteW` read-back). Byte runs `a: n bytes` / `N bytes` support `a[i]`, unaligned `.u32(i)`, `len(a) == N` (16-bit: `std/bytes.ode`). Word runs `a: K u32` require 4-byte alignment, direct word specs `a[0..K]`, and const 4-aligned loads (`unroll` folds `i`). |
| Bounded returns | `fn f(...) -> u32`, `-> u8`, `returns E below N` | Proves `ret < 2^32` / `256` / `N` at every `ret` and supplies that bound to callers (`below N` refines any return type). |
| Alignment, disjointness, prefetch, streams | `requires aligned(x, A)`, `disjoint(a, b, G)`, `prefetch_l1`/`prefetch_nta`, `stream_u32x4`/`u32x16`/`u64x2`/`u32x4x2` | `aligned(x, A)` (power-of-two `A >= 2`) proves `x & (A-1) == 0`; `disjoint(..., G)` (`G > 0`, e.g., `1`/`64`/`128`/`4096`) propagates across slices; prefetches are trace-checked; `vmovntdq` requires 16/64 B alignment. |
| Runtime loops | `for i in lo..hi [step k] [maintains ...] [writes ...]`, `while cond [maintains ...] [writes ...] decreases E` | Counted `for` requires `lo <= hi` and `(hi - lo) % k == 0` when nonempty (`k > 0`), reaches `i == hi` on exhaustion unless exited via `return`/`break`, and tracks `lo <= i <= hi` and `decreases hi - i`; `while` proves termination via `decreases E`. |
| Compile-time replication | `unroll i in lo..hi [step k] { ... }` | Expands straight-line in **both** High-Level Ode and raw `asm`. Proof search uses `ODE_PROVE_MAX_FACTS` (default `1600`; `=0` disables cap) and reports the `.ode` line when hit so you can insert `join maintains ...` or factor a helper. |
| Acyclic branch merge | `join maintains fact1, fact2` | Merges `k` `if`/`else` diamonds into `2k` proof segments instead of `2^k` paths and resets accumulated linear facts. Preserved stack slots (`keep_slot`) and vector regs (`keep_vec`) survive across `join` and loops. |
| Calls & tail calls | `let r := helper(a, b)`, `return helper(a, b)` | Private calls derive `preserves` (up to 12 reg args; C ABI: 6 on `x86_64`, 8 on `arm64`); write-only `out: N bytes` callers compose `ensures out = f(...)` callees. `return helper(...)` to an earlier callee emits a tail jump (`jmp`/`b`) when frame/ABI/footprint match; direct self-recursion emits `call`/`bl` + `ret`. |

**Loop invariant tips:** With `ensures out = f(args)` on `out: N bytes`, write `writes out[.. j] = f(args)` (no `0` before `..`), `writes out[j ..] = f(args)`, or `unroll` writing `out[0..N-1]` when `f` is `[e(i) for i in 0..N]`. State scaling bounds (`maintains acc <= K * i`) and progress equations (`maintains pred(buf, 0, n) == pred(buf, i, n)`). Use `unroll r in 0..N { ... }` for fixed rounds over stack `buf`s.

---

## 4. Multi-File Namespaces (`use`) and Trace Policies

The **trace** is the sequence of instruction addresses executed and memory addresses accessed (including prefetches). For any linked program `p` and contract accepted by `verdictAll` (`shown`), and any two valid entry states agreeing on `rip`, `.rodata` bases `data`, initial `trace`, `rsp`/`sp`, return address (`[rsp..rsp+8)` / `x30`), buffer pointers, region lengths, and every expression in `trace depends on`, `verify_all_trace` proves both plain terminating runs emit identical traces. (Speculation, power draw, and variable latency lie outside the architectural model.)

- Omitting `trace depends on` (or writing `trace depends on nothing`) allows only fixed entry pointers and declared region lengths (`n` in `a: n bytes`) in the trace; no other scalar argument and no buffer byte is allowed unless listed.
- Explicit `trace depends on n` remains accepted; computed disclosures (`trace depends on same_ct(want, tag)`) bound trace dependence to the named predicate.

Every `.ode` file is a closed local namespace; `use alias = "DIGEST"` pins an exact 52-char BLAKE3-256 digest (`std/` is in the default hash-matched store; add `--store DIR` for other stores). The digest resolves either a `.ode` source module (`ode hash file.ode`, qualified `alias.name`) or a compiled, audited contracted library (`.o` + `.proof` whose embedded `.ode.ocl` hashes to `DIGEST` for the active target): callers call `alias(...)` and name its postcondition `alias.spec(...)` with zero library source and zero prover re-runs on the library, while `ode pack` bundles the audited `.o` bytes and re-audits end-to-end. Below is a dual-verified trace-equal counter split across two files.

File 1 — `paper/EXPERIMENTS/tasks/ct_count_spec.ode` (`ode hash` of the exact bytes below, with trailing newline = `4nm36ybvfelwgkhw5up5nrtlzifjqmrgtkwzyype6baecjysqgda`):

```ode
// The number of places at which two runs of bytes of one length differ.
// (a[i] + 256 - b[i]) % 256 is 0 where the two bytes are the same and 1..255 where they differ;
// adding 255 and dividing by 256 makes that 0 or 1.

def count_from(a, b, i, acc) {
    if i >= len(a) then acc
    else count_from(a, b, i + 1, acc + (((a[i] + 256 - b[i]) % 256) + 255) / 256)
}

def count_diff(a, b) { count_from(a, b, 0, 0) }
```

File 2 — `paper/EXPERIMENTS/tasks/ct_count_reference.ode`:

```ode
use cd = "4nm36ybvfelwgkhw5up5nrtlzifjqmrgtkwzyype6baecjysqgda"  // ct_count_spec.ode

fn ct_count_diff(a: n bytes, b: n bytes, n: number)
    requires n < 4294967296
    returns cd.count_diff(a, b)
    trace depends on n
    stack 0
{
    var acc: u64 := 0
    for i in 0..n
        maintains acc <= i
        maintains cd.count_diff(a, b) == cd.count_from(a, b, i, acc)
    {
        let diff: u64 := (a[i] + 256 - b[i]) & 255
        acc += (diff + 255) >> 8
    }
    return acc
}
```

The loop bound depends on `n`. For fixed entry pointers and `n`, the instruction sequence and accessed addresses are independent of the input bytes (`diff`, the increment, and the returned count may depend on those bytes). Thus byte contents need not be disclosed to the trace; both verifiers accepted this example on both targets for `trace depends on n`.

---

## 5. Helper Functions, Calling Conventions, and Direct Recursion

**Checked helpers vs. `inline fn`:** Introduce a checked helper `fn` when its postcondition (`returns ... below N`) lets callers avoid repeatedly unfolding a branching `def` (`paper/examples/weighted_sum.ode`, dual-verified on both targets):

```ode
def weight(c) { if c < 100 then c else 255 }

def sum_from(a, i, acc) {
    if i >= len(a) then acc
    else if weight(a[i]) == 255 then acc
    else sum_from(a, i + 1, acc + weight(a[i]))
}

def weighted(a) { sum_from(a, 0, 0) }

fn weight_of(c: u8) -> u64
    returns weight(c) below 256
    trace depends on c
{
    if c < 100 { return c }
    return 255
}

fn weighted_sum(a: n bytes, n: number)
    requires n <= 1000
    returns weighted(a)
    trace depends on a, n
{
    var acc: u64 := 0
    for i in 0..n
        maintains acc <= 255 * i
        maintains weighted(a) == sum_from(a, i, acc)
    {
        let w := weight_of(a[i])
        if w == 255 { return acc }
        acc := acc + w
    }
    return acc
}
```

Of `w`, the caller sees only `weight_of`'s contract (`w == weight(a[i])` and `w < 256`, supplying the inductive step for `acc <= 255 * i`), so testing `w == 255` matches `weight(a[i]) == 255` without unfolding `weight`. A helper's branch conditions must depend only on `trace depends on` (if `c` must stay out of the trace, use `select` rather than `if`).

**Calls and direct self-recursion:** Between private Ode helpers (in any source order, same file or `use`-imported), the compiler derives exact `preserves` sets automatically and verifies bottom-up; every packed `.o` export uses System V AMD64 / AAPCS64 (`--c-abi` forces C ABI when exporting a function also called internally). A directly self-recursive `fn` declares `decreases d` (a parameter in `trace depends on`) and a linear (`C + D * d`) or logarithmic (`C + D * bits(d / K)`) stack bound; `return rec_all_zero(...)` lowers to recursive `call`/`bl` + `ret` (never a tail jump):

```ode
def zero_prefix(a, d) {
    if d == 0 then 1
    else if a[d - 1] != 0 then 0
    else zero_prefix(a, d - 1)
}

fn rec_all_zero(a: n bytes, n: u64, d: u64) -> u64
    requires d <= n, n <= 65536
    returns zero_prefix(a, d)
    decreases d
    trace depends on a, n, d
    stack 32 + 32 * d
{
    if d == 0 { return 1 }
    if a[d - 1] != 0 { return 0 }
    return rec_all_zero(a, n, d - 1)
}
```

---

## 6. Target Blocks, Raw `asm`, Typed SIMD, and `std/`

Portable functions use one `{ ... }` body. For target SIMD widths, CPU gates (`needs sse41`/`avx`/`avx2`/`avx512`/`sha`; `arm64` `needs sha2`), or per-target obligations (`requires aligned(rows, 64), disjoint(rows, steps, 64)` on `x86_64`, `128` on `arm64`), write `for x86_64[:variant] [needs ...] [stack ...] [requires ...] { ... }` and `for arm64[:variant] ... { ... }`. Mark hand-scheduled blocks **`for x86_64 asm { ... }`** or **`for arm64 asm { ... }`** (refusing HL statements).

| SIMD Operation | Syntax (`u32x4` both arches; `u32x16` `x86_64 needs avx needs avx512`) | Representative lowering (`x86_64` / `arm64`) |
|---|---|---|
| Vector load / store | `inp.u32x4(off)` / `out.u32x4(off) := v` (and `.u32x16`) | `vmovdqu` (128b) / `vmovdqu32` (512b); `ldr qN`/`str qN` (unaligned on hardware; fixed-count *reads* require const 4-aligned offsets, while `writes` stores accept moving offsets) |
| Scalar/const/broadcast | `u64_to_vec(x)`, `const_u32x4(label)` (`x86_64`), `broadcast_u32x16(w)` (`x86_64`) | `vmovq`/`fmov dN, r`; `vmovaps [rip+#label]`; `vpbroadcastd` |
| Lane ALU & shifts | `a +% b`, `a ^ b`, `a & b`, `a \| b`, `a >> k`, `a << k`, `vprord(a, k)` (`avx512`), `rev32_16(a)` (`arm64`) | `vpaddd`/`vpxord`/`vpand`/`vpor` (`vpandd`/`vpord` on `zmm`)/`vpsrld`/`vpslld`/`vprord`; `add.4s`/`eor.16b`/`and.16b`/`orr.16b`/`ushr.4s`/`shl.4s`/`rev32.8h` |
| Shuffles & align | `ext4`/`ext8`/`ext12`, `unpacklo32/hi32/lo64/hi64`, `uzp1_32/uzp2_32`; `x86_64`: `shuf32`, `shufps`, `blend32`, `shufi32x4` | `vpalignr`, `vpunpck*`, `vpshufd`, `vshufps`, `vpblendd`, `vshufi32x4`; `ext.16b`, `zip1`/`zip2`, `uzp1`/`uzp2` |
| SHA-256 (`arm64`) | `x := sha256h(x, y, wk)`, `sha256h2`, `sha256su0`, `sha256su1` (`needs sha2` auto-added) | One instruction each (`x` must be the first argument; copy `abcd` before `sha256h` for `sha256h2`) |

On `arm64`, `u32x4` uses 22 caller-saved NEON registers (`v0..v7, v16..v29`; AAPCS64 preserves the low 64 bits of `v8..v15`, which the allocator excludes). On `x86_64`, `u32x4` uses `xmm1..xmm14` and `u32x16` uses `zmm1..zmm30` (emitting `vzeroupper` automatically on exit). On `x86_64`, `sha256rnds2` (taking the round-key sum implicitly in `xmm0`), `sha256msg1`, and `sha256msg2` are raw `asm` instructions (`needs sha`).

### `inline fn` Templates and the `std/` Library

An `inline fn` factors straight-line steps with by-value, `var` (by-reference), and `const` parameters, optional `requires`, and target arms; value-returning helpers declare `-> ty` (e.g. `inline fn add1(x: u64) -> u64 { return x + 1 }`):

```ode
use vec = "7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra"  // std/vec.ode

inline fn mix_step(var a: u32x4, var b: u32x4, c: u32x4) {
    a +%= b
    b := vec.rotr32(b ^ a, 8)
    a +%= c
}
```

`std/` modules have zero compiler privilege and sit in the default hash-matched store (`ode hash std/*.ode`); structurally identical spec `def`/`const` blocks unify across imported modules:

| Module | BLAKE3-256 digest (`ode hash`) | Exports / helpers |
|---|---|---|
| `std/vec.ode` | `7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra` | `rotr32`, `rotl32`, `rotr32_x16`, `rotl32_x16`, `pack_u64x2`, `const_u32x4`, `rot_lanes`, `transpose_4x4` |
| `std/bytes.ode` | `ozgki74ogmdvuzubstiqnse5xlh2guawnta5dmhrmaqokwp3dfqa` | `load_u16_le`, `load_u16_be`, `store_u16_le`, `store_u16_be` |
| `std/int.ode` | `raeybpdavam7upiziaktzghulvfgv6er54pcn6xjgiq7uuoc6kvq` | `mul_const`, `min_u64`, `max_u64`, `clamp_u64` (`def min2`, `max2`, `clamp`) |
| `std/chacha20.ode` | `24yyo5fjzzn5ysgcjqi657ngrneqwmksb7strghbztbeharly4qa` | `chacha20_block(out: 64 bytes, kn: knn bytes, knn: number, ctr: u64)` (`knn==44, ctr<2^32`, `stack 1024`, `ensures chacha20_block_spec`), `cc_ks_byte_fn(kn, knn, ctr, pos) -> u64` (`pos<=63`, `stack 512`) |
| `std/poly1305.ode` | `o63rx4375dfyn2t5iap6xph772nhb22woenpxwdj36r65nlxsxoa` | `poly1305_mac(tag: 16 bytes, msg: mn bytes, mn: number, key: kn bytes, kn: number)` (`mn<=256, kn==32`, `stack 1024`), plus mod `2^130-5` limb helpers |

---

## 7. Static Advice (`ode advise`) and Budgets

`ode advise SRC --asm --target T --all-archs` (no Lean) prints registers/stack slots, lowered assembly, and pipeline estimates (`cyc/iter`, `cyc/B`, hazards); `--lanes` traces SIMD flow. `budget { max_bytes N ... }` or `--max-*` exits `2` on `advise` or after `shown` on `check` without altering emitted bytes or `ode audit`. Once `shown`, keep hot state in caller-saved registers, avoid stack traffic, and interleave 2–4 chains.

---

## 8. Release Checklist

1. **Contract:** Confirm each reachable `def` is mathematically well-defined and terminating on admissible contract inputs, explicit `requires` bounds/alignment/disjointness (alongside implicit region validity and ABI duties), `trace depends on`, and `ode spec-test` (`run`).
2. **Dual pack:** Run `ode pack SRC --c-abi --target T --verifier both --out OBJ --proof PROOF` (`--store DIR` for `use`) and confirm `VERDICT: shown`.
3. **Release audit:** Run `ode audit OBJ --proof PROOF --verifier both --expect-contract EXPECTED_ID` (`EXPECTED_ID` from reviewed spec/registry, never `OBJ`); confirm `AUDIT MODE: match independently expected contract`, `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY`, `COVERAGE: 100% of .text`, and `VERDICT: shown` on `.o`. Linking relies on the linker/loader (mapped spans, applying audited relocations targeting `.text` with direct in-range destinations, resolving the audited entry—`ode_<52>` for packed objects—and W^X). *(Lean-free alternative: use `--verifier verify2` via the shared Python front end.)*
