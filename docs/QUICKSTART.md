# Ode Quickstart

*Language Report and formal-model overview: [`paper/ODE.pdf`](../paper/ODE.pdf) (Revision 17); concise printable edition: [`paper/quickstart.pdf`](../paper/quickstart.pdf); High-Level Ode details: [`paper/HIGH-LEVEL-ODE-SPEC.md`](../paper/HIGH-LEVEL-ODE-SPEC.md); auditor guide: [`docs/ODE-FOR-AUDITORS.md`](ODE-FOR-AUDITORS.md).*

An Ode file (`.ode`) pairs a short mathematical specification (`def`) with systems code (`fn`) lowered deterministically in written order with zero hidden register spills. A prover (relied on for nothing) searches for `.proof`, and `ode audit` checks ELF64 object bytes against canonical `.ode.ocl` via Lean 4 `odeverify`, standalone Rust `ode-verify2`, or `--verifier both`. Concluding that a relocatable `.o` meets an ordered contract rests on three premises: (1) *verifier soundness*—accepted `.statement` + `.proof` implies conforming decoded instructions on table semantics (_accepted implies conforming_, not vice versa); (2) *front-end binding & decoding (relied on, not Lean-proved)*—Python `ode audit` checks the ELF64 subset and `.text` coverage, verifies `BLAKE3(.ode.ocl)` against `ode_<52>`, translates `.ode.ocl` and local helper contracts into `.statement`, binds export/local spans and call targets, and accounts for every `.text` byte (decoded function spans plus validated inter-function NOP padding); and (3) *release expectation*—only `--expect-contract` / `--contract` matches Bob's ordered contract alongside confirming `TARGET` and `ABI`. `ode audit` stops at `.o`; linking relies on the linker/loader (mapped spans, audited `.rela.text` relocations, symbol resolution, W^X—not checked by `ode audit`). `shown` never covers contract omissions, unintended wraparound on wrapping `+%`/`-%` (modeled mod 2^w), post-link edits, or microarchitectural channels. Foreign C/Rust prototypes for narrow `u8`/`u32` parameters must pass full-width `uint64_t`/`u64` carriers satisfying `0 <= aK <= 2^w - 1`.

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

- Every `def` is a pure mathematical definition over exact non-negative integers (`nat`), modular 32-bit `word`s / 64-bit `counter`s, lists, and records; `fn` binds that specification to native machine code.
- `a: n bytes` grants read-only access to half-open `[a, a + n)` (`n: number` is a legacy synonym for `u64`, injected into `nat` with `0 <= n < 2^64`; `u32` carries `[0, 2^32)` and `u8` carries `[0, 255]`). Because this contract names no `ensures` or `writes` output region, any write to caller memory is refused.
- `returns zeros(a)` obliges the compiled instructions to return `zeros(a)` on every input; `trace depends on a, n` permits early exit on the first nonzero byte (§4 shows constant-time code); `stack 0` caps stack use below the caller's return slot (omitted on a non-recursive `fn`, the compiler computes it).
- Because both targets share identical canonical contracts (`stack 0`, no `needs`, same definitions and clauses), x86-64 and AArch64 yield the exact same 52-character canonical contract identifier (`jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika`). Whenever two targets impose *different* caller duties (such as `stack 8` vs. `stack 16`, `needs avx`, or different `requires aligned(...)`), those duties enter `.ode.ocl` and produce distinct canonical IDs.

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

`ode audit` separates expectation flags from display flags and always names which mode ran: **match independently expected contract** (`--expect-contract ID` and/or `--contract FILE`, the release-gate mode—every supplied expectation must match `.ode.ocl`, and mismatch always returns `refused`, never falling back to review), **review embedded contract** (`--show-contract`, optionally with local `--glossary G` display names outside the contract hash; `--glossary` without `--show-contract` exits `2`), or **validate embedded contract** (neither flag). Passing `--verifier verify2` runs standalone Rust `ode-verify2` without Lean (independent alternative, not backed by Lean's soundness proof); both verifiers check the same decoded `.statement` produced by the shared Python ELF-to-statement front end and the same `.proof` file (where arithmetic rows `r ...` are order-independent, while control tags and bottom-up callee order remain ordered).

### Verifier Verdicts, Tool Outcomes, and Exit Statuses

| Outcome | Tool(s) & exit | Meaning | Next action |
|---|---|---|---|
| **`shown`** | `audit`, `pack` (`0`); `check` (`0`, or `2` if `budget FAIL`) | Every selected verifier accepted every path of the decoded `.statement` under the stated contract and table semantics. | For release: run `ode audit --expect-contract EXPECTED_ID --verifier both`, confirm `TARGET`, `ABI`, `COVERAGE: 100% of .text` on `.o`, and apply the linker/loader premise when linking. |
| **`refused with a proof`** | `check`, `refute` (`1`) | Concrete counterexample input proves the machine code violates the contract. | Fix code or contract using the printed failing input (and SIMD lane trace). |
| **`no proof found`** / `refused` | `check`, `pack`, `audit`, verifiers (`1`) | Prover could not close an obligation (or hit `ODE_PROVE_MAX_FACTS`), or verifier/audit rejected proof, ELF, or ID. Does not refute the code. | On prover failure: strengthen `maintains`/`writes`/`join` or adjust `ODE_PROVE_MAX_FACTS`; on audit mismatch/ELF error: inspect the reported expectation or ELF error. |
| **`budget FAIL`** / CLI or syntax error | `check`, `advise`, parser (`2`) | Syntax/type/register/CLI-flag error, or author-side `budget`/`--max-*` exceeded (even after `shown` on `check`). Never alters `ode audit`. | Fix syntax/flags, trim size/hazards, or adjust `budget` (raising a contract `stack` bound changes `.ode.ocl` and its ID). |
| **`run`** / sampled check | `spec-test` (`0`), `refute` no-hit (`0`), bench (`0`) | Concrete execution without a proof (never a verification verdict). | Verify with `ode check` and `ode pack` / `ode audit` before shipping. |

---

## 3. Structured Language and Memory Model

High-Level Ode lowers statements deterministically in written order with lexical block scoping and explicit register/stack control (`ode advise --asm` prints each variable's assigned register or slot):

| Construct | Syntax | Deterministic lowering & proof semantics |
|---|---|---|
| Scalar locals | `let x := e`, `var i: u64 := 0`, `var w: u32 := 0`, `var b: u8 := 0`, `{ ... }` | Allocates one hardware register (`u64`/`number` `[0, 2^64)`, `u32` `[0, 2^32)`, `u8` `[0, 255]`). `u32` and `u8` carry automatic bounds across loops and `join`; lexical `{ ... }` blocks and dead parameters free registers immediately. |
| Explicit stack slots | `stack var x: u64 := 0` (or `u32`/`u8`/`u32x4`), `stack(x86_64) p: n bytes`, `buf tmp[64] align 64` | Explicit aligned frame slots — zero hidden spills (`stack(arch)` placement is stripped from `.ocl`). Allocatable registers: `x86_64` 12 scalar (6 across calls), 14 `u32x4`; `arm64` 22 (10), 22. Overflowing registers is refused with a concrete stack plan. Leaf `x86_64` frames with `align >= 16` or `u32x16` keep `rsp` 16 B aligned. |
| Exact & wrapping arithmetic | Exact: `+`, `-`, `* K` (const `K`), `+=`, `-=`; Wrapping mod $2^{64}$: `+%`, `-%`, `+%=`, `-%=` | Exact operations prove no 64-bit unsigned overflow/underflow. Wrapping ops emit hardware wraparound (`wrap` proof marker), e.g., `(c -% 65) <= 25`. |
| Bitwise & shifts | `a & b`, `a \| b`, `a ^ b`, `a << k`, `a >> k` | Scalar `&`, `\|`, `^` work on bytes and `u64` in code and specs (`0/1` flags, byte and affine-sum width bounds, `(a ^ b) ^ b == a`, constant contiguous `&` masks); shifts take constant `k`. |
| Branchless select | `select(cmp, t, f)` | Lowers deterministically to `cmp` + `cmov*`/`csel`. **Eager evaluation:** both `t` and `f` evaluate before selection, so every memory address, shift, call, and exact op in *both* arms must be valid, in-range (`[0, 2^64)`), and trace-clean (use `-%`/`+%` in dead arms if exact `-` could underflow). |
| Scalar memory & region modes | `a[i]`, `a.u32(i)`, `a.u64(i)`, `out[i] := v`, `out.u32(i) := v`, `out.u64(i) := v` | Read-only `a` is readable on `[a, a+n)`; write-only `out` (in `ensures`/`writes`, not read-in) cannot be read before writing; read/write `in-out` pieces read intact entry words or `wroteW` words. Variable-length `a: n bytes` supports `a[i]`/`.u32`/`.u64` at any in-bounds `i` (16-bit: `std/bytes.ode` `load_u16_le`); fixed-count `a: N bytes` requires constant 4-aligned offsets for word/vector loads (`unroll` folds `i`), while stores under `writes` accept moving offsets. |
| Bounded returns | `fn f(...) -> u32`, `-> u8`, `returns E below N` | Proves `ret < 2^32` / `256` / `N` at every `ret` of the callee and supplies that upper bound to every caller (`below N` refines any return type). |
| Alignment, disjointness, prefetch, streams | `requires aligned(x, A)`, `disjoint(a, b, G)`, `prefetch_l1`/`prefetch_nta`, `stream_u32x4`/`u32x16`/`u64x2`/`u32x4x2` | `aligned(x, A)` (power-of-two `A >= 2`) proves `x & (A-1) == 0`; `disjoint(..., G)` (granule `G`: `1` byte, `64`/`128` cache line, `4096` page) propagates across arena sub-slices; prefetches are trace-checked (`touch`); `vmovntdq` streaming stores require verified 16 B / 64 B alignment. |
| Runtime loops | `for i in lo..hi [step k] [maintains ...] [writes ...]`, `while cond [maintains ...] [writes ...] decreases E` | Counted `for` auto-tracks `lo <= i <= hi`, `k > 0` step alignment, `decreases hi - i`, and invariant outer guards/aliases; `while` proves termination via `decreases E`. |
| Compile-time replication | `unroll i in lo..hi [step k] { ... }` (legacy `for i in lo..hi unroll` still accepted) | Expands straight-line at compile time with constant `i` in **both** High-Level Ode and raw `asm` blocks. Straight-line proof search uses configurable guard `ODE_PROVE_MAX_FACTS` (default `2000` linear facts; `=0` for no cap). |
| Acyclic branch merge | `join maintains fact1, fact2` | Merges `k` sequential `if`/`else` diamonds linearly (`2k` paths instead of $2^k$). Inherits enclosing invariants; preserved scalar stack slots (`keep_slot`) and preserved `u32x4`/`u32x16` registers (`keep_vec`) both survive across `join` and loops. |
| Calls & tail calls | `let r := helper(a, b)`, `return helper(a, b)` | Private Ode-to-Ode calls auto-derive exact `preserves` sets (up to 12 register args; C-ABI `--c-abi` entry takes 6 on `x86_64`, 8 on `arm64`). `return helper(...)` to a dependency-earlier callee lowers to a verified tail jump (`jmp`/`b`) when frame/ABI/footprint match; direct self-recursion lowers to `call`/`bl` + `ret` (multi-function cycles forbidden). |

**Loop invariant tips:** For `out: N bytes` with `ensures out = f(args)`, use `writes out[.. j] = f(args)` counting up, `writes out[j ..] = f(args)` counting down, or straight-line `unroll` writing every byte `out[0..N-1]` directly when `f` is `[e(i) for i in 0..N]`. State scaling bounds (`maintains acc <= K * i`) and progress relations (`maintains pred(buf, 0, n) == pred(buf, i, n)`). Use `unroll r in 0..N { ... }` for fixed rounds over stack `buf`s so words stay known.

---

## 4. Multi-File Namespaces (`use`) and Trace Policies

The **trace** of an execution is the sequence of instruction addresses executed and memory addresses accessed (including prefetch addresses). For a linked program `p` and any two valid entry states agreeing on entry `rip`, `.rodata` placement `data`, initial `trace`, stack pointer `rsp`/`sp`, return address (`[rsp..rsp+8)` / `x30`), entry buffer pointers, region lengths, and every expression listed in `trace depends on`, `verify_all_trace` proves that both plain runs to return produce the exact same trace. (Microarchitectural speculation, power draw, and variable instruction latency lie outside the architectural model.)

- Omitting `trace depends on` (or writing `trace depends on nothing`) keeps every scalar argument and buffer byte out of the trace.
- `trace depends on n` permits branches and memory addresses to depend only on `n` (never on buffer bytes); computed disclosures such as `trace depends on n, same_ct(want, tag)` bound trace information flow to the stated pure predicate (plus `n`).

Every `.ode` file is a closed local namespace. Import another file by its 52-character BLAKE3-256 raw-file digest (`ode hash <file.ode>`) with `--store DIR` (repeatable), and qualify its names as `alias.name`. Below is a tested, dual-verified constant-time differing-byte counter split across two files.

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

Neither `(a[i] + 256 - b[i]) & 255` nor `(diff + 255) >> 8` branches on input bytes (and `select(cond, t, f)` provides branchless conditional moves when needed), so both verifiers answer `shown` for `trace depends on n` on `x86_64` and `arm64`.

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

Of `w`, the caller sees only `weight_of`'s contract (`w == weight(a[i])` and `w < 256`, which together with the loop invariant supplies the inductive step for `acc <= 255 * i`), so testing `w == 255` matches `weight(a[i]) == 255` without unfolding `weight`. A helper's branch conditions must depend only on what its `trace depends on` names (if a helper branches on argument `c`, list `trace depends on c`; if `c` must stay out of the trace, use `select` instead of `if`).

**Calls and direct self-recursion:** Between Ode functions (in any source order, same file or `use`-imported), the compiler derives exact `preserves` sets automatically and verifies in bottom-up dependency order; only `--c-abi` entry points use System V AMD64 / AAPCS64. A directly self-recursive `fn` declares `decreases d` (a parameter in `trace depends on`) and a linear (`C + D * d`) or logarithmic (`C + D * bits(d / K)`) stack bound; `return rec_all_zero(...)` lowers to recursive `call`/`bl` + `ret` (never a tail jump):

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

Portable functions use one `{ ... }` body. For target SIMD widths, CPU gates (`needs sse41`/`avx`/`avx2`/`avx512`/`sha`; `arm64` `needs sha2`), or per-target obligations (`requires aligned(rows, 64), disjoint(rows, steps, 64)` on `x86_64`, `128` on `arm64`), write `for x86_64[:variant] [needs ...] [stack ...] [requires ...] { ... }` and `for arm64[:variant] ... { ... }`. To write hand-scheduled instructions from `core/x86.tab` or `arm64/arm64.tab`, mark the block explicitly with **`for x86_64 asm { ... }`** or **`for arm64 asm { ... }`** (which refuses High-Level Ode statements cleanly; never mix both styles in one block).

| SIMD Operation | Syntax (`u32x4` both arches; `u32x16` `x86_64 needs avx needs avx512`) | Lowering (`x86_64` / `arm64`) |
|---|---|---|
| Vector load / store | `inp.u32x4(off)` / `out.u32x4(off) := v` (and `.u32x16`) | `vmovdqu`/`vmovdqu32`; `ldr qN`/`str qN` (unaligned on hardware; constant 4-aligned offset on fixed-count buffers) |
| Scalar/const/broadcast | `u64_to_vec(x)`, `const_u32x4(label)` (`x86_64`), `broadcast_u32x16(w)` (`x86_64`) | `vmovq`/`fmov dN, r`; `vmovaps [rip+#label]`; `vpbroadcastd` |
| Lane ALU & shifts | `a +% b`, `a ^ b`, `a & b`, `a \| b`, `a >> k`, `a << k`, `vprord(a, k)` (`avx512`), `rev32_16(a)` (`arm64`) | `vpaddd`/`vpxord`/`vpand`/`vpor`/`vpsrld`/`vpslld`/`vprord`; `add.4s`/`eor.16b`/`and.16b`/`orr.16b`/`ushr.4s`/`shl.4s`/`rev32.8h` |
| Shuffles & align | `ext4`/`ext8`/`ext12`, `unpacklo32/hi32/lo64/hi64`, `uzp1_32/uzp2_32`; `x86_64`: `shuf32`, `shufps`, `blend32`, `shufi32x4` | `vpalignr`, `vpunpck*`, `vpshufd`, `vshufps`, `vpblendd`, `vshufi32x4`; `ext.16b`, `zip1`/`zip2`, `uzp1`/`uzp2` |
| SHA-256 (`arm64`) | `x := sha256h(x, y, wk)`, `sha256h2`, `sha256su0`, `sha256su1` (`needs sha2` auto-added) | One instruction each (`x` must be the first argument; copy `abcd` before `sha256h` for `sha256h2`) |

On `arm64`, `u32x4` uses 22 caller-saved NEON registers (`v0..v7, v16..v29`; AAPCS64 preserves the low 64 bits of `v8..v15`, which the allocator excludes). On `x86_64`, `u32x4` uses `xmm1..xmm14` and `u32x16` uses `zmm1..zmm30` (emitting `vzeroupper` automatically on exit). On `x86_64`, `sha256rnds2`/`sha256msg1`/`sha256msg2` are raw `asm` instructions (`needs sha`, consuming sums in `xmm0`).

### `inline fn` Templates and the `std/` Library

An `inline fn` factors straight-line sequences with by-value, `var` (by-reference alias, zero copies), and compile-time `const` parameters, optional `requires` (checked at every call site), and optional per-target `for <arch>[:variant]` arms:

```ode
use vec = "7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra"  // std/vec.ode

inline fn mix_step(var a: u32x4, var b: u32x4, c: u32x4) {
    a +%= b
    b := vec.rotr32(b ^ a, 8)
    a +%= c
}
```

Standard modules in `std/` have zero compiler privilege; import by 52-char BLAKE3-256 digest (`ode hash std/*.ode`) with `--store std`:

| Module | BLAKE3-256 digest (`ode hash`) | Helpers |
|---|---|---|
| `std/vec.ode` | `7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra` | `rotr32`, `rotl32`, `rotr32_x16`, `rotl32_x16`, `pack_u64x2`, `const_u32x4`, `rot_lanes`, `transpose_4x4` |
| `std/bytes.ode` | `ozgki74ogmdvuzubstiqnse5xlh2guawnta5dmhrmaqokwp3dfqa` | `load_u16_le`, `load_u16_be`, `store_u16_le`, `store_u16_be` |
| `std/int.ode` | `raeybpdavam7upiziaktzghulvfgv6er54pcn6xjgiq7uuoc6kvq` | `mul_const`, `min_u64`, `max_u64`, `clamp_u64` (`def min2`, `max2`, `clamp`) |

---

## 7. Static Performance Analysis (`ode advise`) and Budgets

`ode advise --asm --target T --all-archs` (no Lean needed) prints variable registers/stack slots, lowered assembly, and pipeline estimates (`cyc/iter`, `cyc/B`, critical paths, hazards); `--lanes` traces SIMD flow. Optional `budget { max_bytes N ... }` or `--max-*` gates exit `2` on `advise` or after `shown` on `check` without changing emitted bytes or `ode audit`. Once `shown`, keep hot state in caller-saved registers, avoid stack traffic, and interleave 2–4 chains.

---

## 8. Release and Audit Checklist

1. **Contract & obligations:** Confirm `def` termination, `requires` bounds/alignment/disjointness, `trace depends on`, and `ode spec-test` (`run`).
2. **Pack with dual verification:** Run `ode pack SRC --c-abi --target T --verifier both --out OBJ --proof PROOF` (with `--store DIR` for `use`) and confirm `VERDICT: shown`.
3. **Independent-expectation audit (release gate):** Run `ode audit OBJ --proof PROOF --verifier both --expect-contract EXPECTED_ID` (`EXPECTED_ID` from the reviewed spec/registry, never `OBJ`) and confirm `AUDIT MODE: match independently expected contract`, `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY`, `COVERAGE: 100% of .text`, and `VERDICT: shown` on `.o`. Linking into an executable relies on the linker/loader to map spans, apply audited `.rela.text` relocations, resolve `ode_<52>`, and enforce W^X (not checked by `ode audit`).
4. **Zero-Lean option:** Auditors without Lean can run `--verifier verify2` on the same `.o` and `.proof` (via the shared Python front end).
