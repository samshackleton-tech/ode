// The Ode Quickstart (Revision 22 concise printable edition).
// Synchronized with docs/QUICKSTART.md (full practitioner edition) and paper/ODE.pdf (Revision 22).
// Build (from repository root):
//   typst compile --root . paper/quickstart.typ paper/quickstart.pdf

#let ink      = rgb("#1C1E21")
#let charcoal = rgb("#2E343D")
#let slate    = rgb("#5B6470")
#let muted    = rgb("#7D8590")
#let rulecol  = rgb("#CFC9BC")
#let accent   = rgb("#9E2A2B")
#let ivory    = rgb("#F7F5F0")
#let sand     = rgb("#EEEBE2")

#let az_hl    = read("examples/all_zero_hl.ode").trim(at: end)
#let ws_raw   = read("examples/weighted_sum.ode").trim(at: end)
#let ws_spec  = ws_raw.slice(ws_raw.position("def weight("), ws_raw.position("\nfn weighted_sum(")).trim(at: end)
#let ws_fn    = ws_raw.slice(ws_raw.position("fn weighted_sum(")).trim(at: end)
#let ct_spec  = read("EXPERIMENTS/tasks/ct_count_spec.ode").trim(at: end)
#let ct_ref   = read("EXPERIMENTS/tasks/ct_count_reference.ode").trim(at: end)

// --- Page: calm asymmetric Tufte grid matching ODE.pdf ---
#set page(
  width: 8.5in,
  height: 11in,
  margin: (top: 0.45in, bottom: 0.44in, left: 0.85in, right: 3.15in),
  header: context {
    let pg = counter(page).get().first()
    if pg > 1 {
      let top_on_page = query(heading.where(level: 1)).filter(h =>
        h.location().page() == pg and h.location().position().y < 1.6in
      )
      let prev = query(selector(heading.where(level: 1)).before(here())).filter(h =>
        h.location().page() < pg
      )
      let title = if top_on_page.len() > 0 {
        top_on_page.first().body
      } else if prev.len() > 0 {
        prev.last().body
      } else {
        [A First Program]
      }
      block(width: 6.80in, below: 0pt)[
        #set text(font: "Palatino", size: 7.9pt, fill: slate, tracking: 0.06em)
        #grid(columns: (1fr, auto), [#upper[Ode · Quickstart]], [#emph(title)])
        #v(3pt)
        #line(length: 100%, stroke: 0.45pt + rulecol)
      ]
    }
  },
  footer: context {
    block(width: 6.80in)[
      #line(length: 100%, stroke: 0.4pt + rulecol)
      #v(4pt)
      #set text(font: "Palatino", size: 8.1pt, fill: slate)
      #grid(
        columns: (1fr, auto),
        [#text(size: 7.6pt, fill: muted)[Object-code Direct Evidence · Quickstart]],
        [#counter(page).display()],
      )
    ]
  },
)

#set text(font: "Palatino", size: 8.50pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.45em, spacing: 0.39em, first-line-indent: 0pt)
#set heading(numbering: "1.1")

#show heading.where(level: 1): it => {
  block(breakable: false, sticky: true, above: 0.85em, below: 0.40em, width: 6.80in)[
    #set par(justify: false)
    #if it.numbering != none [
      #text(fill: accent, size: 10.8pt, weight: "bold")[§ #counter(heading).display()]
      #h(0.45em)
    ]
    #text(fill: ink, size: 11.4pt, weight: "bold")[#it.body]
    #block(above: 3pt, below: 0pt, line(length: 100%, stroke: 0.55pt + rulecol))
  ]
}

#show raw: set text(ligatures: false)
#show raw.where(block: false): it => box(text(font: "Menlo", size: 0.88em, fill: charcoal)[#it.text])
#show raw.where(block: true): set text(font: "Menlo", fill: ink)

#let fullwidth(body) = block(width: 6.80in, breakable: true, above: 0.50em, below: 0.52em)[#body]

#let with_note(note, above: 0.56em, body) = block(width: 6.80in, breakable: false, above: above, below: 0.56em)[
  #grid(
    columns: (4.50in, 0.35in, 1.95in),
    align: (top, top, top),
    [#body],
    [],
    [
      #set par(justify: false, leading: 0.50em, spacing: 0.38em)
      #set text(font: "Palatino", size: 7.8pt, fill: slate)
      #note
    ],
  )
]

#let codebox(label, content, span: 6.80in, size: 7.5pt) = block(
  width: span,
  breakable: false,
  fill: ivory,
  stroke: (left: 1.4pt + slate),
  inset: (left: 9pt, right: 8pt, top: 4.5pt, bottom: 4.5pt),
  above: 0.30em,
  below: 0.34em,
)[
  #text(font: "Palatino", size: 7.3pt, fill: slate, weight: "bold", tracking: 0.03em)[#label]
  #v(2pt)
  #set par(justify: false, leading: 0.44em)
  #text(font: "Menlo", size: size, fill: ink)[#raw(content, block: true)]
]

// ============================================================================
// Title & §1 A First Program
// ============================================================================

#block(width: 6.80in, above: 0pt, below: 0.75em)[
  #text(font: "Palatino", size: 8.2pt, fill: accent, weight: "bold", tracking: 0.14em)[ODE · PRACTITIONER'S QUICKSTART]
  #v(3pt)
  #text(font: "Palatino", size: 20pt, fill: ink, weight: "bold")[Writing Verified Machine Code in Ode]
  #v(3pt)
  #text(font: "Palatino", size: 10.0pt, fill: slate, style: "italic")[
    A hands-on guide to structured Ode contracts, deterministic lowering, dual verification, and static performance analysis on x86-64 and AArch64.
  ]
  #v(6pt)
  #line(length: 100%, stroke: 0.9pt + charcoal)
]

#block(width: 6.80in, above: 0pt, below: 0.45em)[
  Ode lets you write a function once beside a pure mathematical specification (`def`), compile it deterministically in written order to x86-64 or AArch64 with zero hidden register spills, and produce a proof certificate (`.proof`) that an independent verifier checks directly against the emitted ELF64 `.o` object bytes. The auditor relies on the prover for nothing: a flawed certificate is refused. When every selected verifier accepts every path, `ode audit` prints the verdict `shown`.

  #v(5pt)
  *What the verdict `shown` establishes (object-file boundary):*
  - *Verifier soundness:* an accepted `.statement` and `.proof` imply every decoded instruction conforms to the table semantics (_accepted implies conforming_).
  - *Front-end binding (relied on, not Lean-proved):* the shared Python `ode audit` checks the ELF64 subset, resolves canonical contract `C` (embedded `.ode.ocl` matching `ode_<BLAKE3(C)>`, or `--contract FILE`), translates `C` and helper contracts into `.statement`, binds spans and relocations, and covers 100% of `.text` (verified spans plus validated NOP padding).
  - *Release expectation & linking:* only match mode (`--expect-contract` or `--contract`) binds `C` to the auditor's expected contract alongside `TARGET` and `ABI`. Linking `.o` into an executable additionally relies on the linker and loader (mapped spans, direct in-range `.text` relocations, entry resolution, W^X). Wrapping ops (`+%`/`-%`) are modeled modularly; `shown` never rules out contract omissions, post-link edits, or microarchitectural channels.
]

= A First Program: `all_zero`

Consider `all_zero`, which returns `1` when every byte of an `n`-byte buffer is zero (`[0, 0]` → `1`; `[0, 7]` → `0`; `[]` → `1`). One portable file (`all_zero_hl.ode`) compiles and dual-verifies for both `x86_64` (13 instructions, 48 B) and `arm64` (13 instructions, 52 B):

#codebox("Authored .ode — all_zero_hl.ode", az_hl)

#with_note([
  *Read-only by default:* Because this contract names no `ensures` or `writes` output region, the machine code may read `[a, a + n)` and may write no caller memory at all.
])[
  A `def` states pure math over exact non-negative integers (`nat`), modular 32-bit `word`s and 64-bit `counter`s, lists, and records; `fn` binds that spec to machine code: `a: n bytes` and `n: number` (`u64`) declare the input region; `returns zeros(a)` fixes the result; `trace depends on a, n` permits early exit on any byte (§4 covers constant-time code); and `stack 0` caps stack use below the caller's return slot. Because both targets share identical canonical contracts, x86-64 and AArch64 yield the exact same 52-character contract ID:

  #block(inset: (left: 10pt, y: 4pt), above: 2pt, below: 3pt)[`jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika`]

  Whenever two targets differ in any emitted clause, signature, or reachable definition (`stack`, `needs`, alignment), their canonical bytes and IDs differ (target ISA and ABI remain independent release checks).
]

#pagebreak()
= Checking, Packing, and Dual Auditing

Run commands as `ode ...` (invoking `python3 lang/ode_tool.py ...`). `--target` selects the ISA (`x86_64` or `arm64`); `--arch NAME` or `--all-archs` selects calibrated pipeline models for static speed advice.

#codebox("Development, release, and dual-verifier audit commands", "python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64\npython3 lang/ode_tool.py advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs\n\npython3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \\\n  --verifier both --out /tmp/all_zero.o --proof /tmp/all_zero.proof\n\npython3 lang/ode_tool.py audit /tmp/all_zero.o --proof /tmp/all_zero.proof --verifier both \\\n  --expect-contract jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika", size: 7.4pt)

#with_note([
  *Audit mode selection:*
  1. `--expect-contract` or `--contract` → *match mode* (mismatch refuses).
  2. Else `--show-contract` → *review mode* (`--glossary` requires it, else exit `2`).
  3. Else → *validate-embedded mode*.
])[
  Passing `--verifier both` requires agreement from both independent verifiers: Lean 4 `odeverify` (proved sound in Lean 4) and standalone Rust `ode-verify2` (zero Lean code shared; independent of Lean's soundness proof). Auditors without Lean can pass `--verifier verify2` alone; both check the same `.statement` and `.proof` file.
]

#codebox("Recorded output of ode audit --verifier both --expect-contract ... (arm64)", "BINARY:            /tmp/all_zero.o\nAUDIT MODE:        match independently expected contract\nTARGET / ABI:      arm64  ·  AAPCS64 (arm64 C ABI)\nBLAKE3(binary):    nxg2iozru6ui6jwlmahegzri5gkveo3e552ne4lyz2ijwp55yl6a\nBLAKE3(contract):  jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika  (embedded .ode.ocl)\nSYMBOL:            ode_jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika\nOBLIGATIONS:       requires=0, needs=none, stack=0   ·   TRACE: a0, a1\nCOVERAGE:          100% of .text (1 fn, 13 insns, 52/52 B; 1 export, 0 extra exec, 0 hooks, 0 undefs)\nVERIFIERS:         odeverify (shown), verify2 (shown)   ·   FRONT END: ELF64 + decoder (Python)\nVERDICT:           shown", size: 7.1pt)

#fullwidth[
  #block(sticky: true, below: 0.30em)[The table below distinguishes verifier verdicts (`shown`, `refused`), prover search outcomes, author-side budget gates, and test runs, with per-command exit statuses.]
  #set text(size: 7.9pt)
  #set par(justify: false, leading: 0.43em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.28in, 1.14in, 2.02in, 2.36in),
    inset: (x: 5.0pt, y: 3.6pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Outcome*], [*Command & exit*], [*Meaning*], [*Next action*]),
    [#text(font: "Menlo", size: 7.4pt)[shown]], [`audit`, `pack` (`0`); `check` (`0`, or `2` on budget FAIL)], [Every selected verifier accepted every path of `.statement` under the contract and table semantics.], [Audit with `--verifier both --expect-contract EXPECTED_ID`; confirm `TARGET`, `ABI`, `COVERAGE: 100% of .text`.],
    [#text(font: "Menlo", size: 7.4pt)[refused with a proof]], [`check`, `refute` (`1`)], [Concrete interpreter execution of table semantics on an admissible input disagrees with the contract.], [Fix code or contract using the failing input (and SIMD lane trace).],
    [#text(font: "Menlo", size: 7.4pt)[no proof found / refused]], [`check`, `pack`, `audit`, verifiers (`1`)], [Search stop (not a counterexample; budget notice explains why search ended, not falsity) or audit rejected proof, ELF, or ID.], [Read named clause/phase first (never narrow entry contract); on audit refusal inspect expectation or ELF checks.],
    [#text(font: "Menlo", size: 7.4pt)[budget FAIL / syntax err]], [`check`, `advise`, parser (`2`)], [Syntax, register, or flag error, or author-side `budget`/`--max-*` exceeded. Never alters `ode audit`.], [Fix syntax or flags, trim hazards, or adjust `budget` (raising contract `stack` changes `.ode.ocl` ID).],
    [#text(font: "Menlo", size: 7.4pt)[run]], [`spec-test` (`0`), `refute` no-hit (`0`)], [Concrete test execution without a proof (never a verification verdict).], [Verify with `ode check` and `ode pack` / `ode audit` before shipping.],
  )
]

= Structured Language and Memory Model

High-Level Ode lowers statements deterministically in written order with lexical block scoping and explicit register/stack control (`ode advise SRC --asm` prints each variable's register or explicit stack slot).

#fullwidth[
  #block(sticky: true, below: 0.32em)[The table below summarizes each High-Level Ode construct, its syntax, and its deterministic lowering and proof rule.]
  #set text(size: 8.1pt)
  #set par(justify: false, leading: 0.44em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.32in, 2.28in, 3.20in),
    inset: (x: 5.0pt, y: 2.5pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Construct*], [*Syntax*], [*Deterministic lowering & proof semantics*]),
    [Scalar locals], [`let x := e`, `var i: u64 := 0`, `var w: u32 := 0`, `var b: u8 := 0`, `{ ... }`], [Allocates one register (`u64`/`number` $[0, 2^64)$, `u32` $[0, 2^32)$, `u8` $[0, 255]$). `u32` and `u8` carry automatic bounds across loops and `join`; `{ ... }` and dead params release registers immediately.],
    [Explicit stack slots], [`stack(x86_64) a, b`, `frame(x86_64) var st: S`, `buf tmp[64] align 64`], [Zero hidden spills (`stack(arch)`/`frame(arch)` stripped from `.ocl`). Regs: `x86_64` 12 scalar (6 CS), 14 `u32x4`; `arm64` 22 (10), 22. Callees fill local `buf`s for `.u32`/`.u64`/strided `le_bytes` reads across `join`.],
    [Exact & wrapping arithmetic], [Exact: `+`, `-`, `a * K` (`K` const), `+=`, `-=`; Wrapping mod $2^64$: `+%`, `-%`, `*%`, `+%=`, `-%=`], [Exact ops prove no overflow/underflow. Wrapping ops wrap mod $2^64$ (`+%`/`-%` and 1-insn `imul`/`mul` `*%` in code and specs).],
    [Bitwise & shifts], [`a & b`, `a | b`, `a ^ b`, `a << k`, `a >> k`], [Scalar `&`, `|`, `^` work on bytes and `u64` in code and specs (`0/1` flags, byte and affine-sum bounds, `(a ^ b) ^ b == a`, constant contiguous `&` masks). Shifts use constant `k` in `0..63` (`>>`/`>>>` work on spec `word`s; use `/ 2^k` or `* 2^k` on exact `nat`).],
    [Branchless select], [`select(cmp, t, f)`], [Lowers deterministically to `cmp` + `cmov*`/`csel` (one comparison; *eager:* both arms evaluate—no calls or spec `if...then...else` inside code expressions; keep guarded calls in `if`, use `-%`/`+%` in dead arms).],
    [Scalar memory & modes], [`a[i]`, `a.u32(i)`, `a.u64(i)`, `out[i] := v`, `out.u32(i) := v`, `out.u64(i) := v`], [Read-only byte runs accept `n bytes` or `N bytes` (`std/bytes.ode` `load_u16_le` for 16-bit); writable byte outputs require literal `N bytes` and forbid reads (`in-out` regions allow read-back). Word runs `a: K u32` require const 4-aligned loads (`unroll` folds `i`), while `writes` stores accept moving offsets.],
    [Bounded returns], [`fn f(...) -> u32`, `-> u8`, `returns E below N`], [Value-returning `fn` requires `returns E` (multi-word results use a caller buffer + `ensures`). Proves `ret < 2^32` / `256` / `N` and supplies that bound to callers.],
    [Preconditions, prefetch, streams], [`requires aligned(x, A)`, `disjoint(a, b, G)`, `prefetch_l1`/`nta`, `stream_u32x4`/`u32x16`/`u64x2`/`u32x4x2`], [`requires` accepts linear numeric comparisons, `aligned(x, A)` (power-of-two `A >= 2`), and `disjoint(a, b, G)` ($G > 0$, propagates across slices)—no `def` calls. Prefetches are trace-checked; `vmovntdq` needs verified 16 B / 64 B alignment.],
    [Runtime loops], [`for i in lo..hi [step k] [maintains ...] [writes ...]`, `while cond ... decreases E`], [Counted `for` requires `lo <= hi` and `(hi - lo) % k == 0` when nonempty (`k > 0`), reaches `i == hi` unless exited early, tracks `lo <= i <= hi` and `decreases hi - i`; `while` uses `decreases E`. `maintains` compares numbers and equates `def` calls (`v == f(...)`).],
    [Compile-time replication], [`unroll i in lo..hi [step k] { ... }` (also accepts `for ... unroll`)], [Expands straight-line at compile time with constant `i` in *both* High-Level Ode and raw `asm`. Proof search uses `ODE_PROVE_MAX_FACTS` (default `1600`; `=0` for no cap) and reports the exact `.ode` line when hit so you can add `join maintains` or factor a helper.],
    [Acyclic branch merge], [`join maintains fact1, fact2`], [Merges `k` `if`/`else` diamonds into `2k` segments; pre-join output bytes, completed ranges, `keep_slot`, and `keep_vec` survive `join` cleanly.],
    [Calls & tail calls], [`let r := helper(a, b)`, `return helper(a, b)`], [Private calls derive `preserves` (`calling { preserves_all }` preserves every non-return GPR); byte-output callees support strided `le_bytes(1|2|4|8, ...)` runs and combined `&out` + scalar returns. `return helper(...)` tail-jumps when frame/ABI match.],
    [Ode 2.0 typeful syntax], [`spec fn`, `struct`, `&out`/`&mut ~> `, `trace T`, `proto`/`mixin`/`fix`], [Typed pure `spec fn`, indexed `struct S[B: nat]`, refinements (`u64<lo..hi>`, `{ x: T | P }`), SoA `[Struct; N]`, `frame(x86_64)` stack structs, `reveal`, and compile-time `proto`/`mixin`/`fix` + contracted `inline fn` lambdas (`=` bind, `:=` mutate, `==` equal).],
  )
]

#with_note([
  *Output-buffer loops:* Header `writes out` grants write permission and `ensures out = f(args)` states the whole byte-list result (`[expr for i in 0..N]`, or a forwarding `def` reaching one); loop `writes out[.. j] = f(args)` records the proved prefix (`<= 64` tail stores after `writes out[.. j]` or head stores before `writes out[j ..]`). Loops that do not write `out` preserve prior `writes` ranges and explicit output bytes natively (do not repeat `writes` on a read-only loop).
])[
  `maintains` takes pure spec expressions (no `.u32`/`.u64` code loads), scaling bounds (`acc <= K * i`), and progress (`pred(buf, 0, n) == pred(buf, i, n)`). To reuse multiple words from one helper call, fill a local `buf tmp[N] align 8` (`8|N`) via `ensures dst = f(args)` (`[g(..., i) for i in 0..N]`), load `tmp.u64`/`tmp.u32`, and bind them in `place { ... }`. Use `unroll r in 0..N { ... }` for fixed round loops over `buf`s.
]

= Multi-File Namespaces (`use`) and Trace Policies

The *trace* of an execution is the sequence of instruction addresses executed and memory addresses accessed (including prefetches). For any linked program `p` and contract accepted by `verdictAll` (`shown`), and any two valid entry states agreeing on entry `rip`, `.rodata` bases `data`, initial `trace`, stack pointer `rsp`/`sp`, return address (`[rsp..rsp+8)` / `x30`), entry buffer pointers, region lengths, and every expression listed in `trace depends on`, `verify_all_trace` proves both plain terminating runs emit the exact same trace. (Speculation, power draw, and variable instruction latency lie outside the architectural model.)

#with_note([
  *Default is trace-equal:* Omitting `trace depends on` (or writing `trace depends on nothing`) marks no scalar argument or buffer byte clean by default (fixed entry pointers and region lengths agree across compared runs, while a scalar loop bound must still be listed as `trace depends on n`). Computed disclosures like `same_ct(want, tag)` bound trace dependence to the stated predicate.
], above: 0.42em)[
  Every `.ode` file is a closed local namespace. Import a shared module by its 52-character BLAKE3-256 raw-file digest (`ode hash file.ode`) with `--store DIR` and qualify its names as `alias.name`. Below is a tested, dual-verified constant-time differing-byte counter split across two files — File 1 is `paper/EXPERIMENTS/tasks/ct_count_spec.ode` (`ode hash` = `4nm36ybvfelwgkhw5up5nrtlzifjqmrgtkwzyype6baecjysqgda`):
]

#block(breakable: false)[
  #codebox("File 1 — Spec module (ct_count_spec.ode)", ct_spec, size: 7.3pt)
  #codebox("File 2 — Caller module (ct_count_reference.ode)", ct_ref, size: 7.3pt)
]

The loop bound depends on `n`. For fixed entry pointers and `n`, the instruction sequence and accessed addresses are independent of the input bytes (`diff`, the increment, and the returned count may depend on those bytes). Thus byte contents need not be disclosed to the trace; both verifiers accepted this example on both targets for `trace depends on n`.

= Helper Functions, Calling Conventions, and Direct Recursion

Introduce a checked helper `fn` when its postcondition (`returns ... below N`) lets callers avoid repeatedly unfolding a branching `def` (`paper/examples/weighted_sum.ode`, dual-verified on both targets):

#fullwidth[
  #grid(
    columns: (3.34in, 0.12in, 3.34in),
    align: (top, top, top),
    codebox("weighted_sum.ode — specification & helper", ws_spec, span: 3.34in, size: 6.6pt),
    [],
    codebox("weighted_sum.ode — caller", ws_fn, span: 3.34in, size: 6.6pt),
  )
]

#with_note([
  *What a contract hides:* `inline fn` pastes its body directly into the caller and verifies it there (zero call overhead; supports `var` and typed `const k: u64` params, `-> ty` return; no `return` inside an `inline fn` loop); keep `inline fn` for straight-line steps and checked `fn` for branching helpers whose contract suffices for callers.
])[
  *Contracts & traces:* Of `w`, the caller sees only `weight_of`'s contract (`w == weight(a[i])` and `w < 256`), supplying the inductive step for `acc <= 255 * i` without unfolding `weight`. A helper's branch conditions must depend only on `trace depends on` (use `select` if `c` must stay out of the trace).

  *Private calls & C ABI:* Between private Ode helpers (verified bottom-up in any source order), the compiler derives exact `preserves` sets automatically; `ode pack` exports System V AMD64 / AAPCS64 (`--c-abi` forces C ABI on an export also called internally).

  *Foreign C/Rust prototypes:* Pass region params (`n bytes`) as pointers (`const uint8_t *`/`uint8_t *`; `*const u8`/`*mut u8`), declare every scalar param—including `u8`/`u32` of width `w`—as full-width `uint64_t`/`u64` in `[0, 2^w - 1]`, and declare scalar returns as `uint64_t`/`u64` (`void`/`()` for void exports).
]

#block(breakable: false)[
  A directly self-recursive `fn` declares `decreases d` (a parameter in `trace depends on`) and a linear (`C + D * d`) or logarithmic (`C + D * bits(d / K)`) stack bound; `return rec_all_zero(...)` lowers to recursive `call`/`bl` + `ret` (never a tail jump):
  #codebox("Authored .ode — complete runnable self-recursive example (dual-verified on both arches)", "def zero_prefix(a, d) {\n    if d == 0 then 1\n    else if a[d - 1] != 0 then 0\n    else zero_prefix(a, d - 1)\n}\n\nfn rec_all_zero(a: n bytes, n: u64, d: u64) -> u64\n    requires d <= n, n <= 65536\n    returns zero_prefix(a, d)\n    decreases d\n    trace depends on a, n, d\n    stack 32 + 32 * d\n{\n    if d == 0 { return 1 }\n    if a[d - 1] != 0 { return 0 }\n    return rec_all_zero(a, n, d - 1)\n}", size: 7.0pt)
]

= Target Blocks, Raw `asm`, Typed SIMD, and `std/`

#par(justify: false)[Portable functions use one `{ ... }` body. For target SIMD widths, CPU gates (`needs avx`/`avx512`/`sha`, `arm64` `needs sha2`), or per-target obligations (`requires aligned(rows, 64)` on `x86_64`, `128` on `arm64`), write `for x86_64[:variant] [needs ...] [stack ...] [requires ...] { ... }` and `for arm64[:variant] ... { ... }`. Mark hand-scheduled raw instruction blocks explicitly with *`for x86_64 asm { ... }`* or *`for arm64 asm { ... }`* (refusing HL statements cleanly; never mix both styles).]

#codebox("Typed SIMD inline fn importing std/vec.ode", "use vec = \"7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra\"  // std/vec.ode\n\ninline fn mix_step(var a: u32x4, var b: u32x4, c: u32x4, const r: u64) {\n    a +%= b\n    b := vec.rotr32(b ^ a, r)\n    a +%= c\n}", size: 7.5pt)

#fullwidth[
  #block(sticky: true, below: 0.30em)[Core typed SIMD operations (`u32x4` on `x86_64` `xmm1..14` and `arm64` `v0..7, v16..29`; `u32x16` on `x86_64 needs avx needs avx512` `zmm1..30` with automatic `vzeroupper` on exit):]
  #set text(size: 8.0pt)
  #set par(justify: false, leading: 0.42em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.28in, 2.52in, 3.00in),
    inset: (x: 5pt, y: 2.7pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Operation*], [*Syntax*], [*Representative lowering (`x86_64` / `arm64`)*]),
    [Load / store], [`inp.u32x4(off)`, `out.u32x4(off) := v` (and `.u32x16`)], [`vmovdqu` (128b) / `vmovdqu32` (512b); `ldr qN`/`str qN` (unaligned on hardware; fixed-count *reads* need const 4-aligned offsets, while `writes` stores accept moving offsets)],
    [Lane ALU / shift], [`a +% b`, `a ^ b`, `a & b`, `a | b`, `a >> k`, `a << k`, `vprord(a, k)`, `rev32_16(a)`], [`vpaddd`/`vpxord`/`vpand`/`vpor` (`vpandd`/`vpord` on `zmm`)/`vpsrld`/`vpslld`/`vprord`; `add.4s`/`eor`/`and`/`orr`/`ushr`/`shl`/`rev32.8h`],
    [Shuffles & align], [`ext4`/`ext8`/`ext12`, `unpacklo32/hi32/lo64/hi64`, `uzp1_32`/`uzp2_32`, `shuf32`/`shufps`/`blend32`/`shufi32x4`], [`vpalignr`, `vpunpck*`, `vpshufd`, `vshufps`, `vpblendd`, `vshufi32x4`; `ext.16b`, `zip1`/`zip2`, `uzp1`/`uzp2`],
    [SHA-256 (`arm64`)], [`x := sha256h(x, y, wk)`, `sha256h2`, `sha256su0`, `sha256su1` (`needs sha2`)], [One instruction each (`x` first; copy `abcd` before `sha256h` for `sha256h2`); x86-64 `sha256rnds2` is raw `asm` (`needs sha`).],
  )
]

Standard `std/` modules have zero compiler privilege and live in the default hash-matched store (`std/vec.ode`, `std/bytes.ode`, `std/int.ode`, `std/chacha20.ode`, `std/poly1305.ode`, `std/xxh64.ode`); structurally identical spec `def`/`const` blocks unify across imported modules. `use alias = "DIGEST"` resolves either a `.ode` file (`ode hash`) or a compiled audited contracted library (`.o` + `.proof` matching `.ode.ocl` digest, invoked as `alias(...)` with postcondition `alias.spec(...)` and zero prover re-runs). Exact digests live in `docs/QUICKSTART.md`.

= Static Performance Analysis (`ode advise`) and Release Checklist

`ode advise SRC --asm --target T --all-archs` (no Lean required) prints every variable's register or explicit stack slot, the lowered assembly, and calibrated pipeline estimates (`cyc/iter`, `cyc/B`, critical paths, hazard hints); `--lanes` traces SIMD word flow. Optional `budget { max_bytes N ... }` blocks or CLI `--max-*` limits act as author-side build gates (exit status `2` on `advise` or after `shown` on `check`) and never change emitted bytes or the `ode audit` verdict. Once `shown`, keep hot state in caller-saved registers, avoid stack traffic on hot paths, and interleave 2–4 independent chains.

#block(width: 6.80in, breakable: false, fill: ivory, stroke: (left: 1.6pt + charcoal), inset: (left: 10pt, right: 10pt, top: 5.5pt, bottom: 5.5pt), above: 0.50em, below: 0.50em)[
  #text(font: "Palatino", size: 8.0pt, fill: charcoal, weight: "bold", tracking: 0.08em)[RELEASE AND AUDIT CHECKLIST]
  #v(2pt)
  #set text(size: 8.4pt)
  #set par(justify: false, leading: 0.46em, spacing: 0.36em)
  + *Contract & obligations:* Confirm each reachable `def` is mathematically well-defined and terminating on admissible contract inputs, explicit `requires` state every value bound and alignment/disjointness assumption, `trace depends on` lists only allowed dependencies, and `ode spec-test` matches concrete vectors (`run`).
  + *Pack with dual verification:* Run `ode pack SRC --c-abi --target T --verifier both --out OBJ --proof PROOF` (adding `--store DIR` for custom `use` stores) and confirm `VERDICT: shown`.
  + *Release audit gate:* Run `ode audit OBJ --proof PROOF --verifier both --expect-contract EXPECTED_ID` (`EXPECTED_ID` from the independently reviewed contract or registry, never `OBJ`), and confirm `AUDIT MODE: match independently expected contract`, `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY`, `COVERAGE: 100% of .text`, and `VERDICT: shown`. Linking `.o` into an executable additionally relies on the linker/loader (mapped spans, direct in-range `.text` relocations, entry resolution to `ode_<52>`, and W^X). For Lean-free auditing, pass `--verifier verify2` to run standalone Rust `ode-verify2` via the shared Python front end.
]

#block(width: 6.80in, above: 0.45em)[
  #line(length: 100%, stroke: 0.45pt + rulecol)
  #v(3pt)
  #set par(justify: false, leading: 0.48em)
  #set text(size: 8.2pt, fill: slate)
  *Further reading:* `paper/ODE.pdf` (Language Report), `docs/QUICKSTART.md` (practitioner edition), `docs/ODE-FOR-AUDITORS.md` (auditor's guide), and `CATALOG.md` (verified library catalog).
]
