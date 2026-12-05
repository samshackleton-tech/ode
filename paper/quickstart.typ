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
        [#text(size: 7.6pt, fill: muted)[Object-code Direct Evidence · Companion to `paper/ODE.pdf` (Rev 22)]],
        [#counter(page).display()],
      )
    ]
  },
)

#set text(font: "Palatino", size: 8.68pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.47em, spacing: 0.42em, first-line-indent: 0pt)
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

#let codebox(label, content, span: 6.80in, size: 7.0pt) = block(
  width: span,
  breakable: false,
  fill: ivory,
  stroke: (left: 1.4pt + slate),
  inset: (left: 9pt, right: 8pt, top: 4.5pt, bottom: 4.5pt),
  above: 0.30em,
  below: 0.34em,
)[
  #text(font: "Palatino", size: 7.1pt, fill: slate, weight: "bold", tracking: 0.07em)[#upper(label)]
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

An Ode file (`.ode`) pairs a short mathematical specification (`def`) with structured systems code (`fn`) that lowers deterministically in written statement order with zero hidden register spills. A prover (relied on for nothing) searches for a `.proof` file, and `ode audit` checks the compiled ELF64 object bytes against the canonical `.ode.ocl` contract using Lean 4 `odeverify`, standalone Rust `ode-verify2`, or `--verifier both`. (This PDF is the concise printable edition; `docs/QUICKSTART.md` provides the full practitioner companion.)

*Scope of `shown` (three premises, object-file boundary; objects emitted by `ode pack`):* (1) *verifier soundness*—accepted `.statement` + `.proof` implies conforming decoded instructions on the table semantics (_accepted implies conforming_, not vice versa); (2) *front-end binding & decoding (relied on, not Lean-proved)*—Bob's shared Python `ode audit` checks the ELF64 subset and `.text` coverage, resolves the active canonical contract `C` (embedded `.ode.ocl` matching `ode_<BLAKE3(C)>`, or `--contract FILE` for stripped objects), translates `C` and local helper contracts into `.statement`, binds export/local spans and relocated call targets, and accounts for every `.text` byte from offset `0` to end via verified spans (allowing instruction-aligned shared-tail entries) plus validated NOP padding; and (3) *release expectation*—only match mode (`--expect-contract` / `--contract`) binds `C` to Bob's ordered contract, alongside confirming `TARGET` and `ABI`. `ode audit` stops at the relocatable `.o`; linking into an executable requires an additional linker/loader premise (mapped spans, applying exactly the audited relocations targeting `.text` with direct in-range resolution, symbol resolution, W^X permissions—not checked by `ode audit`). `shown` models wrapping operations modularly (`+%`/`-%` mod $2^64$ for scalars; `+%` mod $2^32$ per vector lane); it never rules out omissions in the contract, unintended wraparound, post-link edits, or microarchitectural channels.

= A First Program: `all_zero`

Consider `all_zero`, which returns `1` when every byte of an `n`-byte buffer is zero (`[0, 0]` → `1`; `[0, 7]` → `0`; `[]` → `1`). One portable file (`paper/examples/all_zero_hl.ode`) compiles and dual-verifies for both `x86_64` (13 instructions, 48 B) and `arm64` (13 instructions, 52 B):

#codebox("Authored .ode — paper/examples/all_zero_hl.ode", az_hl)

#with_note([
  *Read-only by default:* Because this contract names no `ensures` or `writes` output region, the machine code may read `[a, a + n)` and may write no caller memory at all.
])[
  Every `def` is a pure mathematical definition over exact non-negative integers (`nat`), modular 32-bit `word`s / 64-bit `counter`s, lists, and records; `fn` binds that specification to machine code. Here `n: number` (legacy synonym for `u64`, injected into `nat` `[0, 2^64)`) pairs with `a: n bytes`; `returns zeros(a)` fixes the return value; `trace depends on a, n` permits early exit on any byte (§4 covers constant-time code); and `stack 0` caps stack use below the caller's return slot. Because both targets share identical canonical contracts (`stack 0`, no `needs`, same definitions and clauses), x86-64 and AArch64 yield the exact same 52-character canonical contract ID (`jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika`). Whenever two targets differ in an emitted clause, signature, or reachable definition (`stack 8` vs. `stack 16`, `needs avx`, or different alignment), their canonical bytes—and, subject to BLAKE3 collision resistance, their IDs—differ (target ISA and ABI remain independent release checks).
]

= Checking, Packing, and Dual Auditing

Run all commands from the repository root (`python3 lang/ode_tool.py ...`, abbreviated `ode ...`). `--target` selects the target ISA (`x86_64` or `arm64`); `--arch NAME` or `--all-archs` selects calibrated microarchitecture pipeline models for static speed advice.

#codebox("Development, release, and dual-verifier audit commands (run from repository root)", "python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64\npython3 lang/ode_tool.py advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs\n\npython3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \\\n  --verifier both --out /tmp/all_zero.o --proof /tmp/all_zero.proof\n\npython3 lang/ode_tool.py audit /tmp/all_zero.o --proof /tmp/all_zero.proof --verifier both \\\n  --expect-contract jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika", size: 7.0pt)

#with_note([
  *Mode decision rule:* after CLI flag validation (`--glossary` without `--show-contract` exits `2`), (1) any `--expect-contract ID` or `--contract FILE` selects *match mode* (mismatch always returns `refused`); (2) else `--show-contract` selects *review mode*; (3) else *validate-embedded mode*. `--show-contract` may also accompany match mode.
])[
  Passing `--verifier both` requires agreement from both independent verifiers: Lean 4 `odeverify` (proved sound in Lean 4) and standalone Rust `ode-verify2` (independent alternative, zero Lean code shared, not backed by Lean's soundness proof). Auditors without Lean installed can pass `--verifier verify2` alone; both verifiers check the same decoded `.statement` produced by the shared Python ELF-to-statement front end and the same `.proof` file (where arithmetic rows `r ...` are order-independent, while control tags and bottom-up callee order remain ordered).
]

#codebox("Recorded output of ode audit --verifier both --expect-contract ... (arm64)", "BINARY:   /tmp/all_zero.o\n  AUDIT MODE:        match independently expected contract\n  TARGET:            arm64\n  ABI:               AAPCS64 (arm64 C ABI)\n  BLAKE3(binary):    nxg2iozru6ui6jwlmahegzri5gkveo3e552ne4lyz2ijwp55yl6a\n  BLAKE3(contract):  jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika  (embedded .ode.ocl)\n  SYMBOL:            ode_jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika\n  OBLIGATIONS:       requires=0, needs=none, stack=0\n  TRACE POLICY:      trace depends on a0, a1\n  COVERAGE:          100% of .text (1 function, 13 instructions, 52/52 B; 1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)\n  FRONT END:         ELF64 + decoder (Python)\n  VERIFIERS:         odeverify (shown), verify2 (shown)\n  VERDICT:           shown", size: 6.4pt)

#fullwidth[
  #block(sticky: true, below: 0.32em)[The table below separates verifier verdicts, prover search outcomes, author-side budget gates, and test runs, with per-command exit statuses.]
  #set text(size: 8.0pt)
  #set par(justify: false, leading: 0.44em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.28in, 1.18in, 2.22in, 2.12in),
    inset: (x: 5.5pt, y: 4.0pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Outcome*], [*Tool(s) / exit*], [*Meaning*], [*Next action*]),
    [#text(font: "Menlo", size: 7.6pt, weight: "bold")[shown]], [`audit`, `pack` (`0`); `check` (`0`, or `2` if `budget FAIL`)], [Every selected verifier accepted every path of the decoded `.statement` under the stated contract and table semantics.], [For release: run `ode audit OBJ --proof PROOF --expect-contract EXPECTED_ID --verifier both`, confirm `TARGET`, `ABI`, `COVERAGE: 100% of .text` on `.o`, and apply the linker/loader premise when linking.],
    [#text(font: "Menlo", size: 7.6pt, weight: "bold", fill: accent)[refused with a proof]], [`check`, `refute` (`1`)], [Concrete interpreter execution of the table semantics on an admissible input disagrees with the contract.], [Fix code or contract using the failing input (and SIMD lane trace).],
    [#text(font: "Menlo", size: 7.6pt, weight: "bold", fill: charcoal)[no proof found] / `refused`], [`check`, `pack`, `audit`, verifiers (`1`)], [Prover could not close an obligation (or hit `ODE_PROVE_MAX_FACTS`), or audit/verifier rejected proof, ELF, or ID. Does not refute the code.], [On prover failure: strengthen `maintains`/`writes`/`join` or adjust `ODE_PROVE_MAX_FACTS`; on audit error: inspect expectation or ELF check.],
    [#text(font: "Menlo", size: 7.6pt, weight: "bold", fill: charcoal)[budget FAIL] / CLI or syntax err], [`check`, `advise`, parser (`2`)], [Syntax/register/flag error, or author-side `budget`/`--max-*` exceeded (after `shown` on `check`). Never alters `ode audit`.], [Fix syntax/flags, trim hazards, or adjust `budget` (raising contract `stack` changes `.ode.ocl` ID).],
    [#text(font: "Menlo", size: 7.6pt, weight: "bold", fill: slate)[run] / sampled], [`spec-test` (`0`), `refute` no-hit (`0`)], [Concrete execution without a proof (never a verification verdict).], [Verify with `ode check` and `ode pack` / `ode audit` before shipping.],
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
    inset: (x: 5.0pt, y: 2.8pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Construct*], [*Syntax*], [*Deterministic lowering & proof semantics*]),
    [Scalar locals], [`let x := e`, `var i: u64 := 0`, `var w: u32 := 0`, `var b: u8 := 0`, `{ ... }`], [Allocates one register (`u64`/`number` $[0, 2^64)$, `u32` $[0, 2^32)$, `u8` $[0, 255]$). `u32` and `u8` carry automatic bounds across loops and `join`; `{ ... }` and dead params release registers immediately.],
    [Explicit stack slots], [`stack(x86_64) a, b`, `stack var x: u64 := 0` (`u32`/`u8`/`u32x4`), `stack(x86_64) p: n bytes`, `buf tmp[64] align 64`], [Explicit frame slots—zero hidden spills (`stack(arch)` stripped from `.ocl`); grouped `stack(arch) a, b` moves params or locals in one line. `buf align A` aligns offsets to the 16 B frame base. Registers for variables: `x86_64` 12 scalar (6 kept across a call), 14 `u32x4`; `arm64` 22 (10), 22. More is refused, with the declarations to write `stack` before.],
    [Exact & wrapping arithmetic], [Exact: `+`, `-`, `a * K` (`K` a constant), `+=`, `-=`; Wrapping mod $2^64$: `+%`, `-%`, `+%=`, `-%=`], [Exact ops prove no 64-bit unsigned overflow/underflow. Wrapping ops emit hardware wraparound (`wrap` marker), e.g., `(c -% 65) <= 25`.],
    [Bitwise & shifts], [`a & b`, `a | b`, `a ^ b`, `a << k`, `a >> k`], [Scalar `&`, `|`, `^` work on bytes and `u64` in code and specs (`0/1` flags, byte and affine-sum width bounds, `(a ^ b) ^ b == a`, constant contiguous `&` masks); shifts take constant `k`.],
    [Branchless select], [`select(cmp, t, f)`], [Lowers deterministically to `cmp` + `cmov*`/`csel`. *Eager evaluation:* both arms evaluate before selection and must satisfy their ordinary obligations (in-bounds access, legal shift, callee preconditions, exact arithmetic bounds, and trace policy; register-only values kept out of the trace may be selected freely).],
    [Scalar memory & modes], [`a[i]`, `a.u32(i)`, `a.u64(i)`, `out[i] := v`, `out.u32(i) := v`, `out.u64(i) := v`], [Read-only `a` reads `[a, a+n)`; write-only `out` forbids reads (`wroteW` read-back applies to read/write `in-out` regions). Variable-length `a: n bytes` supports any in-bounds `i` (16-bit: `std/bytes.ode` `load_u16_le`); fixed-count `a: N bytes` requires const 4-aligned offsets for word/vector reads (`unroll` folds `i`), while `writes` stores accept moving offsets.],
    [Bounded returns], [`fn f(...) -> u32`, `-> u8`, `returns E below N`], [Proves `ret < 2^32` / `256` / `N` at every `ret` and supplies that upper bound to every caller (`below N` refines any return type).],
    [Alignment, disjointness, prefetch, streams], [`requires aligned(x, A)`, `disjoint(a, b, G)`, `prefetch_l1`/`nta`, `stream_u32x4`/`u32x16`/`u64x2`/`u32x4x2`], [`aligned(x, A)` (power-of-two `A >= 2`) proves `x & (A-1) == 0`; `disjoint(..., G)` ($G > 0$, e.g., `1`, `64`, `128`, `4096`) propagates across sub-slices; prefetches are trace-checked; `vmovntdq` needs verified 16 B / 64 B alignment.],
    [Runtime loops], [`for i in lo..hi [step k] [maintains ...] [writes ...]`, `while cond ... decreases E`], [Counted `for` requires `lo <= hi` and `(hi - lo) % k == 0` when nonempty (`k > 0`), reaches `i == hi` on exhaustion unless exited via `return`/`break`, and tracks `lo <= i <= hi` and `decreases hi - i`; `while` requires `decreases E`.],
    [Compile-time replication], [`unroll i in lo..hi [step k] { ... }` (legacy `for ... unroll` accepted)], [Expands straight-line at compile time with constant `i` in *both* High-Level Ode and raw `asm`. Proof search uses `ODE_PROVE_MAX_FACTS` (default `1600`; `=0` for no cap) and reports the exact `.ode` line when hit so you can add `join maintains` or factor a helper.],
    [Acyclic branch merge], [`join maintains fact1, fact2`], [Merges `k` `if`/`else` diamonds into `2k` segments instead of $2^k$ paths and resets linear facts. Preserved stack slots (`keep_slot`) and vector regs (`keep_vec`) survive across `join` and loops.],
    [Calls & tail calls], [`let r := helper(a, b)`, `return helper(a, b)`], [Private calls auto-derive exact `preserves` (up to 12 reg args; `--c-abi` takes 6 on `x86_64`, 8 on `arm64`); write-only `out: N bytes` callers compose `ensures out = f(...)` callees directly. `return helper(...)` lowers to a tail jump (`jmp`/`b`) when frame/ABI/footprint match; direct self-recursion lowers to `call`/`bl` + `ret`.],
  )
]

#with_note([
  *Output-buffer loops:* With `ensures out = f(args)`, write `writes out[.. j] = f(args)` when counting up or `writes out[j ..] = f(args)` when counting down.
])[
  Write inductive bounds that scale with `i` (`maintains acc <= K * i`, `s * g <= n`) and progress relations (`maintains pred(buf, 0, n) == pred(buf, i, n)`). Use `unroll r in 0..N { ... }` for fixed round loops over stack-buffered vector `buf`s so stack-buffer words stay known across rounds.
]

= Multi-File Namespaces (`use`) and Trace Policies

The *trace* of an execution is the sequence of instruction addresses executed and memory addresses accessed (including prefetches). For any linked program `p` and contract accepted by `verdictAll` (`shown`), and any two valid entry states agreeing on entry `rip`, `.rodata` bases `data`, initial `trace`, stack pointer `rsp`/`sp`, return address (`[rsp..rsp+8)` / `x30`), entry buffer pointers, region lengths, and every expression listed in `trace depends on`, `verify_all_trace` proves both plain terminating runs emit the exact same trace. (Speculation, power draw, and variable instruction latency lie outside the architectural model.)

#with_note([
  *Default is trace-equal:* Omitting `trace depends on` (or writing `trace depends on nothing`) marks no scalar argument or buffer byte clean by default (fixed entry pointers and region lengths agree across compared runs, while a scalar loop bound must still be listed as `trace depends on n`). Computed disclosures like `same_ct(want, tag)` bound trace dependence to the stated predicate.
], above: 0.42em)[
  Every `.ode` file is a closed local namespace. Import a shared module by its 52-character BLAKE3-256 raw-file digest (`ode hash file.ode`) with `--store DIR` and qualify its names as `alias.name`. Below is a tested, dual-verified constant-time differing-byte counter split across two files — File 1 is `paper/EXPERIMENTS/tasks/ct_count_spec.ode` (`ode hash` = `4nm36ybvfelwgkhw5up5nrtlzifjqmrgtkwzyype6baecjysqgda`):
]

#codebox("File 1 — Spec module (ct_count_spec.ode)", ct_spec, size: 6.9pt)
#codebox("paper/EXPERIMENTS/tasks/ct_count_reference.ode", ct_ref, size: 6.9pt)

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
  *What a contract hides:* `inline fn` pastes its body directly into the caller and verifies it there (zero call overhead; declare `-> ty` when returning a value); keep `inline fn` for straight-line steps and checked `fn` for branching helpers whose contract suffices for callers.
])[
  Of `w`, the caller sees only `weight_of`'s contract (`w == weight(a[i])` and `w < 256`, which together with the loop invariant supplies the inductive step for `acc <= 255 * i`), so testing `w == 255` matches `weight(a[i]) == 255` without unfolding `weight`. A helper's branch conditions must depend only on what its `trace depends on` names (if a helper branches on `c`, list `trace depends on c`; if `c` must stay out of the trace, use `select` instead of `if`). Between private Ode helpers (in any source order, verified bottom-up), the compiler derives exact `preserves` sets automatically; every packed `.o` export (`ode pack`) uses System V AMD64 / AAPCS64 (`--c-abi` forces C ABI when exporting a function also called internally). *Foreign C/Rust prototypes:* pass region parameters (`n bytes`) as pointers (`const uint8_t *`/`uint8_t *` in C; `*const u8`/`*mut u8` in Rust), declare every scalar parameter—including narrow `u8`/`u32` of declared width `w`—as a full-width `uint64_t` (C) or `u64` (Rust `extern "C"`) in `[0, 2^w - 1]`, and declare scalar returns as `uint64_t`/`u64` (or `void` for void exports; the proved width bound applies to that full-width return value).
]

#block(breakable: false)[
  A directly self-recursive `fn` declares `decreases d` (a parameter in `trace depends on`) and a linear (`C + D * d`) or logarithmic (`C + D * bits(d / K)`) stack bound; `return rec_all_zero(...)` lowers to recursive `call`/`bl` + `ret` (never a tail jump):
  #codebox("Authored .ode — complete runnable self-recursive example (dual-verified on both arches)", "def zero_prefix(a, d) {\n    if d == 0 then 1\n    else if a[d - 1] != 0 then 0\n    else zero_prefix(a, d - 1)\n}\n\nfn rec_all_zero(a: n bytes, n: u64, d: u64) -> u64\n    requires d <= n, n <= 65536\n    returns zero_prefix(a, d)\n    decreases d\n    trace depends on a, n, d\n    stack 32 + 32 * d\n{\n    if d == 0 { return 1 }\n    if a[d - 1] != 0 { return 0 }\n    return rec_all_zero(a, n, d - 1)\n}", size: 7.0pt)
]

= Target Blocks, Raw `asm`, Typed SIMD, and `std/`

Portable functions use one `{ ... }` body. For target SIMD widths, CPU gates (`needs avx`/`avx512`/`sha`, `arm64` `needs sha2`), or per-target obligations (`requires aligned(rows, 64)` on `x86_64`, `128` on `arm64`), write `for x86_64[:variant] [needs ...] [stack ...] [requires ...] { ... }` and `for arm64[:variant] ... { ... }`. Mark hand-scheduled raw instruction blocks explicitly with *`for x86_64 asm { ... }`* or *`for arm64 asm { ... }`* (refusing HL statements cleanly; never mix both styles).

#codebox("Typed SIMD inline fn importing std/vec.ode (same verified snippet as docs/QUICKSTART.md)", "use vec = \"7zpczpzr6tshzr6ew4fnhluakp3vs4q3xu4pndhflmztv6rdpqra\"  // std/vec.ode\n\ninline fn mix_step(var a: u32x4, var b: u32x4, c: u32x4) {\n    a +%= b\n    b := vec.rotr32(b ^ a, 8)\n    a +%= c\n}", size: 7.2pt)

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

Standard `std/` modules have zero compiler privilege and live in the default hash-matched store (no `--store std` needed): `std/vec.ode`, `std/bytes.ode`, `std/int.ode`, `std/chacha20.ode` (`chacha20_block`, `cc_ks_byte_fn`), and `std/poly1305.ode` (`poly1305_mac`). `use alias = "DIGEST"` resolves either a `.ode` file (`ode hash`) or a compiled audited contracted library (`.o` + `.proof` matching `.ode.ocl` digest, invoked as `alias(...)` with postcondition `alias.spec(...)` and zero prover re-runs). Exact digests live in `docs/QUICKSTART.md`.

= Static Performance Analysis (`ode advise`) and Release Checklist

`ode advise SRC --asm --target T --all-archs` (no Lean required) prints every variable's register or explicit stack slot, the lowered assembly, and calibrated microarchitecture pipeline estimates (`cyc/iter`, `cyc/B`, critical paths, hazard hints); `--lanes` traces SIMD word flow. Optional `budget { max_bytes N ... }` blocks or CLI `--max-*` limits act as author-side build gates (exit status `2` on `advise` or after `shown` on `check`) and never change emitted bytes or Bob's `ode audit` verdict. Once `shown`, keep hot state in caller-saved registers, eliminate explicit stack traffic on hot paths, and interleave 2–4 independent chains.

#block(width: 6.80in, breakable: false, fill: ivory, stroke: (left: 1.8pt + accent), inset: (left: 10pt, right: 10pt, top: 7pt, bottom: 7pt), above: 0.65em, below: 0.65em)[
  #text(font: "Palatino", size: 8.1pt, fill: accent, weight: "bold", tracking: 0.08em)[RELEASE AND AUDIT CHECKLIST]
  #v(3pt)
  #set text(size: 8.7pt)
  #set par(justify: false, leading: 0.50em, spacing: 0.42em)
  + *Contract & obligations:* Confirm each reachable `def` is mathematically well-defined and terminating on admissible contract inputs, explicit `requires` state every value bound and alignment/granule-disjointness assumption (in addition to implicit entry validity, writable-region disjointness, and ABI duties), `trace depends on` lists only allowed dependencies, and `ode spec-test` matches concrete test vectors (`run`).
  + *Pack with dual verification:* Run `ode pack SRC --c-abi --target T --verifier both --out OBJ --proof PROOF` (adding `--store DIR` for `use` imports) and confirm `VERDICT: shown`.
  + *Independent-expectation audit (release gate):* Run `ode audit OBJ --proof PROOF --verifier both --expect-contract EXPECTED_ID` where `EXPECTED_ID` comes from the independently reviewed specification or registry (never from `OBJ`), and confirm `AUDIT MODE: match independently expected contract`, `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY`, `COVERAGE: 100% of .text`, and `VERDICT: shown` on the relocatable `.o`. Linking `.o` into an executable relies on the linker/loader to map spans faithfully, apply exactly the audited relocations targeting `.text` (normally in `.rela.text`) with direct in-range destinations, resolve the audited entry (`ode_<52>` for packed objects), and enforce W^X permissions (not checked by `ode audit`). *(Lean-free alternative: replace `--verifier both` with `--verifier verify2` to run standalone Rust `ode-verify2` via the shared Python front end, without Lean's soundness proof.)*
]

#block(width: 6.80in, above: 0.45em)[
  #line(length: 100%, stroke: 0.45pt + rulecol)
  #v(3pt)
  #set par(justify: false, leading: 0.48em)
  #set text(size: 8.2pt, fill: slate)
  *Further reading:* `paper/ODE.pdf` (Language Report, Revision 22), `docs/QUICKSTART.md` (practitioner edition), `docs/ODE-FOR-AUDITORS.md` (auditor's guide), and `CATALOG.md` (verified library catalog).
]
