// The Ode Quickstart (Ode 2.0 concise printable edition).
// Synchronized with docs/QUICKSTART.md (full practitioner edition) and paper/ODE.pdf.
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
#let ws_spec  = ws_raw.slice(ws_raw.position("spec fn weight("), ws_raw.position("\nextern \"C\" fn weighted_sum(")).trim(at: end)
#let ws_fn    = ws_raw.slice(ws_raw.position("extern \"C\" fn weighted_sum(")).trim(at: end)
#let xxh_raw  = read("/std/xxh64.ode").trim(at: end)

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
  #text(font: "Palatino", size: 8.2pt, fill: accent, weight: "bold", tracking: 0.14em)[ODE 2.0 · PRACTITIONER'S QUICKSTART]
  #v(3pt)
  #text(font: "Palatino", size: 20pt, fill: ink, weight: "bold")[Writing Verified Machine Code in Ode]
  #v(3pt)
  #text(font: "Palatino", size: 10.0pt, fill: slate, style: "italic")[
    Write a contract, prove a loop, and check the object on x86-64 and AArch64.
  ]
  #v(6pt)
  #line(length: 100%, stroke: 0.9pt + charcoal)
]

#block(width: 6.80in, above: 0pt, below: 0.45em)[
  How much of a byte slice must you read to decide whether it contains only zeros? Design three things together: the mathematical answer (`spec fn`), the computation (`fn`) and the argument connecting them. The invariant below states what must stay true as the loop advances.
]

= A First Program: `all_zero`

The first nonzero byte settles the question. The trace records the instructions run and the memory addresses used. Here `trace` permits them to depend on the bytes, so the loop can exit early. For `[0, 0]` the answer is `true`, for `[0, 7]` it is `false`, and for `[]` it is `true`. The same source gives 13 instructions on each target (48 bytes on x86-64, 52 on AArch64).

#codebox("paper/examples/all_zero_hl.ode", az_hl, size: 9.3pt)

#with_note([
  *Read-only by default.* The contract names no `&out` or `&mut` parameter. The machine may read the slice but may not write caller memory. `stack(0)` permits no local frame.
])[
  *Why the loop works.* At `i == 0` the invariant reads `zeros(a) == zero_from(a, 0)` by definition. A zero byte leaves the same question about the rest of the slice, so advancing `i` preserves the equality. At the end, `zero_from(a, a.len)` is `true`: no bytes remain.

  #v(4pt)
  *What to review.* Check calls and results against the declared types. Check termination on the intended domain: here `a.len - at` decreases with each call. The verifier reads a _statement_ that pairs decoded instructions with a translation of the contract. It omits parameter and result types on mathematical definitions.

  #v(4pt)
  *Contract ID (both targets).* The BLAKE3 digest of the canonical contract text, in 52 characters, is:
  #block(inset: (left: 5pt, y: 5pt), above: 2pt, below: 4pt)[#text(font: "Menlo", size: 9.0pt)[yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra]]

  A different stack bound, feature requirement or reachable definition changes the ID. Check target and calling convention separately.
]

#block(width: 6.80in, above: 0.85em)[
  #v(6pt)
  #set enum(spacing: 4pt)
  *What does `shown` cover?* To conclude that the object meets the contract you ordered, check three things:
  + *Verification.* The auditor need not rely on the prover that found the proof. If a sound verifier accepts the `.statement` and `.proof`, the decoded instructions meet their contract under the instruction-table semantics.
  + *Binding.* Both verifiers share a Python front end. It checks the ELF64 subset, resolves the contract, translates it and the helper contracts, binds calls and accounts for all of `.text`, including padding. Lean's proof does not cover that translation.
  + *Expectation.* Match the contract against an independent choice (`--expect-contract` or `--contract`). Also check `TARGET` and `ABI`.

  #v(3pt)
  The audit stops at the relocatable `.o` file. It does not cover omissions in the contract, changes during linking, or microarchitectural channels outside the modeled trace.
]

#pagebreak()
= Checking, Packing, and Dual Auditing

Build the object and its separate proof. Then check both against the ID from §1. Run from the repository root; `ode` abbreviates `python3 lang/ode_tool.py`. The last command requires both verifiers to agree. If either rejects the proof, the audit stops.

#codebox("Development, release, and dual-verifier audit commands", "python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64\npython3 lang/ode_tool.py advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs\n\npython3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \\\n  --verifier both --out /tmp/all_zero.o --proof /tmp/all_zero.proof\n\npython3 lang/ode_tool.py audit /tmp/all_zero.o --proof /tmp/all_zero.proof --verifier both \\\n  --expect-contract yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra", size: 8pt)

#with_note([
  *Audit mode selection:*
  1. `--expect-contract` or `--contract` → *match mode* (mismatch refuses).
  2. Else `--show-contract` → *review mode* (`--glossary` requires it, else exit `2`).
  3. Else → *validate-embedded mode*.
])[
  `--verifier both` requires agreement between Lean 4 `odeverify` and Rust `ode-verify2`. They share a front end but no verification code. Rust alone (`--verifier verify2`) needs no Lean installation and does not inherit Lean's soundness proof.
]

#codebox("AArch64 audit — selected fields from the example above", "BINARY:            /tmp/all_zero.o\nAUDIT MODE:        match independently expected contract\nTARGET:            arm64\nABI:               AAPCS64 (arm64 C ABI)\nBLAKE3(binary):    qaz4rdd3bcuomwrfca5t63ct55j5ijq5mwugw2363jhlt6twaejq\nBLAKE3(contract):  yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra  (embedded .ode.ocl)\nSYMBOL:            ode_yxweman3yfmy4c5jsrwog5ipwi7px4lmmzse4admez72yn2zrcra\nOBLIGATIONS:       requires=0, needs=none, stack=0\nTRACE POLICY:      a0, a0.len\nCOVERAGE:          100% of .text (1 fn, 13 insns, 52/52 B; 1 export, 0 extra exec, 0 hooks, 0 undefs)\nFRONT END:         ELF64 + decoder (Python)\nVERIFIERS:         odeverify (shown), verify2 (shown)\nVERDICT:           shown", size: 7.7pt)

#fullwidth[
  #block(sticky: true, below: 0.30em)[Use the outcome and exit status to decide what to check next.]
  #set text(size: 7.9pt)
  #set par(justify: false, leading: 0.43em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.35in, 1.34in, 1.97in, 2.14in),
    inset: (x: 5.0pt, y: 3.6pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Outcome*], [*Command & exit*], [*Meaning*], [*Next action*]),
    [`shown`], [`pack`, `audit`: 0; `check`: see below], [All selected verifiers accepted the proof.], [Check the expected ID, target, ABI and full code coverage.],
    [#text(font: "Menlo", size: 7.4pt)[refused with a proof]], [`check`, `refute`: 1], [A concrete execution contradicts the contract.], [Inspect the input and the violated clause.],
    [#text(font: "Menlo", size: 7.4pt)[no proof found]], [`check`, `pack`: 1], [Search stopped. The program may be correct.], [Identify the missing step in the argument.],
    [`run`], [`spec-test`: 0], [A test on selected inputs.], [Ask for a proof before release.],
  )
]

#with_note([
  *Which line?* Count physical lines from 1, including the helper header. The first command below lists groups with the most steps. The second selects one in this example.
])[
  *Exit status.* With `shown`, `check` exits 0 unless a separate budget failed, in which case it exits 2. A rejected file or ID ends `audit` with status 1. Invalid command options give status 2.

  #v(5pt)
  *Read one deduction.* The machine adds the address of `a` and the loop index. The proof must show, among other things, that the sum is nonnegative. Ask `ode advise` to check the supplied proof and display the argument. Lines 12–16 give the rows. Line 17 (`q`) ends the group.
]

#codebox("Inspect the AArch64 object and its certificate", "ode advise /tmp/all_zero.o --proof /tmp/all_zero.proof\node advise /tmp/all_zero.o --proof /tmp/all_zero.proof --line 12", size: 8pt)

#codebox("Reading the group that starts at line 12 — excerpt", "   +12  .add .x13 .x0 .x8\n   To show: v0 + v41 >= 0\n   12  [0] v41 >= 0           in prefix context\n   13  [1] v0 >= 0            also an entry fact\n   14  [2] v0 + v41 <= -1     negated goal\n   15  [3] v41 <= -1          1 * [1] + 1 * [2]\n   16  [4] -1 >= 0            1 * [0] + 1 * [3]", size: 8pt)

#with_note([
  *How was it found?* Add `--show-search` to `pack` for discovery attempts, arithmetic work and trimming. The certificate records just the proof, not the search.
])[
  `+12` is the instruction offset in bytes. The left column counts file lines. Brackets number rows in this group. Here `v0` is the address and `v41` the index. Row `[2]` supposes the sum is negative. Add `[1]` and `[2]` to get `[3]`: the index would be negative. Rows `[0]` and `[3]` then give the contradiction in `[4]`.
]

#pagebreak()
= Structured Language, Types, and Memory Model

#fullwidth[
  #block(sticky: true, below: 0.32em)[To see where the loop index lives, run `ode advise SRC --asm`. Each row below relates a source construct to its effect.]
  #set text(size: 8.1pt)
  #set par(justify: false, leading: 0.44em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.32in, 2.28in, 3.20in),
    inset: (x: 5.0pt, y: 2.5pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Construct*], [*Example*], [*Effect and proof obligations*]),
    [Bindings & blocks], [`let x = e`, `var i: u64 := 0`, `{ ... }`], [`=` binds immutably; `:=` mutates; `==` tests equality. `u32`/`u8` carry automatic bounds across loops and `join`; `{ ... }` and `drop x` release registers immediately.],
    [Refinements & capabilities], [`u64<lo..hi>`, `&[T]`, `&[T; N]`, `&out [T; N]`, `&mut T ~> U`, `&Struct`, `old(x)`], [Refinements impose bounds. `&out` writes disjoint memory. `&mut T ~> U` reads a `T` and leaves a `U`.],
    [Explicit stack frames], [`frame var st: S`, `frame(x86_64) var st: S`, `var tmp: [u8; 64] align(64)`], [You choose stack storage. `frame(x86_64)` puts the value on the stack on x86-64 and in registers on AArch64.],
    [Exact & wrapping arithmetic], [`+`, `-`, `a * K` (constant `K`); `+%`, `-%`, `*%`], [The proof must show that exact results fit. The three operators ending in `%` wrap modulo $2^w$ at width `w`.],
    [Bitwise & shifts], [`a & b`, `a | b`, `a ^ b`, `a << k`, `a >> k`, `a >>> k`], [Scalar `&`, `|`, `^` and constant shifts `k` in `0..63` work in code and specs (`>>>` rotates 32-bit `u32` words; `/ 2^k` or `* 2^k` on exact `nat`).],
    [Branchless select], [`select(cmp, t, f)`], [Both arms evaluate before `cmp` and `cmov*` or `csel`. Bind calls before the selection.],
    [Scalar & strided memory], [`a[i]`, `a.u32(i)`, `a.u64(i)`, `out[i] := v`, `out.u32(i) := v`, `[Struct; N]`], [Read-only `&[u8]` accepts dynamic `a.len` (`std/bytes.ode` for 16-bit); writable outputs take fixed `N`. Arrays of structures use strided byte runs.],
    [Preconditions, prefetch, streams], [`requires aligned(x, A)`, `disjoint(a, b, G)`, `prefetch_l1`/`nta`, `stream_u32x4`/`u32x16`], [`requires` accepts linear comparisons, `aligned(x, A)` ($A >= 2$ power of two), and `disjoint(a, b, G)` ($G > 0$). Prefetches are trace-checked; `vmovntdq` needs 16/64 B alignment.],
    [Runtime loops], [`for i in lo..hi [step k] invariant ...`, `while cond invariant ... decreases E`], [Counted `for` proves `lo <= hi` and `(hi - lo) % k == 0` when nonempty, auto-tracks `lo <= i <= hi` and `decreases hi - i`. Output prefixes use `invariant out[0..i] == [...]`.],
    [Compile-time staging], [`unroll i in lo..hi { ... }`, `proto`/`mixin`/`fix`, `inline fn`], [Expansion precedes lowering. Long straight paths can reach `ODE_PROVE_MAX_FACTS` (default `1600`). The prover identifies the source line.],
    [Acyclic branch merge], [`join invariant fact1, fact2`], [Describe what both arms establish. The proof continues from one state that retains prior writes.],
    [Calls & tail calls], [`let r = helper(a, b)`, `return helper(a, b)`, `calling { preserves_all }`], [Private calls derive `preserves` (`calling { preserves_all }` preserves every non-return GPR); byte-output callees support strided `le_bytes(1|2|4|8, ...)` runs and combined `&out` + scalar returns.],
  )
]

#fullwidth[
  For a loop that writes `out`, specify the whole result with `ensures out == [e for i in 0..N]`. The invariant describes the prefix already written. To pass several words between helpers, use a stack array such as `var tmp: [u64; 4] align(8)`.
]

= Multi-File Namespaces (`use`) and Trace Policies

#with_note([
  *The trace* records instruction addresses and memory addresses, including prefetches. It does not model speculation, power or variable latency. Add `trace` or `reveal` only for intended dependencies.
])[
  A file digest pins the module contents, not its location (`ode hash file.ode`). The example imports `std/xxh64.ode` as `xxh` and calls its `xxh64_mix_lane` and `xxh64_avalanche` functions. In this example neither `seed` nor `lane` may affect the trace. For the same entry addresses, lengths and other permitted inputs, changing either number must leave the sequence of instruction and memory addresses the same.
]

#codebox("Caller importing std/xxh64.ode (a local frame, an output and a scalar result)", "use xxh = \"cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya\"\n\nstruct MixState { acc: u64, }\n\nextern \"C\" fn xxh_pack(out: &out [u8; 8], seed: u64, lane: u64) -> (h: u64)\n    ensures h == xxh.xxh64_avalanche_spec(xxh.xxh64_step(seed, lane)),\n            out == [u8((seed +% i) & 255) for i in 0..8]\n    stack(192)\n{\n    frame(x86_64) var st: MixState\n    let m = xxh.xxh64_mix_lane(seed, lane)\n    st.acc := xxh.xxh64_avalanche(m)\n    for i in 0..8\n        invariant out[0..i] == [u8((seed +% j) & 255) for j in 0..i]\n    {\n        out[i] := u8(seed +% i)\n    }\n    return st.acc\n}", size: 8.3pt)

#pagebreak()
= Helper Functions, Calling Conventions, and Direct Recursion

A helper can make the caller's proof shorter. Consider a sum that stops at the first byte of weight 255. The caller needs the weight and a bound, not the branches used to compute it. Here is `paper/examples/weighted_sum.ode`, checked on both targets:

#fullwidth[
  #grid(
    columns: (3.20in, 0.12in, 3.48in),
    align: (top, top, top),
    codebox("weighted_sum.ode — specification & helper", ws_spec, span: 3.20in, size: 6.9pt),
    [],
    codebox("weighted_sum.ode — caller", ws_fn, span: 3.48in, size: 6.9pt),
  )
]

#codebox("The step when w is not 255", "At the loop head    weighted(a) == sum_from(a, i, acc)\nFrom the helper     w == weight(a[i])\nAt the next head    weighted(a) == sum_from(a, i + 1, acc + w)", size: 9pt)

#with_note([
  *Which kind of helper?* A checked `fn` gives the caller a contract to use. An `inline fn` expands into its caller. Use it for a straight-line sequence where you want the instructions at the call site.
])[
  *Design the invariant.* Start with the answer the caller wants, `weighted(a)`. Equate it to the answer obtained by finishing the calculation from the current `i` and `acc`. At loop entry `i` and `acc` are both zero.

  While `i < a.len`, expand `sum_from` once at the current state. If `w == 255`, the answer is already `acc`. Otherwise the next state has index `i + 1` and sum `acc + w`. This is exactly what the loop computes. At the end of the slice the answer is `acc` again.

  *Check the arithmetic too.* `weight_of` returns a `u8`, so `w <= 255`. From `acc <= 255 * i` it follows that `acc + w <= 255 * (i + 1)`. For up to 1,000 bytes the sum is at most 255,000, well within `u64`.

  *Private calls & C ABI:* Between private Ode helpers (verified bottom-up in any source order), the compiler determines which registers survive. `calling { preserves_all }` preserves the general-purpose registers apart from the result; `extern "C" fn` or `--c-abi` exports System V AMD64 / AAPCS64.

  *Calling from C or Rust.* Pass even a narrow integer in a full 64-bit register, with its upper bits zero.
  - Use `uint64_t` or `u64` for scalar parameters and returns. Supply values that fit the declared width. A void function returns `void` or `()`.
  - Pass buffers by pointer. A slice `&[T]` adds a 64-bit length. Match access rights with `const` or writable pointers.

]

#block(breakable: false)[
  A directly self-recursive `fn` declares `decreases d` (`d` must be `trace`-typed) and a linear (`C + D * d`) or logarithmic (`C + D * bits(d / K)`) stack bound; `return rec_all_zero(...)` lowers to `call` or `bl` followed by `ret`:
  #codebox("Recursion in the definition and in the machine function", "spec fn zero_prefix(a: &[u8], d: nat) -> bool\n    requires d <= a.len\n    decreases d\n{\n    if d == 0 { true }\n    else if a[d - 1] != 0 { false }\n    else { zero_prefix(a, d - 1) }\n}\n\nextern \"C\" fn rec_all_zero(a: &[trace u8], d: trace u64) -> trace bool\n    requires d <= a.len, a.len <= 65536\n    ensures result == zero_prefix(a, d)\n    decreases d\n    stack(32 + 32 * d)\n{\n    if d == 0 { return true }\n    if a[d - 1] != 0 { return false }\n    return rec_all_zero(a, d - 1)\n}", size: 8.5pt)
]

#pagebreak()
= Target Blocks, Raw `asm`, Typed SIMD, and `std/`

#par(justify: false)[Use a portable body when both targets need the same operations. When register widths or instruction sets differ, give each machine its own block: `for x86_64 needs(avx) { ... }` and `for arm64 { ... }`, for example. To schedule individual instructions, use `for x86_64 asm { ... }` or `for arm64 asm { ... }` inside the same source file.]

#codebox("Typed SIMD inline fn importing std/vec.ode", "use vec = \"iezlfxtua3vrjr4qolftf352l5tib24uzusoykw5cwe4aqjgujqa\"  // std/vec.ode\n\ninline fn mix_step(a: u32x4, b: u32x4, c: u32x4, comptime r: u64) -> u32x4 {\n    let t = a +% b\n    return vec.rotr32(b ^ t, r) +% c\n}", size: 8.7pt)

#fullwidth[
  #block(sticky: true, below: 0.30em)[Core typed SIMD operations (`u32x4` on `x86_64` `xmm1..14` and `arm64` `v0..7, v16..29`; `u32x16` on `x86_64 needs(avx, avx512)` `zmm1..30` with automatic `vzeroupper` on exit):]
  #set text(size: 8.0pt)
  #set par(justify: false, leading: 0.42em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.28in, 2.52in, 3.00in),
    inset: (x: 5pt, y: 2.7pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Operation*], [*Syntax*], [*Representative lowering (`x86_64` / `arm64`)*]),
    [Load / store], [`inp.u32x4(off)`, `out.u32x4(off) := v` (and `.u32x16`)], [`vmovdqu` (128b) / `vmovdqu32` (512b); `ldr qN`/`str qN` (fixed-count reads use const 4-aligned offsets; output stores accept moving offsets)],
    [Lane arithmetic and shifts], [`a +% b`, `a ^ b`, `a << k`, `a >> k`], [For example, addition uses `vpaddd` or `add.4s`; left shift uses `vpslld` or `shl`.],
    [Shuffles and alignment], [`ext4`, `uzp1_32`, `uzp2_32`, `shuf32`], [For example, `ext` or `uzp1` on AArch64; `vpshufd` on x86-64.],
    [SHA-256 (`arm64`)], [`x := sha256h(x, y, wk)`, `sha256h2`, `sha256su0`, `sha256su1` (`needs(sha2)`)], [One instruction each (`x` first; copy `abcd` before `sha256h` for `sha256h2`); x86-64 `sha256rnds2` is raw `asm` (`needs(sha)`).],
  )
]

Modules in `std/` are ordinary Ode source. The default store includes `vec.ode`, `bytes.ode`, `int.ode` and `xxh64.ode`. See `docs/QUICKSTART.md` for their full digests.

A `use` digest can also identify a compiled library by the digest of its embedded contract. The caller invokes `alias(...)` and refers to the postcondition as `alias.spec(...)`. The packer reuses the library proof and verifies the complete bundle.

= Static Performance Analysis (`ode advise`) and Release Checklist

Before choosing an instruction sequence, compare its code size, register use and estimated throughput. Run `ode advise SRC --asm --target T --all-archs` for pipeline estimates; `--lanes` shows SIMD word flow. Limits such as `--max-bytes` and `--max-cyc` let a build reject a correct but costly routine. Exceeding a limit gives status 2, even after `shown` on `check`.

#block(width: 6.80in, breakable: false, fill: ivory, stroke: (left: 1.6pt + charcoal), inset: (left: 10pt, right: 10pt, top: 5.5pt, bottom: 5.5pt), above: 0.50em, below: 0.50em)[
  #text(font: "Palatino", size: 8.0pt, fill: charcoal, weight: "bold", tracking: 0.08em)[RELEASE AND AUDIT CHECKLIST]
  #v(2pt)
  #set text(size: 9.0pt)
  #set par(justify: false, leading: 0.54em, spacing: 0.50em)
  #set enum(spacing: 5pt)
  + *Contract:* Check the argument and result types, definedness and termination of each reachable `spec fn`. Check caller duties (`requires`, bounds, alignment, disjointness), trace permissions (`trace`, `reveal`) and concrete vectors with `ode spec-test` (`run`).
  + *Pack with dual verification:* Run `ode pack SRC --c-abi --target T --verifier both --out OBJ --proof PROOF` (adding `--store DIR` for custom `use` stores) and confirm `VERDICT: shown`.
  + *Audit the release.* Run `ode audit OBJ --proof PROOF --verifier both --expect-contract EXPECTED_ID` with the ID of a contract you reviewed independently. Confirm match mode, target, ABI, caller obligations, trace policy, full coverage and `shown`. Check placement, relocations, entry point and page permissions separately when linking.
]

#block(width: 6.80in, above: 0.45em)[
  #line(length: 100%, stroke: 0.45pt + rulecol)
  #v(3pt)
  #set par(justify: false, leading: 0.48em)
  #set text(size: 8.2pt, fill: slate)
  *Further reading:* `paper/ODE.pdf` (Language Report), `docs/QUICKSTART.md` (practitioner edition), `docs/ODE-FOR-AUDITORS.md` (auditor's guide), and `CATALOG.md` (targets and evidence).
]
