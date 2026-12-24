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

The first nonzero byte settles the question. The trace records the instructions run and the memory addresses used. Here `vartime` permits them to depend on the bytes, so the loop can exit early. For `[0, 0]` the answer is `true`, for `[0, 7]` it is `false`, and for `[]` it is `true`. The same source gives 13 instructions on each target (48 bytes on x86-64, 52 on AArch64).

#codebox("paper/examples/all_zero_hl.ode", az_hl, size: 9.3pt)

#with_note([
  *Read-only by default.* The contract names no `out` or `mut` parameter. The machine may read the slice but may not write caller memory. `stack(0)` permits no local frame.
])[
  *Why the loop works.* At `i == 0` the invariant reads `zeros(a) == zero_from(a, 0)` by definition. A zero byte leaves the same question about the rest of the slice, so advancing `i` preserves the equality. At the end, `zero_from(a, a.len)` is `true`: no bytes remain.

  #v(4pt)
  *What to review.* Check calls and results against the declared types. Check termination on the intended domain: here `a.len - at` decreases with each call. The verifier reads the contract from its text and the decoded instructions from a _statement_. What it reads omits parameter and result types on mathematical definitions.

  #v(4pt)
  *Contract ID (both targets).* In §2, give the auditor this BLAKE3 digest of the canonical contract:
  #block(inset: (left: 5pt, y: 5pt), above: 2pt, below: 4pt)[#text(font: "Menlo", size: 9.0pt)[zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa]]

  A different stack bound, feature requirement or reachable definition changes the ID. Check target and calling convention separately.
]

#block(width: 6.80in, above: 0.85em)[
  #v(6pt)
  #set enum(spacing: 4pt)
  *What does `shown` cover?* To conclude that the object meets the contract you ordered, check three things:
  + *Verification.* Each verifier reads the contract from its text. If a sound verifier accepts the supplied proof, the decoded instructions meet the contract it read under the instruction-table semantics.
  + *Binding.* Both verifiers share a Python front end. It takes only the file `ode pack` writes for the object's parts, so that a linker finds nothing else to act on. It finds the contract, decodes the instructions, binds calls and accounts for all of `.text`, including padding. Lean's proof does not cover that front end.
  + *Expectation.* Match the contract against an independent choice (`--expect-contract` or `--contract`). Also check `TARGET` and `ABI`.

  #v(3pt)
  The audit covers the relocatable `.o`. Check contract omissions, changes during linking and channels outside the modeled trace separately.
]

#pagebreak()
= Checking, Packing, and Dual Auditing

You want the exact contract you chose in §1, not just a proof of some contract. The author uses `check` and `advise` to develop the code, then `pack` to ship it with its contract and proof. You run `audit` with your ID. From the repository root, `./ode` runs `python3 lang/ode_tool.py`.

#codebox("Development, release, and dual-verifier audit commands", "python3 lang/ode_tool.py check paper/examples/all_zero_hl.ode --target arm64\npython3 lang/ode_tool.py advise --asm paper/examples/all_zero_hl.ode --target arm64 --all-archs\n\npython3 lang/ode_tool.py pack paper/examples/all_zero_hl.ode --c-abi --target arm64 \\\n  --verifier both --out /tmp/all_zero.o\n\npython3 lang/ode_tool.py audit /tmp/all_zero.o --verifier both \\\n  --expect-contract zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa", size: 8pt)

#with_note([
  *Audit mode selection:*
  1. `--expect-contract` or `--contract`: match your choice.
  2. Else `--show-contract`: review the claim. Add `--glossary` for local names.
  3. Else: check the embedded claim alone.
])[
  To catch a mistake in one verifier, `--verifier both` requires Lean and Rust to accept the same proof. A decoding error in their shared front end can affect both. Rust alone (`--verifier verify2`) needs no Lean installation. The soundness theorem covers only the Lean verifier.

  Check for match mode, your contract ID, the target and ABI you need, and coverage of all instructions.
]

#codebox("AArch64 audit — selected fields from the example above", "BINARY:            /tmp/all_zero.o\nAUDIT MODE:        match independently expected contract\nTARGET:            arm64\nABI:               AAPCS64 (arm64 C ABI)\nBLAKE3(binary):    i55jndng5tudp7wbmy6vroa7jpupmjnghrcivaeael7u3jbedzjq\nBLAKE3(contract):  zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa  (embedded .accord)\nSYMBOL:            accord_zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa\nOBLIGATIONS:       requires=0, needs=none, stack=0\nTRACE POLICY:      a0, a0.len\nCOVERAGE:          100% of .text (1 fn, 13 insns, 52/52 B; 1 export, 0 extra exec, 0 hooks, 0 undefs)\nPROOF:             1467 B in .accord.proof\nFRONT END:         ELF64 + decoder (Python)\nVERIFIERS:         odeverify (shown), verify2 (shown)\nVERDICT:           shown", size: 7.7pt)

#fullwidth[
  #block(sticky: true, below: 0.30em)[Use the outcome and exit status to decide what to check next.]
  #set text(size: 8.3pt)
  #set par(justify: false, leading: 0.48em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.48in, 1.25in, 1.93in, 2.14in),
    inset: (x: 5.0pt, y: 4.2pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Outcome*], [*Command & exit*], [*Meaning*], [*Next action*]),
    [#text(font: "Menlo", size: 7.4pt)[shown]], [`pack`, `audit`: 0\ `check`: 0 or 2], [All selected verifiers accepted the proof.], [Check the expected ID, target, ABI and full code coverage.],
    [#text(font: "Menlo", size: 7.4pt)[refused with a proof]], [`check`, `pack`, `refute`: 1], [A concrete execution contradicts the contract.], [Inspect the input and the violated clause.],
    [#text(font: "Menlo", size: 7.4pt)[no proof found]], [`check`, `pack`: 1], [The prover stopped. The code may be correct.], [At a limit read the counters. The question is a sample. For long expansions try a loop with an invariant. Otherwise inspect the named obligation.],
    [#text(font: "Menlo", size: 7.4pt)[run]], [`spec-test`, `refute`: 0], [A test, not a proof. Zero cases give no result.], [Ask for a proof before release.],
  )
]

#with_note([
  *Which line?* Count lines of `.accord.proof` from 1, including the helper header. The first command below lists groups with the most steps. The second selects one in this example.
])[
  *Exit status.* With `shown`, `check` exits 0, or 2 if a separate limit such as code size failed. A rejected file or ID ends `audit` with status 1. Invalid command options give status 2.

  #v(5pt)
  *Read one deduction.* The verifier needs bounds on the address of the load. Why is the base address of `a` (`v0`) plus the loop index (`v41`) at least zero? Ask `./ode advise` to check the certificate and display the argument.
]

#codebox("Inspect the AArch64 object and its certificate", "./ode advise /tmp/all_zero.o\n./ode advise /tmp/all_zero.o --line 15", size: 8pt)

#codebox("Reading the group at line 15 — excerpt", "   +12  .add .x13 .x0 .x8\n   To show: v0 + v41 >= 0\n   15  [0] v41 >= 0           in prefix context\n   15  [1] v0 >= 0            also an entry fact\n   15  [2] v0 + v41 <= -1     negated goal\n   15  [3] v0 + v41 >= 0      1 * [0] + 1 * [1]\n   15  [4] -1 >= 0            1 * [3] + 1 * [2]\n   Last row: contradiction.", size: 8pt)

#with_note([
  *How was it found?* Add `--show-search` to `pack` for discovery attempts, arithmetic work and trimming. The certificate contains only the proof.
])[
  `+12` is the byte offset. The left column counts proof lines; brackets number rows inside the atomic `q` record at line 15. Row `[2]` supposes the sum is negative: `v0 + v41 <= -1`. Adding `[0]` and `[1]` gives `v0 + v41 >= 0` (`[3]`). Adding `[3]` and `[2]` gives the contradiction `-1 >= 0`. The sum must be nonnegative.
]

#pagebreak()
= Structured Language, Types, and Memory Model

#fullwidth[
  #block(sticky: true, below: 0.64em)[In §1 the loop index controls a load. Its type bounds the value, the loop bounds the index and the slice grants read access. The table shows what each construct contributes. Use `ode advise SRC --asm` to see where the index lives.]
  #set text(size: 8.3pt)
  #set par(justify: false, leading: 0.48em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.32in, 2.28in, 3.20in),
    inset: (x: 5.0pt, y: 3.4pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Construct*], [*Example*], [*Effect and proof obligations*]),
    [Bindings & blocks], [`let x = e`, `var i: u64 := 0`, `{ ... }`], [`=` binds once; `:=` stores; `==` tests equality. The initializer of `let x` can refer to an outer `x`. Blocks and `drop x` release registers.],
    [Refinements & parameter modes], [`u64 in lo..hi`, `a: []T`, `a: [N]T`, `out dst: [N]T`, `mut x: T ~> U`, `r: Rec`, `old(x)`], [A parameter `u64 in 1..9` accepts 1 to 8; a result of that type promises 1 to 8. Result bounds must be constants. Fields allow only a constant upper bound. Unmarked aggregates are read-only; `out` writes disjoint memory; `mut x: T ~> U` reads a `T` and leaves a `U`.],
    [Explicit stack frames], [`frame var st: S`, `frame(x86_64) var st: S`, `var tmp: [64]u8 align(16)`], [`frame(x86_64)` selects stack storage only on x86-64. Frame buffers support alignment of 1, 2, 4, 8 or 16 bytes. For more, use a parameter and `requires aligned(p, 64)`.],
    [Exact & wrapping arithmetic], [`+`, `-`, `a * K` (constant `K`); `+%`, `-%`, `*%`, `~`], [Exact results must fit. `+%`, `-%`, `*%` and `~` wrap at their operands' width; cut `u8` and `u16` results: `u8(x +% y)`.],
    [Bitwise & shifts], [`a & b`, `a | b`, `a ^ b`, `a << k`, `a >> k`, `a >>> k`], [Use constant counts `0..=63` for `<<` and `>>`. `>>>` turns a `u32` right, by 0 to 31 bits in code; a turn left by `k` is `>>> (32 - k)`.],
    [Branchless select], [`select(cmp, t, f)`], [Both arms run before the comparison. Then `cmov` or `csel` picks one. Bind calls separately.],
    [Constant dispatch], [`case x { 0 => { ... } 1, 2 => { ... } else { ... } }`], [Distinct constant labels plus final `else { ... }` on an integer local or parameter; expands in order to `if`/`||` (no jump table).],
    [Scalar & strided memory], [`a[i]`, `a.u32(i)`, `a.u64(i)`, `dst[i] := v`, `dst.u32(i) := v`, `[N]Rec`], [Read-only `[]u8` accepts dynamic `a.len`; writable outputs take fixed `N`. `std/bytes.ode` loads 16-bit values. Arrays of records use strided byte runs.],
    [Preconditions, prefetch, streams], [`requires aligned(x, A)`, `disjoint(a, b, G)`, `prefetch_l1`/`nta`, `stream_u32x4`/`u32x16`], [`requires` accepts linear comparisons, `aligned(x, A)` ($A >= 2$ power of two), and `disjoint(a, b, G)` ($G > 0$). Prefetches are trace-checked; `vmovntdq` needs 16/64 B alignment.],
    [Runtime loops], [`for i in lo..hi [step k] invariant ...`, `while cond invariant ... decreases E`], [Counted `for` proves `lo <= hi` and `(hi - lo) % k == 0` when nonempty, auto-tracks `lo <= i <= hi` and `decreases hi - i`. Output prefixes use `invariant dst[0..i] == [...]`.],
    [Compile-time staging], [`unroll i in lo..hi { ... }`, `proto`/`mixin`/`fix`, `inline fn`], [Expansion precedes lowering. Long straight paths can reach `ODE_PROVE_MAX_FACTS` (default `1600`). The prover identifies the source line.],
    [Acyclic branch merge], [`join invariant fact1, fact2`], [Both arms must establish both facts. Retained ranges must agree and refer to values in the shared scope.],
    [Calls & tail calls], [`let r = helper(a, b)`\ `dst[i] := r`\ `return helper(a, b)`], [Bind a call before storing its result. A helper can fill `out` and return a scalar. `return helper(...)` makes a tail jump when the frame and calling convention permit it.],
  )
]

#fullwidth[
  #v(4pt)
  For a loop that writes `dst`, specify the whole result with `ensures dst == [e for i in 0..N]`. The prefix starts at byte zero of a contract output. A helper can fill a local array such as `var tmp: [4]u64 align(8)` for another call.
]

= Multi-File Namespaces (`use`) and Trace Policies

#with_note([
  *The trace* records instruction addresses and memory addresses, including prefetches. It does not model speculation, power or variable latency. Add `vartime`, `vartime fn`, or `reveal` only for intended dependencies.
])[
  To reuse a module from any location, pin its contents with `ode hash file.ode`. The example imports `std/xxh64.ode` as `xxh`. The contracts of `xxh64_mix_lane` and `xxh64_avalanche` connect the two calls to the result `h`. With no `vartime` or `reveal`, neither `seed` nor `lane` may affect the trace. For the same entry addresses, lengths and other permitted inputs, changing either number must leave the sequence of instruction and memory addresses the same.
]

#codebox("Caller importing std/xxh64.ode (a local frame, an output and a scalar result)", "use xxh = \"cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya\"\n\nrecord MixState { acc: u64, }\n\nextern \"C\" fn xxh_pack(out dst: [8]u8, seed: u64, lane: u64) -> (h: u64)\n    ensures h == xxh.xxh64_avalanche_spec(xxh.xxh64_step(seed, lane)),\n            dst == [u8((seed +% i) & 255) for i in 0..8]\n    stack(192)\n{\n    frame(x86_64) var st: MixState\n    let m = xxh.xxh64_mix_lane(seed, lane)\n    st.acc := xxh.xxh64_avalanche(m)\n    for i in 0..8\n        invariant dst[0..i] == [u8((seed +% j) & 255) for j in 0..i]\n    {\n        dst[i] := u8(seed +% i)\n    }\n    return st.acc\n}", size: 8.3pt)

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
  - Pass buffers by pointer. A slice `[]T` adds a 64-bit length. Match access rights with `const` or writable pointers.

]

#block(breakable: false)[
  A directly self-recursive `fn` declares `decreases d` (`d` must be `vartime`) and a linear (`C + D * d`) or logarithmic (`C + D * bits(d / K)`) stack bound; `return rec_all_zero(...)` lowers to `call` or `bl` followed by `ret`:
  #codebox("Recursion in the definition and in the machine function", "spec fn zero_prefix(a: []u8, d: nat) -> bool\n    requires d <= a.len\n    decreases d\n{\n    if d == 0 { true }\n    else if a[d - 1] != 0 { false }\n    else { zero_prefix(a, d - 1) }\n}\n\nextern \"C\" fn rec_all_zero(a: []vartime u8, d: vartime u64) -> vartime bool\n    requires d <= a.len, a.len <= 65536\n    ensures result == zero_prefix(a, d)\n    decreases d\n    stack(32 + 32 * d)\n{\n    if d == 0 { return true }\n    if a[d - 1] != 0 { return false }\n    return rec_all_zero(a, d - 1)\n}", size: 8.5pt)
]

#pagebreak()
= Target Blocks, Raw `asm`, Typed SIMD, and `std/`

#par(justify: false)[To mix four words in parallel, write one operation on `u32x4`. Here `+%` adds each pair of 32-bit words modulo $2^32$, and `comptime` fixes the rotation distance when the template expands. The compiler infers the width of `t` from the two operands.]

#codebox("Typed SIMD inline fn importing std/vec.ode", "use vec = \"josbuj3ycbq375ahvlrk2xriujgsphdy2bxicdk35dupip6wldla\"  // std/vec.ode\n\ninline fn mix_step(a: u32x4, b: u32x4, c: u32x4, comptime r: u64) -> u32x4 {\n    let t = a +% b\n    return vec.rotr32(b ^ t, r) +% c\n}", size: 8.7pt)

#fullwidth[
  #block(sticky: true, below: 0.30em)[The table pairs vector operations with machine instructions. When targets need different operations, give each its own block: `for x86_64 needs(avx) { ... }` and `for arm64 { ... }`. To write instructions directly, put `asm` before the opening brace.]
  #set text(size: 8.5pt)
  #set par(justify: false, leading: 0.42em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: (1.28in, 2.52in, 3.00in),
    inset: (x: 5pt, y: 2.7pt),
    stroke: (x: none, y: 0.4pt + rulecol),
    fill: (x, y) => if y == 0 { sand } else if calc.rem(y, 2) == 0 { ivory } else { white },
    table.header([*Operation*], [*Syntax*], [*Representative lowering (`x86_64` / `arm64`)*]),
    [Load / store], [`inp.u32x4(off)`, `dst.u32x4(off) := v` (also `.u32x16`)], [`vmovdqu` (128 bits) or `vmovdqu32` (512 bits); `ldr qN` or `str qN` (128 bits). Offsets count bytes.],
    [Lane arithmetic and shifts], [`a +% b`, `a ^ b`; on `u32x4` also `a << k`, `a >> k`], [For example, addition uses `vpaddd` or `add.4s`; left shift uses `vpslld` or `shl`.],
    [Indexed add (`u32x16`)], [`vpaddd(a, inp.u32x16(i + k))`], [One `vpaddd` adds from memory. `a` and `i` occupy registers; `k` is a constant byte offset.],
    [Shuffles], [`shuf32`, `ext4`, `uzp1_32`, `uzp2_32`], [Examples: `vpshufd` on x86-64; `ext` or `uzp1` on AArch64.],
    [Byte shuffle (x86-64)], [`pshufb(data, selectors)` on `u32x4`], [One `vpshufb`. The proof follows constant selectors rotating each word by the same byte count.],
    [SHA-256 (`arm64`)], [`x := sha256h(x, y, wk)`, `sha256h2`, `sha256su0`, `sha256su1` (`needs(sha2)`)], [One instruction each (`x` first; copy `abcd` before `sha256h` for `sha256h2`); x86-64 `sha256rnds2` is raw `asm` (`needs(sha)`).],
  )
]

#v(3pt)
`u32x4` uses `v0..7, v16..29` on Arm or `xmm1..14` on x86-64. With `needs(avx512)`, `u32x16` can use all 32 `zmm` registers. A temporary needs a free register only at its own statement. Each `xmm` overlaps the corresponding `zmm`. Ode emits `vzeroupper` on exit from code that uses `zmm`.

#v(3pt)
Modules in `std/` are ordinary Ode source. See `docs/QUICKSTART.md` for their digests. To send a binary, use `ode pack`. The recipient checks the contract (`.accord`) and proof (`.accord.proof`) in that same object.

= Optional Performance Advice and Release Checklist

Which variant should you measure? `ode advise SRC --asm --target T --all-archs` shows registers, instructions and static estimates. Use `--arch NAME --trace` to simulate one call including helpers. `ode compare A B` compares sources. Exceeding `--max-bytes`, `--max-frame-bytes` or `--max-loop-cycles` gives exit 2 for `advise`, `check` or `compare`. Estimates affect neither the code nor `ode audit`.

#block(width: 6.80in, breakable: false, fill: ivory, stroke: (left: 1.6pt + charcoal), inset: (left: 10pt, right: 10pt, top: 5.5pt, bottom: 5.5pt), above: 0.50em, below: 0.50em)[
  #text(font: "Palatino", size: 8.0pt, fill: charcoal, weight: "bold", tracking: 0.08em)[RELEASE AND AUDIT CHECKLIST]
  #v(2pt)
  #set text(size: 9.0pt)
  #set par(justify: false, leading: 0.54em, spacing: 0.50em)
  #set enum(spacing: 5pt)
  + *Contract:* Check the argument and result types, definedness and termination of each reachable `spec fn`. Check caller duties (`requires`, bounds, alignment, disjointness), trace permissions (`vartime`, `reveal`) and concrete vectors with `ode spec-test` (`run`).
  + *Pack with dual verification:* Run `ode pack SRC --c-abi --target T --verifier both --out OBJ` (adding `--store DIR` for custom `use` stores) and confirm `VERDICT: shown`.
  + *Audit the object:* Run `ode audit OBJ --verifier both --expect-contract EXPECTED_ID` with the ID of a contract you reviewed independently. Confirm full coverage and `shown` for that contract. Match the target and calling convention to your caller.
  + *Check the link:* Check placement, relocations, entry point and page permissions separately.
]

#block(width: 6.80in, above: 0.45em)[
  #line(length: 100%, stroke: 0.45pt + rulecol)
  #v(3pt)
  #set par(justify: false, leading: 0.48em)
  #set text(size: 8.2pt, fill: slate)
  *Further reading:* `paper/ODE.pdf` (Language Report), `docs/QUICKSTART.md` (practitioner edition), `docs/ODE-FOR-AUDITORS.md` (auditor's guide), and `CATALOG.md` (targets and evidence).
]
