// The Ode Language Report, Revision 22 (December 2026).
//
// Code examples are read from tested repository files, repository counts from paper/facts.json
// and paper/measured.json, and audit transcripts recorded from `ode audit`.
// Build (from the repository root):
//   pypy3 paper/render-paper.py

#let rev      = 22
#let ink      = rgb("#1C1E21")
#let charcoal = rgb("#2E343D")
#let slate    = rgb("#5B6470")
#let muted    = rgb("#7D8590")
#let rulecol  = rgb("#CFC9BC")
#let accent   = rgb("#9E2A2B")
#let ivory    = rgb("#F7F5F0")
#let sand     = rgb("#EEEBE2")

#let F = json("facts.json")
#let M = json("measured.json")

#let commas(x) = {
  let s = str(x)
  let n = s.len()
  let out = ""
  for (i, c) in s.clusters().enumerate() {
    if i > 0 and calc.rem(n - i, 3) == 0 { out += "," }
    out += c
  }
  out
}

// --- Excerpts read from tested repository files ---

#let excerpt(path, start, stop) = {
  let s = read(path)
  let rest = s.slice(s.position(start))
  rest.slice(0, rest.position(stop) + stop.len())
}
#let dedent4(s) = s.split("\n").map(l => if l.starts-with("    ") { l.slice(4) } else { l }).join("\n")

#let az = read("examples/all_zero.ode")
#let az_contract = az.slice(0, az.position("\n{\n")).trim(at: end)
#let az_x86 = dedent4(az.slice(az.position("    for x86_64 asm {"), az.position("    for arm64 asm {")).trim(at: end))
#let az_arm = dedent4(az.slice(az.position("    for arm64 asm {")).trim(at: end).slice(0, -2).trim(at: end))

#let quad = read("examples/quad.ode")
#let quad_from_step = quad.slice(quad.position("fn step("))
#let step_x86 = quad_from_step.slice(0, quad_from_step.position("    for arm64 asm calling {")).trim(at: end) + "\n    // ... for arm64 asm calling { ... }\n}"
#let quad_x86 = quad.slice(quad.position("fn quad("), quad.position("    for arm64 asm stack 16 {")).trim(at: end) + "\n    // ... for arm64 asm stack 16 { ... }\n}"

#let pad_contract = excerpt("/proof-core/examples/arm64/pad_arm64.spec", "contract b3l_pad_arm64(", "\n}")
#let equal_ct_contract = excerpt("/proof-core/test_trace_proposal.py", "contract t_equal_ct(", "\n}")

// --- Page: asymmetric grid on US Letter ---
//   main column 4.50in, gutter 0.35in, margin notes 1.95in, full span 6.80in

#set page(
  width: 8.5in,
  height: 11in,
  margin: (top: 0.68in, bottom: 0.66in, left: 0.85in, right: 3.15in),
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
        [Ode]
      }
      block(width: 6.80in, below: 0pt)[
        #set text(font: "Palatino", size: 7.9pt, fill: slate, tracking: 0.06em)
        #grid(
          columns: (1fr, auto),
          [#upper[Ode · Language Report]],
          [#emph(title)],
        )
        #v(3pt)
        #line(length: 100%, stroke: 0.45pt + rulecol)
      ]
    }
  },
  footer: context {
    if counter(page).get().first() > 1 {
      block(width: 6.80in)[
        #line(length: 100%, stroke: 0.4pt + rulecol)
        #v(4pt)
        #set text(font: "Palatino", size: 8.1pt, fill: slate)
        #grid(
          columns: (1fr, auto),
          [#text(size: 7.6pt, fill: muted)[Object-code Direct Evidence · Revision #rev]],
          [#counter(page).display()],
        )
      ]
    }
  },
)

#set text(font: "Palatino", size: 9.6pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.80em, first-line-indent: 0pt)
#set heading(numbering: "1.1")

#show heading.where(level: 1): it => {
  block(breakable: false, sticky: true, above: 1.45em, below: 0.66em, width: 6.80in)[
    #set par(justify: false)
    #if it.numbering != none [
      #text(fill: accent, size: 11.6pt, weight: "bold")[§ #counter(heading).display()]
      #h(0.45em)
    ]
    #text(fill: ink, size: 12.4pt, weight: "bold")[#it.body]
    #block(above: 4pt, below: 0pt, line(length: 100%, stroke: 0.55pt + rulecol))
  ]
}

#show heading.where(level: 2): it => {
  block(breakable: false, sticky: true, above: 1.15em, below: 0.52em)[
    #set par(justify: false)
    #if it.numbering != none [
      #text(fill: accent, size: 9.6pt, weight: "semibold")[#counter(heading).display()]
      #h(0.42em)
    ]
    #text(fill: ink, size: 10.1pt, weight: "bold")[#it.body]
  ]
}

#show raw.where(block: false): it => box(text(font: "Menlo", size: 0.88em, fill: charcoal)[#it.text])
#show raw.where(block: true): set text(font: "Menlo", size: 7.6pt, fill: ink)

// --- Building blocks ---

#let figs = counter("figures")
#let tabs = counter("tables")

#let fullwidth(body) = block(width: 6.80in, breakable: false, above: 0.80em, below: 0.85em)[#body]

#let with_note(note, above: 0.72em, body) = block(width: 6.80in, breakable: false, above: above, below: 0.72em)[
  #grid(
    columns: (4.50in, 0.35in, 1.95in),
    align: (top, top, top),
    [#body],
    [],
    [
      #set par(justify: false, leading: 0.51em, spacing: 0.40em)
      #set text(font: "Palatino", size: 7.8pt, fill: slate)
      #note
    ],
  )
]

#let with_rubric(title, note, above: 0.72em, body) = with_note(
  [
    #text(fill: accent, weight: "bold", size: 7.3pt, tracking: 0.07em)[#upper(title)]
    #v(2pt)
    #note
  ],
  above: above,
  body,
)

#let listing(label: none, strong: false, width: 100%, size: 7.6pt, breakable: false, body) = block(
  width: width,
  breakable: breakable,
  fill: if strong { sand } else { ivory },
  stroke: (left: 1.4pt + (if strong { charcoal } else { slate })),
  inset: (left: 10pt, right: 8pt, top: 6pt, bottom: 6pt),
  above: 0.50em,
  below: 0.65em,
)[
  #if label != none [
    #text(font: "Palatino", size: 7.3pt, fill: if strong { ink } else { slate }, weight: "bold", tracking: 0.07em)[#upper(label)]
    #v(2pt)
  ]
  #set par(justify: false, leading: 0.46em)
  #show raw.where(block: true): set text(size: size)
  #body
]

#let caption(kind, num, title, body) = block(width: 6.30in)[
  #set par(justify: false, leading: 0.50em)
  #text(size: 8.2pt, fill: accent, weight: "bold")[#kind #num.]
  #h(0.35em)
  #text(size: 8.2pt, fill: ink, weight: "bold")[#title.]
  #if body != [] [
    #h(0.25em)
    #text(size: 8.1pt, fill: charcoal)[#body]
  ]
]

#let fig(num, img_path, title, body, img_width: 6.80in) = fullwidth[
  #figs.step()
  #align(center)[#image(img_path, width: img_width)]
  #v(4pt)
  #caption("Figure", num, title, body)
]

#let booktable(num, title, columns: auto, align: left, size: 8.1pt, y_inset: 4.2pt, header, ..rows) = block(width: 6.80in, breakable: true, above: 0.95em, below: 0.90em)[
  #tabs.step()
  #block(sticky: true, below: 5pt)[#caption("Table", num, title, [])]
  #set text(size: size)
  #set par(justify: false, leading: 0.47em)
  #show table.cell: set block(breakable: false)
  #table(
    columns: columns,
    align: align,
    stroke: (x, y) => (
      top: if y == 0 { 0.9pt + ink } else if y == 1 { 0.55pt + slate } else { none },
      bottom: 0.4pt + rulecol.transparentize(40%),
      left: none,
      right: none,
    ),
    inset: (x: 5.5pt, y: y_inset),
    table.header(..header.map(h => text(weight: "bold", size: 8.0pt, fill: ink)[#h])),
    ..rows,
  )
]

// ============================================================================
// Title & Scope
// ============================================================================

#block(width: 6.80in)[
  #text(size: 8.0pt, fill: accent, weight: "bold", tracking: 0.14em)[LANGUAGE REPORT · REVISION #rev]
  #v(4pt)
  #text(size: 22pt, weight: "bold", fill: ink)[Ode]
  #v(2pt)
  #text(size: 11.8pt, style: "italic", fill: slate)[Native Machine Code Checked Against a Canonical Contract]
  #v(7pt)
  #line(length: 100%, stroke: 0.9pt + ink)
  #v(5pt)
  #grid(
    columns: (1fr, auto),
    [#text(size: 8.4pt, style: "italic", fill: slate)[Object-code Direct Evidence — exact instructions, separate proof files, independent audit.]],
    [#text(size: 8.2pt, fill: slate)[December 2026]],
  )
]

#v(0.32em)

Suppose you need a fast cryptographic hash, parser, or memory routine compiled to native x86-64 or AArch64 machine code. You did not write it, and you do not wish to read three thousand lines of assembly or rely on an optimizing compiler. Test vectors confirm the binary on chosen inputs; they tell you nothing about the next input, reads past a buffer end, or branches depending on key bytes.

Ode separates what a routine _promises_ from how it is _built_. The promise is a short mathematical _contract_, embedded in the `.ode.ocl` section of the compiled ELF64 object file (`.o`) and identified by the 52-character BLAKE3-256 digest of its canonical text. The maker (_Alice_) delivers two files: the `.o` object file and a separate `.proof` file. The auditor (_Bob_) runs `ode audit`—in one of three explicit modes: matching an independently obtained expected contract identifier (`--expect-contract`), reviewing the embedded contract text (`--show-contract`), or validating embedded self-consistency (section 6).

#block(width: 6.80in)[
*Exact scope of `shown` (three-step assurance chain and object-file boundary).* Concluding that a delivered relocatable object `.o` meets an ordered specification rests on three distinct premises: (1) *verifier soundness*—if a sound verifier accepts a decoded `.statement` and `.proof` (`shown`), then those decoded instructions satisfy the statement's contract on the instruction-table semantics (soundness is _accepted implies conforming_, not _conforming implies accepted_); (2) *front-end binding & decoding fidelity (relied on, not Lean-proved)*—Bob's shared Python front end (`ode audit`) enforces the accepted ELF64 subset and `.text` coverage, resolves the active canonical contract `C` (embedded `.ode.ocl` and/or `--contract FILE`, requiring `ode_<BLAKE3(C)>` whenever `.ode.ocl` is embedded), rejects unsupported symbol bindings and `SHN_UNDEF` symbols beyond index 0, identifies the sole defined non-local `STT_FUNC` symbol (`STB_GLOBAL` or `STB_WEAK`; `ode pack` emits `STB_GLOBAL`) and its `.text` span, translates `C` into the exported entry's contract in `.statement`, binds every local helper span and relocated intra-bundle call target to its proved local contract, and accounts for every `.text` byte from section offset `0` to end via verified spans (allowing instruction-aligned shared-tail secondary entries) decoded via `core/x86.tab` / `arm64/arm64.tab` plus validated NOP padding; and (3) *release expectation*—only match mode (`--expect-contract` / `--contract`) binds `C` to Bob's independently ordered contract, alongside confirming `TARGET` and `ABI`. `ode audit`'s guarantee *ends at the relocatable `.o` object*: moving from an audited `.o` to a deployed executable requires an additional *linker/loader deployment premise* (not checked by `ode audit`—faithful mapped spans, applying exactly the audited relocations targeting `.text` with direct in-range resolution and no PLT stubs/veneers, symbol resolution, entry identity, and W^X permissions). `shown` never rules out omissions in the contract itself, unintended wraparound on explicitly wrapping operations (`+%`/`-%` mod $2^64$ for scalars; `+%` mod $2^32$ per vector lane), post-link edits, or microarchitectural channels outside the architectural trace.
]

#fig(
  1,
  "figures/fig1-boundary.svg",
  "What crosses from Alice to Bob, and Bob's reliance set (split after decoding)",
  [Alice delivers only `.o` and `.proof`; her compiler, assembler, and prover stay outside Bob's reliance set. Bob supplies his own expected contract ID in match mode to the shared Python front end (`ode audit`), which decodes `.text` into `.statement` before splitting to Lean 4 `odeverify`, standalone Rust `ode-verify2`, or both.],
  img_width: 4.55in,
)

// ============================================================================
// 1. Design principles
// ============================================================================

#pagebreak()

= Design Principles

Sections 1–3 set out the design principles, numeric domains, canonical-text identifiers, memory/stack accounting, and trace policies; sections 4–5 cover writing code, modules, and calling rules; sections 6–8 present auditing, feasibility evaluation, and Bob's reliance set; Appendices A–B provide the CLI reference and closed dialect-labeled grammar. Four engineering decisions govern Ode's design.

#with_rubric(
  "Reliance sets",
  [A _reliance set_ is the set of components one party depends on for one conclusion (Miller, 2006). Bob's reliance set for `shown` is drawn in Figure 1 and inventoried in section 8.],
)[
  *1. Keep what Bob relies on small.*
  Ode separates _finding_ a proof (the prover, on Alice's side) from _checking_ a proof (the verifier, on Bob's side). Proof search, linear-inequality elimination, speed advice, and source lowering stay on Alice's side; Bob runs the ELF-to-statement reader and one or both verifiers on the compiled object bytes and proof certificate.
]

*2. Keep lowering deterministic and inspectable.*
Optimizing compilers insert hidden stack spills and reorder instructions in ways that defeat both hand-tuned performance and side-channel inspection. High-Level Ode lowers deterministically in written statement order with zero hidden register spills; every multi-instruction lowering (such as `select` expanding to `cmp` plus `cmov*`/`csel`, or `vzeroupper` on x86-64 AVX exit) is explicit and fixed. When live values exceed available registers, the compiler refuses and prints a concrete stack plan rather than spilling silently.

*3. A contract is a closed caller–callee boundary.*
A contract separates *caller duties* (`requires`, `needs`, `stack`, valid disjoint memory regions, C ABI at exported entry) from *callee guarantees* (`returns`, `ensures`, `writes`, termination via `decreases`, `trace depends on`, restored callee-saved state). All explicit clauses and inferred resource bounds enter canonical `.ocl`.

*4. Two instruction sets under one verification model.*
Ode targets x86-64 and AArch64 under one contract model and two independent verifier implementations. Because canonical `.ocl` strips private register assignments, x86-64 and AArch64 implementations with *identical canonical contracts* (same definitions, signatures, preconditions, postconditions, trace policy, `needs`, and `stack`, as in `all_zero`) produce identical canonical bytes and therefore the exact same 52-character BLAKE3-256 identifier. Whenever two targets differ in an emitted clause, signature, or reachable definition (`stack 8` vs `stack 16`, `needs avx`, or different alignment), their canonical bytes—and, subject to BLAKE3 collision resistance, their identifiers—differ (section 2.2); target ISA, ABI, and deployment checks remain independent of the ID.

// ============================================================================
// 2. Specifications, numeric domains, and canonical contracts
// ============================================================================

= Specifications, Value Domains, and Canonical Contracts

To audit a binary without reading its instructions, Bob needs a mathematical specification distinct from fixed-width machine operations. Ode separates pure mathematical values in `def` equations from fixed-width machine carriers in code, and defines the exact injection between them.

#block(breakable: false)[
  Consider `all_zero`: given `a` (`n` readable bytes) and `n` (`u64`), it returns `1` if every byte is zero (`[0, 0]` → `1`; `[0, 7]` → `0`; `[]` → `1`), and may stop early on the first nonzero byte.
  #listing(label: "Authored .ode — paper/examples/all_zero.ode (specification and contract)")[#raw(az_contract, block: true)]
]

The two `def` blocks are pure mathematics. For `0 <= at <= len(a)`—established from the entry call `zero_from(a, 0)` because `at` advances by `1` only while `at < len(a)`—`zero_from(a, at)` returns `1` when all remaining bytes are zero and `0` otherwise, decreasing `len(a) - at` on each step. The `fn` block binds that specification to machine code: `a: n bytes` names `n` readable bytes, `n: number` (legacy synonym for `u64`) injects an unsigned 64-bit register value (`0 <= n < 2^64`) into exact naturals, `trace depends on a, n` permits early exit on any byte of `a`, and `stack 0` promises zero local stack frame beyond the caller's return slot.

== Value Domains, Machine Types, and Operator Semantics

Table 1 separates mathematical specification carriers (`def`) from machine-code value types (`fn`) and states the domain, arithmetic, and evaluation rules for each.

#booktable(
  1, "Value domains, machine carriers, and operator rules",
  columns: (1.02in, 1.38in, 2.15in, 2.25in),
  size: 7.9pt,
  ([Carrier / type], [Domain & injection], [Operators & definedness], [Code lowering & proof notes]),
  [`nat` (spec `number`)], [Exact non-negative integers ($0, 1, 2, ...$)], [`+`, `*` exact; `a - b` defined only for `a >= b`; `/` and `%` require divisor $> 0$; exact bitwise `&`, `|`, `^`.], [Not a runtime storage type; machine `u64`/`u32`/`u8` inject into `nat` with their width bounds.],
  [`byte` (spec)], [Exact integers $0..255$], [Indexing `a[i]` (for `0 <= i < len(a)`) yields a `byte`.], [Matches machine `u8` (`0 <= x <= 255`) loaded from `a[i]`.],
  [`word` / `counter` (spec)], [Modular 32-bit ($Z / 2^32$) / 64-bit ($Z / 2^64$)], [`+` wraps modulo $2^32$ (`word`) or $2^64$ (`counter`); `word` supports `&`, `|`, `^`, right-rotate `x >>> k`; `lo(c)`, `hi(c)` split `counter`.], [Explicit modular carriers—never silently confused with unbounded `nat` or machine `u32`/`u64`.],
  [`list`, `bytes`, `record` (spec)], [Finite 0-indexed sequences; `bytes` = `list` of `byte`; named fields + `layout`], [`len(xs)`, `xs[i]`, half-open `xs[a..b]` ($a <= i < b$), `xs ++ ys`, `[e for i in a..b]`, `words(bs)`, `bytes_of(ws)`, `{f: e}`, `r.f`.], [In contracts, a region name `a` denotes its entry byte contents in `requires`/`returns`/`ensures` RHS and its address in `aligned`/`disjoint`.],
  [`u64`, `u32`, `u8` (code)], [`u64` (`number` legacy param alias): $[0, 2^64)$; `u32`: $[0, 2^32)$; `u8`: $[0, 255]$], [Straight-line ops run on 64-bit registers: exact `+`, `-`, `* K` (const `K`) prove no 64-bit overflow; `+%`, `-%` wrap mod $2^64$; `&`, `|`, `^`, const `<< k`/`>> k` ($0 <= k < 64$).], [Permitted as params, returns, `let`/`var`, and `stack var`. Narrow `u32`/`u8` locals emit automatic range invariants (`0 <= x <= 2^w - 1`) at loops/joins and checks at calls/returns (refusing e.g. `b: u8 := 255; b += 1` at any loop, join, or `-> u8` return).],
  [`u32x4`, `u32x16` (code)], [4 or 16 lanes of 32-bit unsigned `word`], [Per-lane modular `+%` (also `+` alias; prefer `+%`), `^`, `&`, `|`, const `<< k`/`>> k` ($0 <= k < 32$), shuffles and crypto intrinsics.], [`u32x4` on `xmm`/`v` and `stack var`; `u32x16` on x86-64 `zmm` (not `stack var`; use `buf align 64`). Live vector registers survive `join` and loops via `keep_vec`.],
  [`select(cmp, t, f)` (code)], [Branchless scalar selection (`cmp` is one comparison)], [*Eager evaluation:* both `t` and `f` evaluate before selection—both arms must meet their ordinary obligations (permitted in-bounds accesses, valid shift counts, callee preconditions, exact arithmetic bounds, and trace policy; register-only values kept out of the trace may be computed and selected freely).], [Lowers to `cmp` + `cmov*` (`x86_64`) or `csel` (`arm64`). Intended for branchless selection between values kept out of the trace.],
)

*Spec typing, definedness, and operator precedence.* Specification `def` parameters are dynamically typed over `nat`, `byte`, `word`, `counter`, lists, and records; `a / b` is floor division and `a % b` is its non-negative remainder (both requiring `b > 0`), `a - b` on `nat` requires `a >= b`, and `a[i]` requires `0 <= i < len(a)`. Mathematically, a contract's reachable `def` equations must be well-defined and terminating on admissible contract inputs; the Lean machine-semantics evaluator (`Value.lean`) models pure `def` evaluation with structural/fuel termination (hitting the fuel cap during proof checking refuses the proof rather than accepting an undefined evaluation). Precedence (high to low, left-associative within binary levels; chained comparisons such as `a < b < c` are rejected and must be written `a < b && b < c`): *code value `expr`* — call/index, `* << >>`, `+ - +% -%`, `&`, `^`, `|`; *code predicate `cond`* — relational comparisons (`== != < <= > >=`, non-associative), prefix `!`, `&&`, `||`; *spec value `sexpr`* — call/index, `>>> >>`, `* / %`, `+ -`, `&`, `^`, `|`, `++`; *spec predicate `scond`* — relational comparisons (`== != < <= > >=`, non-associative), prefix `!`, `&&`, `||`. Four punctuation roles remain distinct: `==` tests equality, `:=` initializes/assigns/stores, `+=`/`+%=`/... update in place, and `=` binds pure definitions, aliases, or postcondition equations.

== Canonical-Text Contract Identifiers

Author-chosen names and comments can mislead an auditor past a missing condition. `ode canon` produces a canonical `.ocl` text stripped of comments, unreachable definitions, hardware register clauses, and author names (numbering contract arguments `a0, a1, ...` in signature order, and numbering reachable definitions `f0, f1, ...` and their local parameters `p0, p1, ...` in deterministic first-mention traversal order).

#fig(
  2,
  "figures/fig2-canon.svg",
  "From authored .ode contract to canonical .ocl text and BLAKE3-256 identifier",
  [Left: authored contract from `all_zero.ode`. Center: canonical `.ocl` emitted by `ode canon`. Right: 52-character lowercase unpadded RFC 4648 base-32 BLAKE3-256 digest (`a–z`, `2–7`) and optional display glossary.],
)

The 52-character BLAKE3-256 digest (O'Connor et al., 2020) is a *canonical-text identifier*, not a semantic-equivalence decision procedure: consistently renaming definitions (`C0..`, `L0..`, `S0..`, `f0..`), parameters (`a0..`, `p0..`), or splitting identical definitions across `use` modules yields identical canonical `.ocl` bytes and therefore the same digest, whereas distinct canonical `.ocl` bytes yield distinct digests subject to BLAKE3 collision resistance. Record and `layout` field names are retained verbatim as semantic labels in canonical `.ocl` (renaming a field changes the canonical bytes). By contrast, `ode hash <file.ode>` hashes the raw bytes of a module source file (including comments) for content-addressed `use` imports. Table 2 specifies field by field what enters `.ode.ocl` and its identifier versus what is stripped.

#booktable(
  2, "Field-by-field canonicalization: what enters .ode.ocl and the 52-char BLAKE3 identifier",
  columns: (1.55in, 1.05in, 4.20in),
  size: 8.0pt,
  ([Contract / source item], [Enters ID?], [Effect on canonical `.ocl` and caller contract]),
  [Reachable `def` / `sequence` / `layout`], [*Yes*], [Inlined across `use` imports, stripped of comments, alpha-renamed (`f0`, `p0`, ...); unreachable defs dropped.],
  [Parameters & region lengths], [*Yes*], [Typed slots `a0: a1 bytes`, `a1: number`, etc. (`u8`/`u32` parameter bounds included).],
  [`requires` (shared & target)], [*Yes*], [Every precondition—including target-block `requires aligned(...)` or `disjoint(...)`—is hashed into `.ode.ocl`.],
  [`returns` / `below` / `ensures` / `writes`], [*Yes*], [Postconditions, return bounds, and writable output declarations enter the canonical contract.],
  [`trace depends on` / `result depends on`], [*Yes*], [Exact trace and result disclosure policy enters `.ode.ocl`.],
  [`decreases`, `needs`, `stack` (shared & target)], [*Yes*], [Required CPU extensions (`needs`) and stack bound (`stack`, explicit or compiler-inferred) are caller duties; `decreases` records the recursive termination measure. Note: implementation changes that alter inferred `stack` or `needs` change `.ode.ocl` and its ID.],
  [Author names & comments], [No], [Stripped; optional display glossaries map `f0`/`a0` back to names without affecting the hash.],
  [`calling { ... }` & `stack(arch)` params], [No], [Private register assignments and parameter/local stack placement are implementation details, not caller-visible math.],
  [`for <arch>` body, `stack var`, `buf`, `budget`], [No], [Implementation instructions, internal stack slots, and static speed budgets never enter `.ode.ocl` directly (only inferred `stack`/`needs` obligations do).],
)

#block(width: 4.50in, breakable: false)[
  #set par(justify: false)
  *Canonical serializer (`lang/ode_canon.py`):*\
  BLAKE3 `rnze5cpy223udtxjotx257fhg27d4l5arqjwykid6xw7vafaetda`
]
That immutable reference serializer is normative for exact byte layout; Appendix B Dialect 3 gives a structural superset grammar, not a standalone canonical-byte recognizer. Canonical validation proceeds in three steps: (1) parse the `.ode.ocl` text, (2) verify well-formedness and byte-for-byte equality against `ode_canon.py`'s canonical emission (UTF-8, LF `\n`, single trailing `\n`, 4-space indentation, `\n\n` between blocks, zero comments, decimal integer literals), and (3) hash those original equal bytes verbatim (never silently re-normalizing). Parameters number `a0, a1, ...` in signature order (`contract ()` for zero parameters); narrow scalars desugar to `aK: number` plus `requires 0 <= aK` and `requires aK <= 255` (`u8`) or `4294967295` (`u32`), and `-> u8`/`-> u32` attach `below 256`/`below 4294967296` to `returns`. Reachable definitions (`C0..`, `L0..`, `S0..`, `f0..`) are numbered in first-mention traversal order and emitted in *dependency-first order* (so Figure 2 prints `f1` before `f0`). Contract clauses emit in 10 fixed slots: (1) sorted `requires aligned`/`disjoint`, (2) sorted `requires`, (3) sorted `writes`, (4) `returns [below]`, (5) sorted `ensures`, (6) `trace depends on` (omitted if `nothing`), (7) `result depends on`, (8) sorted `needs`, (9) `decreases`, (10) `stack`.

#booktable(
  3, "Canonicalization vectors (literal UTF-8 .ocl with single trailing LF for id_u8 & magic; comparative IDs for all_zero & quad)",
  columns: (1.50in, 2.60in, 2.70in),
  size: 7.45pt,
  ([Source / target], [Literal `.ocl` (+ trailing LF) or summary], [Exact 52-char BLAKE3-256 ID]),
  [`all_zero` (`x86_64` & `arm64`)], [Complete literal `.ocl` in Figure 2 (`stack 0`, shared across both targets).], [`jbqyjqpese4s4cq35qxlhaevjvzuaqznquqw6mtlaqleluc25ika`],
  [`def id8(x){x}` + `fn id_u8(x: u8)->u8 returns id8(x)` (134 B incl. LF)], [#raw(block: true, "def f0(p0) {\n    p0\n}\n\ncontract (a0: number) {\n    requires 0 <= a0\n    requires a0 <= 255\n    returns f0(a0) below 256\n    stack 0\n}")], [`eu37j4owecnxqbdk53wbwvml3bwvddfiwm3rccrgp6zmfqevlxza`],
  [`fn magic()->u64 returns 42` (43 B incl. LF)], [#raw(block: true, "contract () {\n    returns 42\n    stack 0\n}")], [`73iz67av6xrylwbz34p4it7wtxihklm3s2vl7ve6fr5bqjfqumoq`],
  [`quad` (`quad.ode`, `x86_64`)], [Comparative ID summary: `requires a0 < 100000`, `requires a1 < 100000`, `stack 8`.], [#raw(F.quad.x86_64_id)],
  [`quad` (`quad.ode`, `arm64`)], [Comparative ID summary: `requires a0 < 100000`, `requires a1 < 100000`, `stack 16`.], [#raw(F.quad.arm64_id)],
)

// ============================================================================
// 3. Memory, Stack, and Trace Semantics
// ============================================================================

= Memory Permissions, Stack Accounting, and Trace Policies

#block(breakable: false)[
For a valid entry state as defined in §§3.2 and 5 (satisfying `Loaded pieces`, `c.clear`, ABI entry register/alignment predicates, and OS-enabled vector state for any declared `needs`), a verified contract establishes an if–then guarantee: *if* the caller satisfies every `requires` clause, passes valid memory regions matching the permission and disjointness rules below, provides at least the declared `stack` bytes, and executes on a processor supporting every declared `needs` extension, *then* the function terminates, satisfies every `returns`/`ensures` postcondition, writes only to permitted outputs and its stack frame, restores callee-saved registers and the stack pointer, and exhibits an architectural trace permitted by `trace depends on`.
]

== Memory Permissions, Aliasing, and Stack Accounting

A machine pointer carries no length and no ownership. Contracts pair every pointer parameter with either a byte length (`n bytes` or fixed `N bytes`) or a 4-byte-aligned 32-bit word count (`N u32`, occupying `4 * N` bytes with direct word specs `a[0..N]`). Below is an *internal `.spec` excerpt* (from `proof-core/examples/arm64/pad_arm64.spec`, illustrating the verifier's internal contract form for a 64-byte BLAKE3 padding helper):

#listing(label: "Internal .spec excerpt — proof-core/examples/arm64/pad_arm64.spec")[#raw(pad_contract, block: true)]

Table 4 defines region permission modes purely from the contract text, implicit versus explicit disjointness, little-endian access widths, and stack-budget equations.

#booktable(
  4, "Memory permission modes, aliasing, access widths, and stack-budget equations",
  columns: (1.42in, 5.38in),
  size: 7.9pt,
  ([Rule category], [Exact specification (marking verifier rule vs. prover/hardware restriction)]),
  [*Region permission modes* (determined from contract alone)], [An occurrence of region `p` reads *entry contents* when `p` is evaluated as a byte sequence in `requires` (outside address-only predicates `aligned`/`disjoint`), `returns`, `ensures` RHS, `trace depends on`, or `result depends on`. *Read-only:* `p` never appears as an `ensures p ... =` target or in `writes p`; readable on `[p, p + len)` (empty if `len == 0`), may alias other read-only regions. *Write-only:* target of `ensures`/`writes` whose entry contents are never read; uninitialized bytes cannot be read (`writes p` permits arbitrary writes; `ensures p = E` fixes final contents). *Read/write (`in-out`):* both reads entry contents and is named in `ensures`/`writes`; entry words are readable until overwritten, then verified `wroteW` words are readable; sub-slice lending (Figure 3) preserves all bytes outside `[base + lo, base + hi)`.],
  [*Disjointness & valid address bounds* (`Contract.pre`)], [*Implicit entry validity:* every region lies below $2^64$ (`base + len <= 2^64`) and is disjoint from `[rsp - stack, rsp + ret_slot)`; every writable (`out`/`in-out`) region is pairwise disjoint from every other region, every other writable region, `.text`, and `.rodata`. *Explicit `requires disjoint(a, b, G)`* ($G > 0$, typically 1, 64, 128, or 4096) adds granule separation: `(a + i) / G != (b + j) / G` for all valid `i, j`.],
  [*Access widths & byte order*], [All multibyte loads/stores (`.u32`, `.u64`, `.u32x4`, `.u32x16`) are *little-endian*; width $w in \{1, 4, 8, 16, 64\}$ at offset `i` requires `0 <= i` and `i + w <= len` (16-bit helpers live in `std/bytes.ode`). *Hardware:* `vmovntdq` requires verified 16 B/64 B alignment; `vmovdqu`/`ldr q` are unaligned. *Region types:* byte runs (`a: n bytes` and fixed `a: N bytes`) support scalar `a[i]` and unaligned `.u32`/`.u64` reads at any proved `i` (and `len(a) == N` for fixed byte runs), while fixed word runs (`a: K u32`) carry automatic 4-byte alignment (`align a 4`), direct word specifications `a[0..K]`, and constant 4-aligned word/vector loads (`unroll` folds indices).],
  [*Stack-capacity equations* (`stack E`) & `.rodata`], [Counts byte capacity below this function's entry `rsp`/`sp` (excluding the incoming x86-64 return slot; each outgoing ordinary x86-64 call charges `ret_slot = 8`, whereas on AArch64 `ret_slot = 0`). Stack *alignment* is a separate per-edge congruence rule (section 5, Table 6). Four capacity equations:\
  • *Leaf:* `local_frame <= E`\
  • *Ordinary call:* `local_frame + ret_slot + callee_stack <= E`\
  • *Tail call (`jmp`/`b`):* `local_frame == 0` at jump and `callee_stack <= E`\
  • *Direct self-recursion (`decreases d`):* `E` is `C + D * d` or `C + D * bits(d / K)` (`K > 0`, `bits(0) = 0`, `bits(n) = floor(log2(n)) + 1` for `n > 0`) and `local_frame + ret_slot + stack(d_next) <= stack(d)` at every recursive call.\
  Read-only `.rodata` (`Loaded pieces`) is readable and disjoint from all writable frames/outputs.],
)

#fig(
  3,
  "figures/fig3-memory.svg",
  "A caller lends a sub-slice of a record",
  [The caller holds pairwise-disjoint pieces and lends `input` read-only as `src` and `[32, 96)` of `nd` as writable `block`. Every byte of `nd` outside `[32, 96)` is preserved across the call.],
)

== Trace Equivalence Theorem vs. Sufficient Checking Rule

Ode models the architectural _trace_ of a run: the exact sequence of instruction addresses executed and memory addresses accessed (including software prefetch addresses via `touch(...)`) as defined by the instruction tables.

#with_rubric(
  "Model boundary",
  [Equal architectural traces rule out control-flow branches and cache-line addresses depending on inputs kept out of the trace. Speculative execution, power draw, and variable arithmetic latency lie outside the architectural model.],
)[
  *Two separate theorems (`SoundTop.lean`).* First, *single-run functional correctness and termination* (`verify_all`): for any linked program `p` and contract accepted by `verdictAll` (`shown`), and any valid entry state `s0` satisfying `Loaded pieces` (all `.rodata` pieces mapped), `c.clear world pieces` (code/data disjoint from frames and outputs), and `c.pre p` (contract preconditions, valid disjoint buffers, stack headroom, and ABI entry predicates), `s0` terminates in a return state meeting `ensures`/`returns`, preserving callee-saved registers and unreferenced memory. Second, *two-run relational trace equality* (`verify_all_trace`): for any linked program `p` and contract accepted by `verdictAll` (`shown`), and any two valid entry states `a, b` satisfying the same entry predicates plus `c.traceAgree defs a b`—agreeing on fixed entry state (entry `rip`, `.rodata` bases `data`, initial `trace`, stack pointer `rsp`/`sp`, return address `[rsp..rsp+8)` on x86-64 / `x30` on AArch64, buffer pointers, region lengths) and every non-hidden input or expression in `trace depends on`—any two plain terminating runs `EndsP` from `a.plain` and `b.plain` emit identical architectural traces (`a'.trace = b'.trace`).
]

The verifier enforces a *sufficient per-instruction taint rule* that implies `verify_all_trace`: every branch condition and every computed memory address must depend only on values marked clean (Table 5). Because the sufficient rule tracks scalar register taint explicitly rather than inferring length equality globally across arbitrary loops, a loop bounded by `n` (`for i in 0..n`) requires listing `n` in `trace depends on n` even though two equal-length runs already agree on `n`.

#booktable(
  5, "Trace-visibility classification (two-run theorem vs. sufficient checking rule)",
  columns: (1.50in, 2.55in, 2.75in),
  size: 7.9pt,
  ([Category], [Implicitly / explicitly allowed in trace], [Notes & example]),
  [*Fixed machine state (`traceAgree`)*], [Entry `rip`, `.rodata` bases `data`, initial `trace`, `rsp`/`sp`, return address (`[rsp..rsp+8)`/`x30`), entry buffer pointers, and region lengths.], [Equal across the two entry states in `traceAgree`; separately, the instruction taint rule marks scalar loop bounds clean only when listed in `trace depends on` (so `for i in 0..n` lists `n`).],
  [*Listed scalars & buffers*], [Any scalar or buffer named in `trace depends on` (`trace depends on n`, `trace depends on a, n`).], [Default (omitted or `trace depends on nothing`): no scalar argument and no buffer byte is clean.],
  [*Computed disclosure*], [A pure contract expression listed in `trace depends on`, e.g., `trace depends on n, same_ct(want, tag)`.], [Bounds information flow to the named predicate (e.g., permitting control flow to depend on match/mismatch without disclosing `tag` bytes).],
  [*Result disclosure* (`verify_all_result`)], [Optional `result depends on ...` for abstract `returns r` constrained by `ensures` (when omitted with abstract `returns r`, result agrees wherever trace inputs agree).], [Example: `returns r` / `ensures r < 2` / `trace depends on n` / `result depends on a, b, n` proves trace depends only on `n` while `rax`/`x0` agrees whenever `a, b, n` agree (checked in a second verifier pass).],
)

Below is an *internal `.spec` excerpt* (from `proof-core/test_trace_proposal.py`) showing a constant-time equality contract whose trace depends solely on `n`:

#listing(label: "Internal .spec excerpt — proof-core/test_trace_proposal.py")[#raw(equal_ct_contract, block: true)]

// ============================================================================
// 4. Writing Code
// ============================================================================

= Writing Code

An `.ode` file is a closed local namespace containing pure specifications (`const`, `def`, `layout`, `sequence`), checked templates (`inline fn`), and functions (`fn`). Each `fn` states its contract followed by either a single portable High-Level Ode body `{ ... }` or target blocks `for x86_64 ... { ... }` and `for arm64 ... { ... }`. Cross-module imports use `use alias = "DIGEST"`, where the 52-char BLAKE3-256 digest resolves either a `.ode` source module (`ode hash`) or a separately compiled, audited contracted library (`.o` + `.proof` whose embedded `.ode.ocl` hashes to `DIGEST`, invoked as `alias(...)` with postcondition `alias.spec(...)` and zero prover re-runs on the library); `std/` is included in the default hash-matched store.

== High-Level Ode and Raw Assembly Target Blocks

High-Level Ode lowers deterministically in written statement order to exact machine instructions with zero hidden register spills:

- *Explicit registers and stack storage:* `let x := e` and `var i: u64 := 0` (supporting `u64`, `u32`, `u8`, `u32x4`, and `u32x16`) bind hardware registers released at lexical `{ ... }` exit and after a parameter's last use. Explicit stack storage uses grouped `stack(arch) a, b` at the top of a body (for both parameters and locals), `stack var x: u64 := 0` (also `u32`, `u8`, `u32x4`), `stack(arch) p: n bytes` (stripped from `.ocl`), and `buf tmp[N] align A` (local array aligned to `A` bytes relative to the 16-byte-aligned frame base—no dynamic `and rsp, -64` realignment; `u32x16` stack `buf` accesses lower to unaligned-safe `vmovdqu32`). Exceeding allocatable registers (`x86_64`: 12 scalar, 14 `u32x4`; `arm64`: 22 scalar, 22 `u32x4`) is refused with a copy-pastable one-line `stack(arch)` plan rather than spilled silently.
- *Orthogonal stages and control flow:* Runtime iteration uses counted `for i in lo..hi [step k] [maintains ...] [writes ...]` (constant `k > 0`; requires `lo <= hi` and `(hi - lo) % k == 0` when non-empty, reaching `i == hi` on loop exhaustion unless exited earlier via `return`/`break`, and auto-tracking `lo <= i <= hi` and `decreases hi - i`) or `while cond [maintains ...] [writes ...] decreases E` (`decreases` required on `while`, forbidden on `for`). Static compile-time replication uses *`unroll i in lo..hi [step k] { ... }`* (integer or `const` bounds) in _both_ High-Level Ode and raw assembly blocks (the legacy High-Level `for i in lo..hi unroll` spelling remains accepted during migration). Checked templates (`inline fn`) expand straight-line sequences with by-value, `var` (by-reference alias, zero copies; aliasing two `var` args is refused), and compile-time `const` parameters. Acyclic `join maintains ...` merges sequential `if`/`else` diamonds so verification checks `2k` segments instead of $2^k$ paths; preserved scalar stack slots (`keep_slot`) and preserved vector registers (`keep_vec`) both survive across `join` and loops orthogonally.
- *Prover resource limits vs. language semantics:* Straight-line proof search uses a configurable prover guard `ODE_PROVE_MAX_FACTS` (default `1600` linear facts per path; set `ODE_PROVE_MAX_FACTS=0` for no cap) and reports the exact `.ode` source line when reached so the coder can place `join maintains ...` or factor a helper. Reaching this cap is a prover resource-limit diagnostic, not a language rule or proof of error.
- *Explicit raw assembly escape (`for <arch> asm`):* When a kernel requires hand-scheduled instructions from `core/x86.tab` or `arm64/arm64.tab`, mark the target block explicitly with `for x86_64 asm { ... }` or `for arm64 asm { ... }` (legacy raw blocks without `asm` remain accepted during migration, while explicit `asm` blocks refuse High-Level Ode statements). Raw blocks are newline-terminated and support `reg idx = rcx`, `frame { ... }`, `unroll`, `loop`/`if` on flags, `@label:`, and explicit `place { ... }` annotations (`name`, `slot`, `fact`, `decreases`, `wrote`, `keep`, `keep_slot`, `keep_vec`).

#block(breakable: false)[
  Figure 4 shows the low-level assembly target blocks of `all_zero.ode` (its portable High-Level Ode counterpart `paper/examples/all_zero_hl.ode` lowers to 13 instructions on both targets—48 B on x86-64, 52 B on AArch64—and verifies against the exact same canonical contract). At `@loop`, bytes `[0, idx)` have already tested zero, so `zeros(a) == zero_from(a, idx)` holds and `n - idx` strictly decreases.
  #figs.step()
  #fullwidth[
    #grid(
      columns: (1fr, 10pt, 1fr),
      [#listing(label: "Raw asm — x86-64 (" + str(M.all_zero.x86_64.instructions) + " insns, " + str(M.all_zero.x86_64.bytes) + " B)", size: 6.75pt)[#raw(az_x86, block: true)]],
      [],
      [#listing(label: "Raw asm — AArch64 (" + str(M.all_zero.arm64.instructions) + " insns, " + str(M.all_zero.arm64.bytes) + " B)", size: 6.75pt)[#raw(az_arm, block: true)]],
    )
    #v(2pt)
    #caption("Figure", 4, "One canonical contract, two processors", [Target blocks of `paper/examples/all_zero.ode` (counts exclude `place` annotations). Both verify `shown` against #raw(F.all_zero.id).])
  ]
]

== Multi-File Content-Addressed Modules (`use`)

Larger programs split pure specifications from target code, or import `std/` helper libraries (`std/vec.ode`, `std/bytes.ode`, `std/int.ode`), via closed local aliases pinned to each module file's 52-character BLAKE3-256 digest (`ode hash <file.ode>`):

#listing(label: "Content-addressed module import (closed local namespace)", width: 6.80in)[
  #raw(block: true, "use cd = \"4nm36ybvfelwgkhw5up5nrtlzifjqmrgtkwzyype6baecjysqgda\"  // ct_count_spec.ode")
]

`ode` searches the importing file's directory and explicit `--store DIR` paths, verifying the file's BLAKE3-256 digest before parsing. Module loading is transitive (with cyclic imports refused and diamond dependencies deduplicated by file hash), while name visibility is strictly non-transitive: imported names are referenced solely through their local alias (`cd.count_diff`). Splitting identical definitions across `use` modules never alters the canonical `.ocl` contract or its 52-character identifier.

// ============================================================================
// 5. Calls Between Ode Functions
// ============================================================================

= Calls Between Ode Functions

External C or Rust callers enter functions packed with `--c-abi` via the platform C ABI: System V AMD64 on x86-64 (args `rdi, rsi, rdx, rcx, r8, r9`; return `rax`; callee-saved `rbx, rbp, r12..r15`) and AAPCS64 on AArch64 (args `x0..x7`; return `x0`; callee-saved `x19..x29` and low 64 bits of `v8..v15`). Inside a packed object file, private Ode helpers eliminate C-ABI shuffles and spills through inferred or explicit `for <arch> calling { ... }` conventions (`in`, `out`, `preserves`), zero-stack AArch64 `x30`-in-register saves, tail jumps, and decreasing self-recursion.

#block(breakable: false)[
  In `paper/examples/quad.ode`, private helper `step` preserves `rdi`, `rsi`, and `r8` so caller `quad` calls `step` twice with zero register spills (while declaring `stack 8` on x86-64 and `stack 16` on AArch64):
  #listing(label: "Authored .ode — paper/examples/quad.ode (private calling helper)", width: 6.80in, size: 7.4pt)[#raw(step_x86, block: true)]
  #listing(label: "Authored .ode — paper/examples/quad.ode (caller with unequal target stack bounds)", width: 6.80in, size: 7.4pt)[#raw(quad_x86, block: true)]
]

#block(breakable: false)[
*Supported C-ABI subset, foreign prototypes, per-edge stack alignment, and object roles.* External C or Rust callers enter any packed `.o` export (`ode_<52>`) via a closed 64-bit scalar/pointer ABI subset: *System V AMD64* on Linux x86-64 (up to 6 scalar/pointer args in `rdi..r9`, return `rax`, callee-saved `rbx, rbp, r12..r15`, entry `rsp % 16 == 8` with return address at `[rsp..rsp+8)`) and *AAPCS64* on AArch64 (up to 8 scalar/pointer args in `x0..x7`, return `x0`, callee-saved `x19..x29` and low 64 bits of `v8..v15`, platform register `x18` untouched, entry `sp % 16 == 0`, return link `x30`). *Admissible `fn` signatures:* contracted `fn` *parameters* admit only scalar (`u64`/`number`, `u32`, `u8`), byte-region (`N bytes`, `n bytes`), and word-region (`N u32`, automatically 4-byte aligned) types, and contracted `fn` *results* admit only scalar types (`u64`/`number`, `u32`, `u8`, returned in full-width `rax`/`x0` satisfying `0 <= ret < 2^w`, or void); SIMD vectors (`u32x4`, `u32x16`) are allowed only as local variables (`let`/`var`; `u32x4` also as `stack var`, `u32x16` via `buf align 64`) and `inline fn` template parameters, never in contracted `fn` signatures or C-ABI boundaries. *Foreign prototypes:* pass byte-region parameters (`n bytes`, `N bytes`) as byte pointers (`const uint8_t *` / `uint8_t *` in C; `*const u8` / `*mut u8` in Rust), word-region parameters (`N u32`) as 4-byte-aligned word pointers (`const uint32_t *` / `uint32_t *` in C; `*const u32` / `*mut u32` in Rust), declare every scalar parameter—including narrow Ode `u8`/`u32` parameters of declared width `w`—as a full-width 64-bit carrier (`uint64_t` in C; `u64` in Rust `extern "C"`) holding a value in `[0, 2^w - 1]`, and declare scalar returns as `uint64_t`/`u64` (receiving a value proved within `[0, 2^w - 1]`). Because System V AMD64 and AAPCS64 permit a caller with a narrow `uint8_t`/`uint32_t` prototype to leave upper register bits unspecified while Ode's desugared `requires 0 <= aK <= 2^w - 1` constrains the entire 64-bit incoming register, narrow C/Rust prototypes do not discharge the contract's precondition. Executing vector `needs` instructions (`avx`, `avx2`, `avx512`, `aes`, `sha`) additionally assumes OS-enabled vector state on the host kernel. *Two object roles:* (1) *exported `.o`* (`ode pack`) always exports `ode_<52>` under the platform C ABI (`ode pack` refuses custom `calling` on the exported entry; in every supported contract-source profile—embedded or external—the unique audited export uses the selected platform C ABI and `ode audit` refuses any `.proof` override of that exported symbol's calling convention; pass `--c-abi` when exporting a function also called internally by another function in the same `.ode` file); (2) *private local helper* (`STB_LOCAL` `STT_FUNC` inside a multi-function `.o`), verified bottom-up under its inferred or explicit `calling` convention in `.proof`. Multi-function recursive cycles are forbidden (only direct self-recursion with `decreases` is permitted).
]

*Common call-edge rule & separate stack alignment.* Stack *capacity* (Table 4) never implies stack *alignment* (`mod 16`); every control-transfer edge separately checks both. At every call edge (ordinary, tail, or self-recursive), the verifier checks (a) arguments loaded into the callee's ABI registers, (b) callee `requires`, region permissions, and pairwise output disjointness hold, (c) callee `needs` is a subset of caller `needs`, and (d) callee `trace` and `result` disclosure policies are permitted by the caller. Table 6 specifies the exact capacity and alignment deltas per edge kind.

#booktable(
  6, "Call-edge deltas on top of the common call rule (separate capacity and mod-16 alignment)",
  columns: (1.12in, 1.88in, 1.92in, 1.88in),
  size: 7.8pt,
  ([Call edge], [Machine & frame state], [Capacity & mod-16 alignment], [Postcondition & return]),
  [*C-ABI call* (`call`/`bl` to C entry)], [Caller saves live caller-saved regs; callee restores platform callee-saved regs.], [Capacity: `local + ret_slot + callee.stack <= caller.stack`. Alignment: *x86-64* `rsp % 16 == 0` *before* `call` (so callee enters at `rsp % 16 == 8`); *AArch64* `sp % 16 == 0` at `bl` and on every `sp`-based access.], [Return bound to callee `returns`/`below`; callee `writes`/`ensures` update caller memory; bytes outside written regions stay intact.],
  [*Private Ode call* (`call`/`bl` to helper)], [Caller regs outside callee `preserves` clobbered; on AArch64 `x30` saved in frame or in a callee-preserved register (enabling `stack 0` non-leaf callers).], [Capacity: `local + ret_slot + callee.stack <= caller.stack`; acyclic bottom-up order. Alignment: only what callee's own frame/edges need (e.g., x86-64 `quad` enters at `8`, calls leaf `step` at `8` with `stack 8`, and `step` enters at `0` with `stack 0`; AArch64 `sp`-based accesses still need `sp % 16 == 0`).], [Same return and memory-update propagation as C-ABI call.],
  [*Tail jump* (`jmp`/`b`)], [`rsp`/`sp` (and AArch64 `x30`) equals entry value; every register the caller promised to preserve holds its entry value and is preserved by callee.], [Capacity: `local == 0` at jump; `callee.stack <= caller.stack`; acyclic earlier callee. Alignment: `jmp`/`b` pushes nothing and must deliver the callee's *entry* residue directly (`rsp % 16 == 8` for x86-64 C-ABI entry; `sp % 16 == 0` for AArch64 C-ABI entry).], [Callee writable footprint subset of caller's; callee `returns`/`below`/`ensures` imply caller's postconditions directly (same return register).],
  [*Direct self-recursion* (`call`/`bl` to self)], [Same frame & register saving as ordinary call (never lowered to a self tail-jump).], [Capacity: `decreases d` (`d` in `trace depends on`); proves `0 <= d_next < d` and `local + ret_slot + stack(d_next) <= stack(d)`. Alignment: matches recursive entry residue.], [Same postcondition and memory-update propagation as ordinary call.],
)

#fig(
  5,
  "figures/fig4-calling.svg",
  "Three ways to pass control",
  [Left: platform C ABI at external boundaries. Middle: private Ode calling preserving `x15` for `x30` on AArch64 (`stack 0`). Right: verified tail call (`jmp`/`b`) reusing the caller's return frame.],
)

// ============================================================================
// 6. Auditing Delivered Artifacts
// ============================================================================

#pagebreak()

= Auditing Delivered Artifacts

Before linking a relocatable object file into an executable, Bob needs assurance against executable code that lacks a proof (extra helpers or `.init_array` constructors) and contract substitution. `ode audit`'s guarantee ends at the relocatable `.o` object; deploying that `.o` into an executable additionally relies on the linker and OS loader to map verified `.text`/`.rodata` spans faithfully, apply exactly the audited relocations targeting `.text` (normally in `.rela.text`) with direct in-range resolution (signed 32-bit `PC32`/`PLT32` displacements without PLT stubs on x86-64; 4-byte-aligned signed 26-bit word displacements without veneers on AArch64), resolve the audited entry symbol (`ode_<52>` in the embedded `ode pack` profile), and enforce W^X page permissions (deployment premises not checked by `ode audit`).

== Accepted ELF64 Subset, Front-End Binding, and Three Audit Modes

`ode pack` compiles `.ode` source into an ELF64 relocatable object file (`.o`, emitting `SHT_PROGBITS` `.text` with `SHF_ALLOC | SHF_EXECINSTR`, canonical `.ode.ocl` with `sh_flags = 0`, and one `STB_GLOBAL` `STT_FUNC` symbol `ode_<52-char-ID>`) and a separate `.proof` file. `ode audit` enforces the acceptance predicate in `lang/ode_audit.py` (BLAKE3 `aoqe7oqemx4gng3qxvnnswdeb5txt34zsqc3aqfwe4c4rxlnhgkq`) together with the target decoders (`kcheck/kdecode.py`, `arm64/obj.py`), structured in five checks:

1. *Container & sections:* little-endian ELF64 relocatable (`ET_REL=1`) for `EM_X86_64=62` or `EM_AARCH64=183`, `e_shentsize=64`, bounds-checked section headers, *exactly one* audited `SHT_SYMTAB` section (let its section index be `symtab_idx`, with `size % 24 == 0`), *exactly one* non-empty `.text` section (`sh_size > 0`, `SHF_WRITE` clear; `ode pack` emits `SHT_PROGBITS`, `SHF_ALLOC | SHF_EXECINSTR`), and *zero other sections with `SHF_EXECINSTR`*.
2. *No startup/teardown hooks:* *zero* sections of type `SHT_INIT_ARRAY`/`FINI_ARRAY`/`PREINIT_ARRAY` or named `.init`/`.fini`/`.init_array*`/`.fini_array*`/`.preinit_array*`/`.ctors*`/`.dtors*`.
3. *Strict symbol predicate:* every symbol in the single audited `.symtab` beyond null index `0` must satisfy `st_shndx != SHN_UNDEF` (zero undefined symbols) and `st_bind in {STB_LOCAL, STB_GLOBAL, STB_WEAK}` (every other ELF binding value is refused). Quantifying over all defined non-local symbols (`st_bind != STB_LOCAL`, `st_shndx != 0`), there must be *exactly one*—which therefore has `STB_GLOBAL` or `STB_WEAK` (`ode pack` emits `STB_GLOBAL`), must have `st_type == STT_FUNC`, and must reside in `.text`. Every non-`STT_SECTION` `STB_LOCAL` symbol in `.text` must be a uniquely named `STT_FUNC` helper matching `.proof`'s `order:`.
4. *Active canonical contract `C` (embedded vs. external profile):* *at most one* `.ode.ocl` section (`sh_flags == 0`, canonical UTF-8 validated byte-for-byte against `ode_canon.py` and hashed verbatim). When `--contract FILE` is supplied, `ode_canon.canonicalize` parses and canonicalizes the `.ocl`/`.spec` file (and requires `<ID>.ocl` filename agreement for `.ocl` files). Three valid contract-source profiles exist (if neither `.ode.ocl` nor `--contract FILE` is supplied, the object is refused): (a) *embedded-only*: `C = .ode.ocl`, and the exported symbol name must equal `ode_<BLAKE3(C)>`; (b) *embedded + `--contract FILE`*: `BLAKE3(.ode.ocl)` must equal `BLAKE3(canonical(FILE))`, `C = .ode.ocl`, and the exported symbol must equal `ode_<BLAKE3(C)>`; (c) *external-only* (stripped `.o` with no `.ode.ocl`, `--contract FILE` supplied): `C = canonical(FILE)`, its digest `BLAKE3(C)` is compared against any `--expect-contract`, and `C` is bound directly to the exported symbol's `.text` span.
5. *Decoding, exhaustive relocation domain, and `.text` coverage:* every function in `order` decodes contiguously from *function-relative* offset `0` via `core/x86.tab`/`arm64/arm64.tab`. Quantifying over *every* relocation section in the object by its `sh_info` target section index (regardless of section name): any `SHT_REL` section (`type = 9`) targeting `.text` or `.rodata`, and any `SHT_RELA` section (`type = 4`) targeting `.rodata`, is *refused*; every `SHT_RELA` section with `sh_info == text_idx` must have `sh_link == symtab_idx` (resolving strictly in the single audited `.symtab`) and `size % 24 == 0`; across the *union* of all entries from all `SHT_RELA` sections with `sh_info == text_idx`, every `.text` patch site may appear at most once (zero object-wide duplicate sites), every entry must have `r_sym < len(syms)`, and only supported relocation types are admitted: (a) *x86-64 `R_X86_64_PC32` (type `2`)* on a RIP-relative `.rodata` 32-bit displacement field at `P` inside an instruction ending at `next_pc`: referenced symbol `S` (from the audited `.symtab`) must lie in `.rodata`, its resolved `.rodata` *section offset* `S_off + A + (next_pc - P)` plus access width must fit wholly inside `.rodata`, `.rodata`'s `sh_addralign` and resolved offset must meet any aligned-load requirement, and `.statement` binds that load to that exact `.rodata` piece and offset (the final linker checks signed 32-bit range of placed `S_addr + A - P_addr`); (b) *x86-64 `R_X86_64_PLT32` (type `4`)* on a `call`/`jmp` 32-bit displacement field `P` ending at `next_pc`: requires `A == -(next_pc - P)` (i.e., `A == -4` for `rel32`, canceling PC bias so direct resolution targets `S` exactly) and binds `S` to a local `.text` `STT_FUNC` entry verified under its local contract in `.proof` (final linker verifies signed 32-bit range and direct resolution without a PLT stub); (c) *AArch64 `R_AARCH64_CALL26` (type `283`) on `bl` and `R_AARCH64_JUMP26` (type `282`) on tail `b`* at 4-byte-aligned instruction-start offset `P`: requires `A == 0`, zero encoded `imm26` placeholder, and binds `S` to a 4-byte-aligned local `.text` `STT_FUNC` entry verified under its local contract (relocations on non-call/non-tail instructions or non-instruction-start AArch64 offsets are refused; final linker verifies 4-byte alignment, signed 26-bit word range for `(S_addr - P_addr) / 4`, and direct resolution without a veneer). Sorting decoded spans by section-relative start offset (longest first at ties), the first function must start at *section-relative* `.text` offset `0`; gaps between `covered_end` and the next span, and trailing bytes after the final `covered_end`, must contain only ISA NOP padding (`0x90` bytes on x86-64; complete little-endian `0xd503201f` NOP words on AArch64); an overlapping span is accepted *only* as an instruction-aligned shared-tail secondary entry (`start` equals a decoded instruction boundary inside the enclosing span and `end == covered_end`, verified independently under its own contract, with unique instruction starts counted once).

*Front-end binding postcondition (relied on, not Lean-proved):* in every supported profile, the front end pairs the unique exported symbol's `.text` span with the active canonical contract `C` under the selected platform C ABI (refusing any `.proof` calling-convention override for that export), pairs each local helper's `.text` span and relocated call destination with its proved local contract in `.statement`, binds every relocated `.rodata` load in `.statement` to the exact resolved `.rodata` piece and section offset, and emits `C` when `--show-contract` is requested.

*Mode decision rule:* after validating CLI flags (invalid combinations such as `--glossary` without `--show-contract` exit `2`), `ode audit` selects its mode by one rule: (1) if `--expect-contract ID` and/or `--contract FILE` is passed, it runs *match mode*—every supplied expectation's digest must equal `BLAKE3(C)`, and in any valid invocation a mismatch *always* returns `refused` without falling back to review; (2) otherwise, if `--show-contract` is passed, it runs *review mode* (applying optional `--glossary G` display names outside the contract hash); (3) otherwise, it runs *validate-embedded mode*, checking the full ELF64, decoding, and verifier proof obligations against embedded `.ode.ocl` without checking an external expectation. `--show-contract` may also accompany match mode to print `C`.

#block(breakable: false)[
  Recorded output of `ode audit` on `paper/examples/quad.ode` (`arm64`, 2-function bundle: 18 verified AArch64 instructions = 72 B plus 4 B of validated inter-function NOP alignment padding = 76/76 B `.text`):
  #listing(label: "Recorded release-gate audit invocation and output (quad.ode, arm64)", width: 6.80in, size: 7.0pt)[
    #raw(block: true, "$ python3 lang/ode_tool.py audit quad.o --proof quad.proof --verifier both \\\n    --expect-contract ppqa37qduz6nx4cnhvmzhasy6c7cufhpegvikdkcz5sjvik24oqq\n\nBINARY:   quad.o\n  AUDIT MODE:        match independently expected contract\n  TARGET:            arm64\n  ABI:               AAPCS64 (arm64 C ABI)\n  BLAKE3(binary):    a7xpxllg6xlsbtryr745f6lc5ckkjj3p5yqmed4ufnpg2huwftqa\n  BLAKE3(contract):  ppqa37qduz6nx4cnhvmzhasy6c7cufhpegvikdkcz5sjvik24oqq  (embedded .ode.ocl)\n  SYMBOL:            ode_ppqa37qduz6nx4cnhvmzhasy6c7cufhpegvikdkcz5sjvik24oqq\n  OBLIGATIONS:       requires=2 (a0 < 100000; a1 < 100000), needs=none, stack=16\n  TRACE POLICY:      trace depends on nothing\n  COVERAGE:          100% of .text (2 functions (1 exported, 1 local), 18 instructions, 76/76 B; 1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)\n  FRONT END:         ELF64 + decoder (Python)\n  VERIFIERS:         odeverify (shown), verify2 (shown)\n  VERDICT:           shown")
  ]
]

Because an exported `ode_<52>` contract ID intentionally identifies only the mathematical contract and resource duties (and can be shared across ISAs when those match), Bob's release gate confirms `AUDIT MODE: match independently expected contract`, `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY`, `COVERAGE: 100% of .text`, and `VERDICT: shown` on the relocatable `.o`, and then relies on the linker/loader deployment premise above when linking into an executable. Within each arithmetic proof step, Farkas certificate rows (`r ...`) are order-independent; control-flow tags (`t ...`) and bottom-up function order remain ordered. Internal verifier inputs (`.spec` and decoded `.statement`) are documented in `proof-core/statement.py`.

#fig(
  6,
  "figures/fig5-bundle.svg",
  "Audit pipeline (packed/embedded example): object -> shared Python front end -> independent verifiers",
  [The shared Python front end checks the accepted ELF64 subset, `.text` coverage, and `.ode.ocl` hash, then decodes machine bytes to `.statement`. The independent verifiers (`odeverify` and `ode-verify2`) split strictly after decoding.],
)

== Verifier Verdicts vs. Command Exit Statuses

A verifier verdict (`shown` / `refused`), a budget gate (`budget FAIL`), and a process exit status are three distinct values: `shown` does *not* imply `ode check` exits `0` when a `budget` fails, and `ode refute` exit `0` means no counterexample appeared in sampled cases (not a proof). Table 7 maps every outcome and per-command exit code.

#booktable(
  7, "Verifier verdicts, tool outcomes, per-command exit statuses, and limits of each conclusion",
  columns: (1.30in, 1.35in, 2.20in, 1.95in),
  size: 7.85pt,
  ([Outcome], [Tool(s) & exit code], [What happened], [What it does not establish]),
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[shown]], [`audit`, `pack`: `0`; `check`: `0` (or `2` if `budget FAIL`)], [Every selected verifier checked every path of the decoded `.statement` against the contract and `.proof` and accepted.], [Flaws in the contract itself, unintended wraparound on explicitly wrapping `+%`/`-%`, post-link edits, microarchitectural channels, or external expectation unless `--expect-contract` or `--contract FILE` was passed.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold", fill: accent)[refused with a proof]], [`check`, `refute`: `1`], [Concrete interpreter execution of the decoded instruction-table semantics on an admissible input (satisfying `requires`) disagrees with the specification.], [Whether a repaired implementation meets the contract.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[no proof found] / `refused`], [`check`, `pack`, `audit`, verifiers: `1`], [Prover failed to close an obligation (or hit `ODE_PROVE_MAX_FACTS`), or audit/verifier rejected ELF structure, `.proof`, or contract ID.], [That the machine code is wrong (a rejected proof or ID mismatch does not refute the code).],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[budget FAIL] / CLI or syntax error], [`check`, `advise`: `2`; parser / invalid CLI flags: `2`], [Syntax, type, register-allocation, or invalid CLI flag error, or an author-side `budget`/`--max-*` exceeded (even after `shown` on `check`).], [Never alters Bob's `ode audit` verdict or proves runtime performance.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[run] / sampled check], [`spec-test`: `0`; `refute` (no hit): `0`], [Specification evaluated on chosen inputs (`spec-test`), or concrete fuzzing found no counterexample in sampled cases (`refute`).], [Anything about inputs not tested (never a proof).],
)

// ============================================================================
// 7. Feasibility Evaluation and Static Advice
// ============================================================================

= Feasibility Evaluation and Static Speed Advice

To evaluate whether proof-carrying native code can match hand-written assembly on substantial routines, we wrote and dual-verified (`--verifier both`) single-threaded BLAKE3 (default 32-byte hash mode) from scratch in `.ode` source on both x86-64 and AArch64 against a 95-line canonical contract whose *specification* was checked on all 105 official test vectors via `ode spec-test` (`run`). The repository also includes verified constant-time AES-128, ChaCha20, SHA-256, RFC parsers/codecs, four small bytecode VMs (including an RFC 9669 eBPF VM; Thaler, 2024), and an experimental Ode-written ELF64/AArch64 verifier currently self-checking 4 functions (103 AArch64 instructions; full inventory in `CATALOG.md`).

== Compact Feasibility Result: Single-Threaded BLAKE3

The x86-64 BLAKE3 bundle verifies 19 functions (3,837 instructions across 1-block SSE4.1/AVX-512, 16-way, and 32-way AVX-512 kernels); the AArch64 bundle verifies 8 functions (1,891 instructions across 4 `use`-linked files with a 4-way NEON kernel). Both integrate into an experimental integration branch (audited separately from the relocatable `.o` objects) of BLAKE3-Servil and compare against BLAKE3-Servil and official `blake3` 1.8.7 (`GiB/s` = $2^30$ B/s; on Linux the relocatable `.o` links directly via `cc`/`cargo`, while on Apple Silicon standalone `ode` tests load `.text` with `.rela.text` resolved into a `MAP_JIT` executable mapping and the integration branch compiles the verified AArch64 assembly into the Rust crate):

- *x86-64 (AMD Ryzen 7 9700X, Zen 5, Linux; medians of 45 interleaved trials on one quiet, reserved core):* At 64 B, the Ode bundle reaches *1.28 GiB/s* (99% of BLAKE3-Servil, 160% of `blake3` 1.8.7), up from 0.67 GiB/s for an earlier Ode baseline that used C calls and copied the input block (a combined gain of calling convention, tail calls, and removing the copy; Figure 7). At 4 KiB it reaches 2.93 GiB/s (88% of BLAKE3-Servil), at 64 KiB 14.78 GiB/s (93%), at 256 KiB 16.30 GiB/s (99%, 132% of `blake3` 1.8.7), and at 1 MiB 15.76 GiB/s (98%).
- *AArch64 (Apple M6; medians of 45 interleaved trials on a build machine not reserved for timing and without a timing lock):* 1.18 GiB/s at 64 B (83% of `blake3` 1.8.7), 2.28 GiB/s at 4 KiB (90% of `blake3` 1.8.7), and ~2.2 GiB/s from 16 KiB to 1 MiB (83%–85% of `blake3` 1.8.7).

#fig(
  7,
  "figures/fig6-blake3-perf.svg",
  "Single-threaded BLAKE3 throughput on AMD Ryzen 7 9700X (Zen 5, reserved core)",
  [Medians of 45 interleaved trials. Left: short-input bars comparing an earlier C-calling/copying Ode baseline, current Ode bundle, BLAKE3-Servil, and `blake3` 1.8.7. Right: throughput across 4 KiB–1 MiB.],
  img_width: 6.55in,
)

== Static Advice and Author-Side Budgets (`ode advise`)

Contracts govern correctness and trace policy, not cycle latency. `ode advise` inspects a target ISA (`--target x86_64` or `arm64`) under one or all calibrated microarchitecture pipeline models (`--arch NAME` or `--all-archs`), reporting code size, instruction-cache lines, variable-to-register mapping (`--asm`), SIMD lane dataflow (`--lanes`), and memory hazards (`line-split`, `stlf-width`, `stride-4k-alias`). Optional `budget { max_bytes N ... }` annotations or CLI `--max-*` limits act as an author-side build gate (exiting with status `2` on `ode advise` or after `shown` on `ode check`); they never alter emitted bytes or Bob's `ode audit` verdict.

// ============================================================================
// 8. What Bob Relies On
// ============================================================================

= What Bob Relies On

Bob's reliance set depends on which verifier mode he invokes. *All three modes* share the Python ELF64-to-statement front end (`ode audit`), the instruction tables (`x86.tab`/`arm64.tab`), the BLAKE3 contract-ID computation, and—for release match mode—Bob's authoritative source of `EXPECTED_ID`. After decoding: (a) *Lean-only (`--verifier odeverify`)* relies on the Lean 4 kernel (`propext`, `Classical.choice`, `Quot.sound`), `Main.lean`/`Reader.lean` CLI/parser glue, and faithful compilation of `odeverify` via `lake`/Lean-to-C/runtime; (b) *Rust-only (`--verifier verify2`)* relies on `rustc` (`overflow-checks = true`) and the standalone Rust implementation (an independent alternative, *not* backed by the Lean soundness theorem); (c) *Dual (`--verifier both`)* requires both binaries to answer `shown`, detecting disagreements between the two verifier implementations (though agreement does not eliminate common front-end or shared-specification defects). Table 8 summarizes the assurance split and Table 9 reports measured component sizes from `paper/facts.json`.

#booktable(
  8, "Assurance split: what Bob relies on, what is proved, what is cross-checked, and what is not covered",
  columns: (1.24in, 1.48in, 4.08in),
  size: 7.55pt,
  y_inset: 3.4pt,
  ([Assurance class], [Component], [Exact claim, dependency, and boundary]),
  [*Relied on*], [Shared Python front end (`ode audit`)], [Checks the accepted ELF64 subset and `.text` coverage, resolves the active canonical contract `C` (and verifies `BLAKE3(C)` against supplied `--expect-contract` / `--contract` expectations in match mode, and against `ode_<52>` whenever `.ode.ocl` is embedded), translates `C` and local contracts to `.statement`, binds export/local spans and call edges, and decodes object bytes for *both* verifiers. Tested on negative controls; not yet proved in Lean. `--verifier verify2` removes Lean, not this front end.],
  [*Relied on*], [Instruction tables (`x86.tab`, `arm64.tab`)], [Define instruction encodings, register/memory transitions, and trace addresses (#F.tables.x86_rows x86-64 rows, #F.tables.arm64_rows AArch64 rows).],
  [*Relied on*], [Back-end build & runtime (`odeverify` / `ode-verify2`)], [For `odeverify`: Lean 4 kernel + three standard axioms, CLI/parser glue (`Main.lean`, `Reader.lean`), and Lean-to-native compilation/runtime fidelity (`lake build`). For `ode-verify2`: `rustc` (`overflow-checks = true`) and standalone Rust verifier without a Lean proof.],
  [*Proved relative to*], [`odeverify` soundness (`Sound*.lean`)], [Eleven machine-checked theorems (`test_sound.py`, zero `sorry`) prove that `verdictAll` returning `shown` implies single-run contract correctness and termination, two-run trace equality under `traceAgree`, and result equality under the applicable result-agreement hypotheses on the table semantics for x86-64, AArch64, private calls, tail calls, and `keep_vec`.],
  [*Proved relative to*], [AArch64 table agreement], [#F.tables.arm64_rows_proved_agree/#F.tables.arm64_rows AArch64 table rows machine-checked in Lean 4 against Google DeepMind's `arm64-semantics`.],
  [*Cross-checked & sampled*], [Independent Rust `ode-verify2`], [Standalone Rust verifier (`proof-core/verify2-rs/`, zero Lean or prover code shared) checking the exact same decoded `.statement` and `.proof` file. Detects disagreements with Lean verification logic, not shared front-end decoding errors.],
  [*Cross-checked & sampled*], [CPU sampling & Ode-in-Ode], [Random silicon cross-tests (sampled, not exhaustive): #F.tables.x86_rows_run_on_a_processor/#F.tables.x86_rows x86-64 rows and #F.tables.arm64_rows_run_on_a_processor/#F.tables.arm64_rows AArch64 rows (omits calls, returns, jumps, data-address loads). Experimental Ode-written ELF64/AArch64 verifier self-checks 4 functions (103 arm64 insns) and refuses 15/15 negative controls; loops, memory, and calls remain work in progress.],
  [*Not covered*], [Out-of-model hazards], [OS calls, I/O, concurrency, dynamic allocation; microarchitectural side channels (speculation, power, variable latency); flaws in the reviewed contract; post-link binary tampering.],
)

#booktable(
  9, "Measured sizes of report, shared front end, independent verifiers, soundness proofs, and tables",
  columns: (2.15in, 1.25in, 3.40in),
  align: (left, right, left),
  size: 7.75pt,
  y_inset: 2.8pt,
  ([Component], [Measured size], [Role in reliance set (rows are not additive)]),
  [Language report], [#context counter(page).final().first() pages], [#context figs.final().first() figures and #context tabs.final().first() tables (Revision #rev).],
  [Shared Python ELF-to-statement front end], [#commas(F.frontend.lines) lines], [#F.frontend.files files (`ode_audit.py`, `ode_canon.py`, `statement.py`, ELF/ISA decoders); relied on by both verifiers.],
  [Lean verifier & machine model], [#commas(F.lean.model_lines) lines], [#F.lean.model_files Lean files (`Core.lean`: #commas(F.lean.core_lines) lines) implementing `odeverify` and semantics; *not* the Lean kernel.],
  [Independent Rust verifier (`ode-verify2`)], [#commas(F.verify2.lines) lines], [#F.verify2.files files in `proof-core/verify2-rs/src/`; independent alternative or cross-check to `odeverify`.],
  [Lean soundness proofs (`Sound*.lean`)], [#commas(F.lean.sound_lines) lines], [#F.lean.sound_files files checked by Lean's kernel; Bob does not need to read or execute them.],
  [Instruction tables], [#F.tables.x86_rows / #F.tables.arm64_rows rows], [`core/x86.tab` (x86-64) and `arm64/arm64.tab` (AArch64).],
)

#block(width: 6.80in)[
*Reproducible release replay.* Every measured count, canonicalization vector, BLAKE3 pin (`ode_canon.py`, `ode_audit.py`), CLI flag list, Figure 4 raw-assembly grammar check, and `all_zero.ode` dual-verifier (`odeverify` + `ode-verify2`) pack/audit replay is re-verified from the repository tree by running `pypy3 paper/test_paper.py` (against `paper/facts.json` regenerated by `paper/make_facts.py`) together with `python3 proof-core/test_sound.py` for the eleven Lean soundness theorems.
]

// ============================================================================
// Appendix A: CLI Commands
// ============================================================================

#pagebreak()

#heading(level: 1, numbering: none)[Appendix A · Command Reference]

#block(width: 6.80in)[Invoke every command from the repository root as `python3 lang/ode_tool.py <cmd> ...` (abbreviated `ode <cmd>`). `--target T` selects the target ISA (`x86_64` or `arm64`); `--arch NAME` or `--all-archs` selects calibrated microarchitecture pipeline models for static speed advice. `--store DIR` (`-S`, repeatable) grants content-addressed module search roots. Exit codes: `0` success/`shown`, `1` refused/`no proof found`/counterexample, `2` syntax/register/flag error or `budget` exceeded.]

#booktable(
  10, "Command summary for lang/ode_tool.py (commands and flags verified against argparse)",
  columns: (6.80in,),
  size: 8.2pt,
  y_inset: 4.0pt,
  ([Command synopsis & behavior (defaults and per-command exit statuses)],),
  [`audit OBJ [--proof PROOF] [--expect-contract ID] [--contract FILE] [--verifier V] [--show-contract] [--glossary G] [--json]`\
  Bob's auditor (section 6). `V` is `odeverify` (default), `verify2`, or `both`. `--glossary` requires `--show-contract` (exit `2` otherwise); mismatched expectation always returns `refused` (exit `1`). Prints `AUDIT MODE`, `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY`, `COVERAGE`, `FRONT END`, `VERIFIERS`, `VERDICT`. Exit `0` iff `shown`.],
  [`spec-test SPEC --call NAME [--arg JSON]... [--store DIR]... [--glossary G]`\
  Evaluates pure `def` `NAME` (canonical `f0` or authored name via `--glossary`) on concrete JSON inputs (`run`). Exit `0` on evaluation.],
  [`canon SPEC [--fn NAME | --contract NAME] [--target T] [--store DIR]... [--out-dir DIR] [--glossary-out G] [--json]`\
  Prints canonical `.ocl` and 52-char BLAKE3 ID (`--contract` is a CLI alias for `--fn` on `canon` only); `--out-dir` writes `<ID>.ocl`. Exit `0`.],
  [`hash FILE...`\
  Prints the 52-char lowercase base-32 BLAKE3-256 raw file digest of each `.ode` module (for `use` imports). Exit `0`.],
  [`pack SRC [SPEC] --out OBJ --proof PROOF [--fn NAME] [--target T] [--c-abi] [--verifier V] [--store DIR]... [--glossary-out G] [--json]`\
  Compiles (`--fn` defaults to last `fn` in `SRC`; `--c-abi` forces C ABI on exported entry), proves, packs `.o` + `.proof`, and audits with `V`. Exit `0` iff `shown`, `1` on refusal, `2` on syntax/CLI error.],
  [`check SRC [SPEC] [--fn NAME]... [--target T] [--out DIR] [--arch NAME] [--all-archs] [--trace] [--store DIR]... [--max-bytes N ...] [--json]`\
  Development loop: compiles, proves, verifies via `odeverify`, reports counterexamples when found (exit `1`), and evaluates `budget`/limit flags (exit `2` on syntax/CLI error or `budget FAIL` even after `shown`).],
  [`advise SRC [--fn NAME] [--spec SPEC] [--target T] [--asm] [--lanes] [--arch NAME] [--all-archs] [--trace] [--store DIR]... [--max-bytes N] [--json]`\
  No-Lean static analysis: register map + lowered assembly (`--asm`), SIMD lane flow (`--lanes`), pipeline simulation, and `budget` check (exit `0` ok, `2` on budget or syntax error).],
  [`compare A B [--fn NAME] [--spec SPEC] [--arch NAME] [--all-archs] [--trace] [--store DIR]... [--json]`\
  Side-by-side static advice (and verification when `--spec` is supplied) for two `.ode` variants.],
  [`refute SRC SPEC [--fn NAME]... [--cases N] [--seed S] [--store DIR]... [--json]`\
  Concrete fuzzing without Lean; exits `1` with counterexample (`refused with a proof`) if violated, `0` if no counterexample appeared in sampled cases (not a proof).],
  [`serve`\
  Persistent line-delimited JSON stdin/stdout worker reusing loaded instruction tables.],
)

// ============================================================================
// Appendix B: Closed Dialect-Labeled Grammar
// ============================================================================

#pagebreak()

#heading(level: 1, numbering: none)[Appendix B · Closed Dialect-Labeled Grammar (Explicit/Current Syntax)]

#block(width: 6.80in)[Ode separates three user/auditor-visible syntactic dialects: (1) authored High-Level `.ode` source (explicit/current syntax; legacy raw target blocks without `asm` are excluded from these productions), (2) raw assembly target bodies inside `for <arch> asm`, and (3) structural grammar of canonical `.ocl` contracts (canonical byte recognition requires `lang/ode_canon.py`). Every nonterminal appearing on any right-hand side below is defined in this appendix (verified mechanically by `paper/test_paper.py`).]

#listing(label: "Lexical rules and Dialect 1 — Authored High-Level .ode top-level declarations (syntactic superset; static type/operand checks follow)", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "// Lexical tokens (comments `//` to end of line; whitespace separates tokens outside raw `asm`;
// reserved statement/decl keywords are defined by lang/ode_unified.py; clause words like `step`/`out`/`in`/`below` are contextual)
IDENT        ::= [A-Za-z_][A-Za-z0-9_]*        // excluding reserved statement/decl keywords
LABEL        ::= '@' [A-Za-z_][A-Za-z0-9_]*    // label token (may reuse keyword stems, e.g. @loop)
NL           ::= '\\n'                         // line terminator inside raw `asm` blocks
INT          ::= [0-9]+ | '0x' [0-9A-Fa-f]+
STRING       ::= '\"' [^\"\\n]* '\"'
REG          ::= IDENT                         // target architectural GPR or `reg`-bound alias
VREG         ::= ('xmm'|'ymm'|'zmm') [0-9]+ | ('v'|'q') [0-9]+
FLAG_COND    ::= 'e'|'ne'|'b'|'ae'|'be'|'a'|'eq'|'hs'|'lo'|'hi'|'ls'|'lt'|'ge'|'gt'|'le'
ASM_MNEM     ::= IDENT ('.' [A-Za-z0-9]+)*     // e.g. mov, b.hs, b.ne, add.4s
ASM_INSN     ::= ASM_MNEM (asm_op (',' asm_op)*)?  // row in core/x86.tab or arm64/arm64.tab
asm_op       ::= REG | VREG | INT | LABEL | mem_size? '[' asm_addr ']'
mem_size     ::= ('byte' | 'word' | 'dword' | 'qword' | 'xmmword' | 'zmmword') 'ptr'
asm_addr     ::= REG ((',' | '+' | '-') (REG | INT | '#' IDENT))*

// Lists & qualified names
qident       ::= IDENT ('.' IDENT)?
id_list      ::= IDENT (',' IDENT)*
iparam_list  ::= iparam (',' iparam)*
fparam_list  ::= fparam (',' fparam)*
expr_list    ::= expr (',' expr)*
sexpr_list   ::= sexpr (',' sexpr)*

// Dialect 1 — Top-level authored .ode file
file         ::= ( use_decl | const_decl | layout_decl | sequence_decl
                 | def_decl | inline_fn | fn_decl )*
use_decl     ::= 'use' IDENT '=' STRING
const_decl   ::= 'const' IDENT '=' sexpr
layout_decl  ::= 'layout' IDENT INT '{' field (',' field)* '}'
field        ::= IDENT ':' INT ('bytes' | 'u32')
sequence_decl::= 'sequence' IDENT '(' id_list ')' '{' sexpr ';' sexpr '}'
def_decl     ::= 'def' IDENT '(' id_list? ')' '{' sexpr '}'

inline_fn    ::= 'inline' 'fn' IDENT ('for' target_spec)? '(' iparam_list? ')'
                 ('->' val_type)? clause* ( '{' hl_stmt* '}' | inline_arm+ )
iparam       ::= ('var' | 'const')? IDENT (':' param_type)?
inline_arm   ::= 'for' target_spec '{' hl_stmt* '}'

fn_decl      ::= 'fn' IDENT '(' fparam_list? ')' ('->' val_type)?
                 clause* budget_blk? ( '{' hl_stmt* '}' | '{' target_blk+ '}' | target_blk+ )
fparam       ::= ('stack' ('(' arch ')')?)? IDENT ':' param_type
param_type   ::= val_type | (INT | IDENT) 'bytes' | INT 'u32'
val_type     ::= 'u64' | 'u32' | 'u8' | 'number' | 'u32x4' | 'u32x16'
arch         ::= 'x86_64' | 'arm64'
target_spec  ::= arch (':' IDENT)?

spred        ::= scond | sexpr
clause       ::= 'requires' spred (',' spred)*
               | 'ensures' target_lhs '=' sexpr | 'ensures' scond
               | 'writes' IDENT | 'returns' sexpr ('below' sexpr)?
               | 'needs' IDENT | 'decreases' sexpr | 'stack' sexpr
               | 'trace depends on' ('nothing' | sexpr_list)
               | 'result depends on' ('nothing' | sexpr_list)
target_lhs   ::= IDENT ('[' sexpr? '..' sexpr? ']' | '[' sexpr ']')?
budget_blk   ::= 'budget' '{' (IDENT INT)* '}'
// Contracted `fn` signatures admit only scalar (`u64`/`number`/`u32`/`u8`), `bytes`, and `u32` word-run params; `u32x4`/`u32x16` are local/`inline fn` only.
// `target_blk` shows explicit `asm`; legacy raw target blocks without `asm` remain accepted via mode detection in lang/ode_unified.py.
target_blk   ::= 'for' target_spec tgt_meta '{' hl_stmt* '}'
               | 'for' target_spec 'asm' tgt_meta '{' asm_line* '}'
tgt_meta     ::= ('needs' IDENT)* ('calling' '{' calling_clause* '}')?
                 ('stack' sexpr)? ('requires' spred (',' spred)*)?
calling_clause ::= 'in' reg_bind (',' reg_bind)* | 'out' '=' REG
               | 'preserves' REG (',' REG)* | 'preserves_vec' VREG (',' VREG)*
reg_bind     ::= IDENT '=' REG")
]

#listing(label: "Dialect 1 — Statements, code expressions, and pure specification expressions", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "hl_stmt      ::= ('let' | 'var') IDENT (':' val_type)? ':=' expr
               | 'stack' ('(' arch ')')? ('let' | 'var') IDENT (':' val_type)? ':=' expr
               | 'stack' ('(' arch ')')? id_list
               | 'buf' IDENT '[' INT ']' ('align' INT)?
               | lvalue assign_op expr | qident '(' expr_list? ')'
               | '{' hl_stmt* '}' | if_stmt
               | 'while' cond loop_clause* '{' hl_stmt* '}'
               | 'for' IDENT 'in' expr '..' expr ('step' INT)? loop_clause* '{' hl_stmt* '}'
               | 'unroll' IDENT 'in' const_i '..' const_i ('step' INT)? '{' hl_stmt* '}'
               | 'for' IDENT 'in' const_i '..' const_i ('step' INT)? 'unroll' '{' hl_stmt* '}'
               | 'join' 'maintains' spred (',' spred)*
               | 'break' | 'continue' | 'return' expr?
if_stmt      ::= 'if' cond '{' hl_stmt* '}' ('else' (if_stmt | '{' hl_stmt* '}'))?
const_i      ::= INT | IDENT
assign_op    ::= ':=' | '+=' | '-=' | '+%=' | '-%=' | '&=' | '|=' | '^=' | '<<=' | '>>='
lvalue       ::= IDENT | IDENT '[' expr ']' | IDENT '.' width_m '(' expr ')'
width_m      ::= 'u32' | 'u64' | 'u32x4' | 'u32x16'
loop_clause  ::= 'maintains' spred (',' spred)*
               | 'writes' IDENT '[' ('..' sexpr | sexpr '..') ']' '=' qident '(' sexpr_list? ')'
               | 'decreases' sexpr

expr         ::= INT | qident | IDENT '[' expr ']' | IDENT '.' width_m '(' expr ')'
               | 'select' '(' cmp ',' expr ',' expr ')' | qident '(' expr_list? ')'
               | expr binop expr | '(' expr ')'
binop        ::= '+' | '-' | '+%' | '-%' | '*' | '&' | '|' | '^' | '<<' | '>>'
cond         ::= cmp | cond '&&' cond | cond '||' cond | '!' cond | '(' cond ')'
cmp          ::= expr ('==' | '!=' | '<' | '<=' | '>' | '>=') expr

sexpr        ::= INT | qident | sexpr '[' sexpr ']' | sexpr '[' sexpr? '..' sexpr? ']'
               | sexpr '.' IDENT | '[' sexpr_list? ']'
               | '[' sexpr 'for' IDENT 'in' sexpr '..' sexpr ']'
               | '{' (IDENT ':' sexpr) (',' IDENT ':' sexpr)* '}' | qident '(' sexpr_list? ')'
               | 'if' scond 'then' sexpr 'else' sexpr | sexpr sbinop sexpr | '(' sexpr ')'
sbinop       ::= '+' | '-' | '*' | '/' | '%' | '&' | '|' | '^' | '>>' | '>>>' | '++'
scond        ::= sexpr ('==' | '!=' | '<' | '<=' | '>' | '>=') sexpr
               | scond '&&' scond | scond '||' scond | '!' scond | '(' scond ')'")
]

#listing(label: "Dialect 2 (raw asm) and Dialect 3 (canonical .ocl; emitter: lang/ode_canon.py)", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "// Dialect 2 — Raw assembly lines inside `for <arch> asm { ... }` (blank/comment lines ignored)
asm_line     ::= NL | asm_stmt NL
asm_stmt     ::= 'reg' reg_bind (',' reg_bind)*
               | 'frame' '{' NL? (IDENT ':' INT NL?)* '}'
               | 'place' '{' NL? (place_item NL?)* '}' | LABEL ':'
               | 'unroll' IDENT 'in' const_i '..' const_i ('step' INT)? '{' asm_line* '}'
               | 'loop' '{' asm_line* '}'
               | 'if' FLAG_COND '{' asm_line* '}' ('else' '{' asm_line* '}')?
               | REG ':=' (REG | INT) | ASM_INSN
place_item   ::= 'name' IDENT '=' REG | 'slot' IDENT '=' INT | 'fact' spred
               | 'keep' REG+ | 'keep_slot' INT+ | 'keep_vec' VREG+
               | 'wrote' IDENT '[' ('..' sexpr | sexpr '..') ']' '=' sexpr
               | 'lane' IDENT VREG+ '=' sexpr 'after' sexpr | 'decreases' sexpr

// Dialect 3 — Structural grammar of canonical .ocl (exact byte emitter: lang/ode_canon.py)
ocl_file     ::= ocl_top* 'contract' '(' ocl_param_list? ')' '{' ocl_clause* '}'
ocl_top      ::= 'const' OCL_C '=' sexpr | 'def' OCL_F '(' ocl_p_list? ')' '{' sexpr '}'
               | 'layout' OCL_L INT '{' field (',' field)* '}'
               | 'sequence' OCL_S '(' ocl_p_list ')' '{' sexpr ';' sexpr '}'
ocl_param_list ::= ocl_param (',' ocl_param)*
ocl_p_list   ::= OCL_P (',' OCL_P)*
ocl_param    ::= OCL_A ':' ('number' | (INT | OCL_A) 'bytes' | INT 'u32')
ocl_clause   ::= 'requires' spred | 'returns' sexpr ('below' sexpr)?
               | 'ensures' target_lhs '=' sexpr | 'ensures' scond | 'writes' OCL_A
               | 'trace depends on' sexpr_list | 'result depends on' sexpr_list
               | 'decreases' sexpr | 'needs' IDENT | 'stack' sexpr
OCL_C        ::= 'C' [0-9]+
OCL_L        ::= 'L' [0-9]+
OCL_S        ::= 'S' [0-9]+
OCL_F        ::= 'f' [0-9]+
OCL_P        ::= 'p' [0-9]+
OCL_A        ::= 'a' [0-9]+")
]

#heading(level: 1, numbering: none)[References]

#block(width: 6.80in)[
  #set text(size: 8.1pt, fill: charcoal)
  #set par(justify: false, leading: 0.46em, spacing: 0.24em)
  - M. S. Miller (2006). _Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control._ PhD thesis, Johns Hopkins University (Section 5.1, reliance sets).
  - J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn (2020). _BLAKE3: one function, fast everywhere._ Specification and reference `blake3` crate.
  - L. de Moura and S. Ullrich (2021). _The Lean 4 Theorem Prover and Programming Language._ CADE-28.
  - Google DeepMind (2025). _arm64-semantics_ (Lean 4 formal AArch64 ISA specification in `google-deepmind/code-verification`).
  - D. Thaler, ed. (2024). _BPF Instruction Set Architecture (ISA)._ IETF RFC 9669.
]
