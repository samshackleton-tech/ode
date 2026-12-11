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
#let az_fn_pos = az.position("extern \"C\" fn all_zero(")
#let az_body_pos = az_fn_pos + az.slice(az_fn_pos).position("\n{\n")
#let az_contract = az.slice(0, az_body_pos).trim(at: end)
#let az_x86 = dedent4(az.slice(az.position("    for x86_64 asm {"), az.position("    for arm64 asm {")).trim(at: end))
#let az_arm = dedent4(az.slice(az.position("    for arm64 asm {")).trim(at: end).slice(0, -2).trim(at: end))

#let quad = read("examples/quad.ode")
#let quad_from_step = quad.slice(quad.position("fn step("))
#let step_x86 = quad_from_step.slice(0, quad_from_step.position("    for arm64 calling {")).trim(at: end) + "\n    // ... for arm64 calling { ... } asm { ... }\n}"
#let quad_x86 = quad.slice(quad.position("extern \"C\" fn quad("), quad.position("    for arm64 stack(16) asm {")).trim(at: end) + "\n    // ... for arm64 stack(16) asm { ... }\n}"

#let xxh_contract = read("/std/xxh64.ode")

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
          [#text(size: 7.6pt, fill: muted)[Object-code Direct Evidence · Language Report]],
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

#show raw: set text(ligatures: false)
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
    #text(font: "Palatino", size: 7.5pt, fill: if strong { ink } else { slate }, weight: "bold", tracking: 0.03em)[#label]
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

#let booktable(num, title, columns: auto, align: left, size: 8.1pt, y_inset: 4.2pt, breakable: true, header, ..rows) = block(width: 6.80in, breakable: breakable, above: 0.95em, below: 0.90em)[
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
*Exact scope of `shown` (object-file boundary).* When `ode audit` prints `shown`, concluding that a relocatable ELF64 object `.o` satisfies an ordered specification rests on three distinct premises:
+ *Verifier soundness:* if a sound verifier accepts a decoded `.statement` and `.proof` (`shown`), then those decoded instructions satisfy the statement's contract under the instruction-table semantics (_accepted implies conforming_).
+ *Front-end binding (relied on, not Lean-proved):* the shared Python front end (`ode audit`) enforces the accepted ELF64 subset and 100% `.text` coverage, resolves the active canonical contract `C` (embedded `.ode.ocl` matching `ode_<BLAKE3(C)>`, or `--contract FILE`), rejects disallowed symbol bindings and undefined symbols, binds the sole exported `STT_FUNC` symbol and every relocated local helper call to `.statement`, and decodes every `.text` byte via `core/x86.tab` or `arm64/arm64.tab` plus validated NOP padding.
+ *Release expectation:* only match mode (`--expect-contract` or `--contract`) binds `C` to Bob's independently ordered contract alongside `TARGET` and `ABI`.

`ode audit`'s guarantee *ends at the relocatable `.o` object*. Linking `.o` into an executable additionally relies on the linker and OS loader (faithful mapped spans, direct in-range `.text` relocations without PLT stubs or veneers, entry resolution, and W^X permissions). `shown` never rules out omissions in the contract itself, wraparound on explicitly wrapping operations (`+%`/`-%`), post-link edits, or microarchitectural channels outside the architectural trace.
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
A contract separates *caller duties* (`requires`, `needs`, `stack`, valid disjoint capabilities `&T`/`&out T`/`&mut T`, C ABI at `extern "C"` entry) from *callee guarantees* (`ensures`, termination via `decreases`, `trace` visibility types, restored callee-saved state). All explicit clauses and inferred resource bounds enter canonical `.ocl`.

*4. Two instruction sets under one verification model.*
Ode targets x86-64 and AArch64 under one contract model and two independent verifier implementations. Because canonical `.ocl` strips private register assignments and `frame(arch)` stack hints, x86-64 and AArch64 implementations with *identical canonical contracts* (same `spec fn` definitions, signatures, preconditions, postconditions, `trace` types, `needs`, and `stack`, as in `all_zero`) produce identical canonical bytes and therefore the exact same 52-character BLAKE3-256 identifier. Whenever two targets differ in an emitted clause, signature, or reachable definition (`stack(8)` vs `stack(16)`, `needs(avx)`, or different alignment), their canonical bytes—and, subject to BLAKE3 collision resistance, their identifiers—differ (section 2.2); target ISA, ABI, and deployment checks remain independent of the ID.

// ============================================================================
// 2. Specifications, numeric domains, and canonical contracts
// ============================================================================

= Specifications, Value Domains, and Canonical Contracts

To audit a binary without reading its instructions, Bob needs a mathematical specification distinct from fixed-width machine operations. Ode 2.0 stratifies pure mathematical values in `spec fn` equations (`Ode-Spec`) from fixed-width total machine code (`fn`, `Ode-Total`), and defines the exact injection between them.

#block(breakable: false)[
  Consider `all_zero`: given `a: &[trace u8]`, it returns `true` (`1`) if every byte is zero (`[0, 0]` → `true`; `[0, 7]` → `false`; `[]` → `true`), and may stop early on the first nonzero byte.
  #listing(label: "Authored .ode — paper/examples/all_zero.ode (specification and contract)")[#raw(az_contract, block: true)]
]

The two `spec fn` blocks are pure mathematics. For `0 <= at <= a.len`—established from the entry call `zero_from(a, 0)` because `at` advances by `1` only while `at < a.len`—`zero_from(a, at)` returns `true` when all remaining bytes are zero and `false` otherwise, decreasing `a.len - at` on each step. The `extern "C" fn` block binds that specification to machine code: `a: &[trace u8]` pairs a readable byte slice with its length (`a.len`, passed as an unsigned 64-bit register) and marks its bytes `trace`-visible to allow early exit, `ensures result == zeros(a)` states the return value, and `stack(0)` promises zero local stack frame beyond the caller's return slot.

== Value Domains, Machine Types, and Operator Semantics

Table 1 separates mathematical specification carriers (`spec fn`) from machine-code value types (`fn`) and states the domain, arithmetic, and evaluation rules for each.

#booktable(
  1, "Value domains, machine carriers, and operator rules",
  columns: (1.02in, 1.38in, 2.15in, 2.25in),
  size: 7.9pt,
  ([Carrier / type], [Domain & injection], [Operators & definedness], [Code lowering & proof notes]),
  [`nat` / `bool` (spec)], [Exact non-negative integers ($0, 1, 2, ...$); `bool` = $\{0, 1\}$], [`+`, `*` exact; `a - b` defined only for `a >= b`; `/` and `%` require divisor $> 0$; exact bitwise `&`, `|`, `^`.], [Not a runtime storage type (`bool` lowers to `0`/`1` in a GPR); machine `u64`/`u32`/`u16`/`u8` inject into `nat` with their width bounds.],
  [`u8`, `u16`, `u32`, `u64` (spec & code)], [Fixed-width unsigned integers $[0, 2^w)$, plus range refinements `u64<lo..hi>` / `u64<lo..=hi>`], [Exact `+`, `-`, `* K` prove no 64-bit overflow; modular `+%`, `-%`, `*%` wrap identically mod $2^w$ in both `spec fn` and `fn`; `&`, `|`, `^`, const `<< k`/`>> k`, and 32-bit word rotate `>>>` (`lo`/`hi` split `u64`).], [Permitted as params, returns, `let`/`var`, `frame`/`frame(arch)` locals, and `struct` fields. Narrow/refined types emit automatic range preconditions, loop/join invariants, and return checks.],
  [`&T`, `&out T`, `&mut T` capabilities], [Shared read-only `&[T]`/`&[T; N]`/`&Struct`, exclusive write-only `&out`, exclusive in-out `&mut`], [`a.len`, `a[i]` ($0 <= i < a."len"$), `a[lo..hi]`, `[e for i in a..b]`, `s.field`, strided `le_bytes(w, xs)`, and automatic disjointness for `&out`/`&mut`.], [Static capability & aliasing pass plus verifier-checked disjointness; `[Struct; N]` lowers to Structure-of-Arrays (SoA) strided runs.],
  [`u32x4`, `u32x16` (code)], [4 or 16 lanes of 32-bit unsigned words], [Per-lane modular `+%`, `^`, `&`, `|`, const `<< k`/`>> k` ($0 <= k < 32$), shuffles and crypto intrinsics (`std/vec.ode`).], [`u32x4` on `xmm`/`v` and `frame` locals; `u32x16` on x86-64 `zmm`. Live vector registers survive `join` and loops via `keep_vec`.],
  [`select(cmp, t, f)` (code)], [Branchless scalar selection (`cmp` is one comparison)], [*Eager evaluation:* both `t` and `f` evaluate before selection—both arms must meet their ordinary obligations (in-bounds accesses, valid shifts, exact arithmetic bounds, and trace policy; calls are disallowed inside `select`).], [Lowers to `cmp` + `cmov*` (`x86_64`) or `csel` (`arm64`). Intended for branchless selection between values kept out of the trace.],
)

*Spec typing, definedness, and operator precedence.* Every `spec fn` is statically typed and total (requiring a `decreases` measure on recursive definitions); `a / b` is floor division and `a % b` is its non-negative remainder (both requiring `b > 0`), `a - b` on `nat` requires `a >= b`, and `a[i]` requires `0 <= i < a.len`. Precedence (high to low, left-associative within binary levels; chained comparisons such as `a < b < c` are rejected): call/index/field, unary `!`/`~`/`-`, `* *% / %`, `+ - +% -%`, `<< >> >>>`, `&`, `^`, `|`, relational comparisons (`== != < <= > >=`, non-associative), `&&`, `||`. Three punctuation roles remain strictly distinct: `=` binds immutable definitions (`const`, `type`, `spec fn`, `let`), `:=` mutates (`var`, assignment, buffer store), and `==` tests equality everywhere including `ensures` and `invariant`.

== Canonical-Text Contract Identifiers

Author-chosen names and comments can mislead an auditor past a missing condition. `ode canon` produces a canonical Ode 2.0 `.ocl` text stripped of comments, unreachable definitions, hardware register clauses, `frame(arch)` hints, and author names (numbering contract arguments `a0, a1, ...` in signature order, and numbering reachable `const`/`spec fn` definitions `C0..`, `f0..` and their local parameters in deterministic first-mention traversal order).

#fig(
  2,
  "figures/fig2-canon.svg",
  "From authored .ode contract to canonical .ocl text and BLAKE3-256 identifier",
  [Left: authored contract from `all_zero.ode`. Center: canonical `.ocl` emitted by `ode canon`. Right: 52-character lowercase unpadded RFC 4648 base-32 BLAKE3-256 digest (`a–z`, `2–7`) and optional display glossary.],
)

The 52-character BLAKE3-256 digest (O'Connor et al., 2020) is a *canonical-text identifier*, not a semantic-equivalence decision procedure: consistently renaming constants (`C0..`), `spec fn`s (`f0..`), or parameters (`a0..`), or splitting identical definitions across `use` modules yields identical canonical `.ocl` bytes and therefore the same digest, whereas distinct canonical `.ocl` bytes yield distinct digests subject to BLAKE3 collision resistance. By contrast, `ode hash <file.ode>` hashes the raw bytes of a module source file (including comments) for content-addressed `use` imports. Table 2 specifies field by field what enters `.ode.ocl` and its identifier versus what is stripped.

#booktable(
  2, "Field-by-field canonicalization: what enters .ode.ocl and the 52-char BLAKE3 identifier",
  columns: (1.55in, 1.05in, 4.20in),
  size: 8.0pt,
  ([Contract / source item], [Enters ID?], [Effect on canonical `.ocl` and caller contract]),
  [Reachable `const` / `spec fn`], [*Yes*], [Inlined across `use` imports, stripped of comments, alpha-renamed (`C0`, `f0`, `a0`, `v0`, ...); unreachable defs dropped.],
  [Parameters, capabilities & `trace`], [*Yes*], [Typed slots `a0: &[trace u8]`, `a0: &out [u32; 4]`, `a0: u64<0..100000>`, return type `-> trace bool`, etc.],
  [`requires` & `ensures`], [*Yes*], [Every precondition, postcondition (`ensures result == ...`, `ensures out == ...`), and `reveal` clause is hashed into `.ode.ocl`.],
  [`decreases`, `needs`, `stack`], [*Yes*], [Required CPU extensions (`needs(...)`) and stack bound (`stack(...)`, explicit or compiler-inferred) are caller duties; `decreases` records recursive termination. Implementation changes that alter inferred `stack` or `needs` change `.ode.ocl` and its ID.],
  [Author names & comments], [No], [Stripped; optional display glossaries map `f0`/`a0` back to names without affecting the hash.],
  [`calling { ... }`, `proto`/`mixin`/`fix`, `inline fn`], [No], [Private register manifests (`calling { preserves_all }` or custom regs) and compile-time staging are erased before `.ocl`.],
  [`for <arch>` body, `frame`/`frame(arch)`, `budget`], [No], [Implementation instructions, stack-slot placement hints, and static speed budgets never enter `.ode.ocl` directly (only inferred `stack`/`needs` obligations do).],
)

#block(width: 4.50in, breakable: false)[
  #set par(justify: false)
  *Canonical serializer (`lang/ode_canon.py`):*\
  BLAKE3 `diufeldndnq2337xux5hfgtourv4wovzfgurziivupdub7gwlsta`
]
That immutable reference serializer is normative for exact byte layout; Appendix B Dialect 3 gives a structural superset grammar, not a standalone canonical-byte recognizer. Canonical validation proceeds in three steps: (1) parse the `.ode.ocl` text via the single Ode 2.0 parser (`lang/ode2_parse.py`), (2) verify well-formedness and byte-for-byte equality against `ode_canon.py`'s canonical emission (UTF-8, LF `\n`, single trailing `\n`, 4-space indentation, `\n\n` between blocks, zero comments, decimal integer literals), and (3) hash those original equal bytes verbatim (never silently re-normalizing). Parameters number `a0, a1, ...` in signature order (`contract ()` for zero parameters), retaining exact Ode 2.0 capability, width, range, and `trace` types. Reachable definitions (`C0..`, `f0..`) are numbered in first-mention traversal order and emitted in *dependency-first order*. Contract clauses emit in fixed canonical order: `requires`, `ensures`, `reveal`, `needs(...)`, `decreases`, `stack(...)`.

#booktable(
  3, "Canonicalization vectors (literal UTF-8 .ocl with single trailing LF for id_u8 & magic; comparative IDs for all_zero & quad)",
  columns: (1.50in, 2.60in, 2.70in),
  size: 7.45pt,
  ([Source / target], [Literal `.ocl` (+ trailing LF) or summary], [Exact 52-char BLAKE3-256 ID]),
  [`all_zero` (`x86_64` & `arm64`)], [Complete literal `.ocl` in Figure 2 (`stack(0)`, shared across both targets and both raw/portable implementations).], [#raw(F.all_zero.id)],
  [`spec fn id8(x: u8)->u8{x}` + `fn id_u8(x: u8)->u8` (107 B incl. LF)], [#raw(block: true, "spec fn f0(a0: u8) -> u8\n{\n    a0\n}\n\ncontract (a0: u8) -> u8 {\n    ensures result == f0(a0)\n    stack(0)\n}")], [`tjfssbgkfz3nxgfkdf3q6sawodkxrfg65svlkpqab2eshvvqh34q`],
  [`fn magic()->u64 ensures result == 42` (61 B incl. LF)], [#raw(block: true, "contract () -> u64 {\n    ensures result == 42\n    stack(0)\n}")], [`zgqlfan4pwaubyhttpubmhhkjugscqowz5ktm35ysx6sxfjp5mdq`],
  [`quad` (`quad.ode`, `x86_64`)], [Comparative ID summary: `a0: u64<0..100000>`, `a1: u64<0..100000>`, `stack(8)`.], [#raw(F.quad.x86_64_id)],
  [`quad` (`quad.ode`, `arm64`)], [Comparative ID summary: `a0: u64<0..100000>`, `a1: u64<0..100000>`, `stack(16)`.], [#raw(F.quad.arm64_id)],
)

// ============================================================================
// 3. Memory, Stack, and Trace Semantics
// ============================================================================

= Memory Permissions, Stack Accounting, and Trace Policies

#block(breakable: false)[
For a valid entry state as defined in §§3.2 and 5 (satisfying `Loaded pieces`, `c.clear`, ABI entry register/alignment predicates, and OS-enabled vector state for any declared `needs`), a verified contract establishes an if–then guarantee: *if* the caller satisfies every `requires` clause, passes valid disjoint memory capabilities matching the permission rules below, provides at least the declared `stack` bytes, and executes on a processor supporting every declared `needs` extension, *then* the function terminates, satisfies every `ensures` postcondition, writes only to permitted outputs and its stack frame, restores callee-saved registers and the stack pointer, and exhibits an architectural trace permitted by its `trace` types.
]

== Memory Permissions, Aliasing, and Stack Accounting

A machine pointer carries no length and no ownership. Ode 2.0 pairs every pointer parameter with an explicit capability and length (`&[T]` slice, `&[T; N]` fixed array, `&out [T; N]` write-only output, `&mut [T; N]` exclusive in-out, or `&Struct` / `&mut Struct`). Below is a complete reusable constant-time module (`std/xxh64.ode`) illustrating `*%`, `+%`, `stack(32)`, and `calling { preserves_all }`:

#listing(label: "Standard library module — std/xxh64.ode")[#raw(xxh_contract, block: true)]

Table 4 defines capability permission modes purely from the contract text, implicit versus explicit disjointness, little-endian access widths, and stack-budget equations.

#booktable(
  4, "Memory permission modes, aliasing, access widths, and stack-budget equations",
  columns: (1.42in, 5.38in),
  size: 7.9pt,
  ([Rule category], [Exact specification (marking verifier rule vs. prover/hardware restriction)]),
  [*Capability modes* (from signature)], [*Shared read-only (`&T`):* readable on `[p, p + len)` (empty if `len == 0`), may alias other `&` references. *Write-only (`&out T`):* exclusive output whose bytes cannot be read (`ensures out == E` fixes final contents; a callee may both fill `&out` and return a scalar value). *In-out (`&mut T`, strong update `&mut T ~> U`):* exclusive read/write; entry words are readable until overwritten, then verified `wroteW` words are readable; sub-slice lending (Figure 3) preserves all bytes outside `[base + lo, base + hi)`.],
  [*Disjointness & valid address bounds* (`Contract.pre`)], [*Implicit entry validity:* every region lies below $2^64$ (`base + len <= 2^64`) and is disjoint from `[rsp - stack, rsp + ret_slot)`; every exclusive (`&out`/`&mut`) capability is automatically pairwise disjoint from every other parameter capability, `.text`, and `.rodata`. *Explicit `requires disjoint(a, b, G)`* ($G > 0$, typically 64, 128, or 4096) adds granule separation: `(a + i) / G != (b + j) / G` for all valid `i, j`.],
  [*Access widths & byte order*], [All multibyte loads/stores (`u16`, `u32`, `u64`, `u32x4`, `u32x16`) are *little-endian*; uniform strided runs `(off, len, elemBytes)` with `elemBytes in {1, 2, 4, 8}` model `[u8; N]`, `[u16; N]`, `[u32; N]`, `[u64; N]`, and SoA `[Struct; N]` directly via `le_bytes(elemBytes, list)`. *Hardware:* `vmovntdq` requires verified 16 B/64 B alignment; `vmovdqu`/`ldr q` are unaligned.],
  [*Stack-capacity equations* (`stack(E)`) & `.rodata`], [Counts byte capacity below this function's entry `rsp`/`sp` (excluding the incoming x86-64 return slot; each outgoing ordinary x86-64 call charges `ret_slot = 8`, whereas on AArch64 `ret_slot = 0`). Stack *alignment* is a separate per-edge congruence rule (section 5, Table 6). Four capacity equations:\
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

Ode models the architectural _trace_ of a run: the exact sequence of instruction addresses executed and memory addresses accessed (including software prefetch addresses via `prefetch_l1`/`prefetch_nta`) as defined by the instruction tables.

#with_rubric(
  "Model boundary",
  [Equal architectural traces rule out control-flow branches and cache-line addresses depending on inputs kept out of the trace. Speculative execution, power draw, and variable arithmetic latency lie outside the architectural model.],
)[
  *Two separate theorems (`SoundTop.lean`).* First, *single-run functional correctness and termination* (`verify_all`): for any linked program `p` and contract accepted by `verdictAll` (`shown`), and any valid entry state `s0` satisfying `Loaded pieces` (all `.rodata` pieces mapped), `c.clear world pieces` (code/data disjoint from frames and outputs), and `c.pre p` (contract preconditions, valid disjoint buffers, stack headroom, and ABI entry predicates), `s0` terminates in a return state meeting `ensures`, preserving callee-saved registers and memory outside declared outputs. Second, *two-run relational trace equality* (`verify_all_trace`): for any linked program `p` and contract accepted by `verdictAll` (`shown`), and any two valid entry states `a, b` satisfying the same entry predicates plus `c.traceAgree defs a b`—agreeing on fixed entry state (entry `rip`, `.rodata` bases `data`, initial `trace`, stack pointer `rsp`/`sp`, return address `[rsp..rsp+8)` on x86-64 / `x30` on AArch64, buffer pointers, slice lengths) and every `trace`-marked input or `reveal` expression—any two plain terminating runs `EndsP` from `a.plain` and `b.plain` emit identical architectural traces (`a'.trace = b'.trace`).
]

The verifier enforces a *sufficient per-instruction taint rule* that implies `verify_all_trace`: every branch condition and every computed memory address must depend only on values allowed in the trace (Table 5). Slice lengths (`a.len` for `a: &[T]`) are automatically `trace`-visible at both entry and call boundaries.

#booktable(
  5, "Trace-visibility classification (two-run theorem vs. sufficient checking rule)",
  columns: (1.50in, 2.55in, 2.75in),
  size: 7.9pt,
  ([Category], [Implicitly / explicitly allowed in trace], [Notes & example]),
  [*Fixed machine state (`traceAgree`)*], [Entry `rip`, `.rodata` bases `data`, initial `trace`, `rsp`/`sp`, return address (`[rsp..rsp+8)`/`x30`), entry buffer pointers, and slice lengths (`a.len`).], [Equal across the two entry states in `traceAgree` and automatically allowed in the instruction taint rule at both entry and call boundaries.],
  [*`trace`-typed scalars & buffers*], [Any parameter typed `trace T` (`k: trace u64`, `a: &[trace u8]`), plus local stack arrays filled by a callee whose inputs are all `trace`-visible.], [Default (no `trace` modifier): neither scalar values nor buffer bytes may influence any branch or memory address.],
  [*Computed disclosure (`reveal`)*], [A pure contract expression listed in `reveal expr`, e.g., `reveal same_ct(want, tag)`.], [Bounds information flow to the named predicate (e.g., permitting control flow to depend on match/mismatch without disclosing `tag` bytes).],
)

// ============================================================================
// 4. Writing Code
// ============================================================================

= Writing Code

An `.ode` file is a closed local namespace containing pure specifications (`const`, `type`, `struct`, `spec fn`), compile-time staging (`proto`, `mixin`, `module = fix(...)`, `inline fn`), and verified functions (`fn`, `extern "C" fn`). Each `fn` states its contract followed by either a single portable Ode 2.0 body `{ ... }` or target blocks `for x86_64 ... { ... }` and `for arm64 ... { ... }`. Cross-module imports use `use alias = "DIGEST"`, where the 52-char BLAKE3-256 digest resolves either a `.ode` source module (`ode hash`) or a separately compiled, audited contracted library (`.o` + `.proof` whose embedded `.ode.ocl` hashes to `DIGEST`); `std/` (`vec.ode`, `bytes.ode`, `int.ode`, `xxh64.ode`) is included in the default hash-matched store.

== High-Level Ode 2.0 and Raw Assembly Target Blocks

Ode 2.0 lowers deterministically in written statement order directly to exact machine instructions with zero hidden register spills:

- *Explicit registers, typed stack frames, and Post-ABI calls:* `let x = e` and `var i: u64 := 0` (supporting `u8`, `u16`, `u32`, `u64`, `bool`, `u32x4`, `u32x16`, and flat `struct`s) bind hardware registers released at lexical `{ ... }` exit and after a parameter's last use. Explicit stack storage uses `frame` or `frame(x86_64)` on `let`/`var` (allocating typed stack slots on the named target and registers on the other, stripped from `.ocl`) and `var tmp: [T; N]` for local arrays (`[Struct; N]` lowers to Structure-of-Arrays strided runs). Private helpers marked `calling { preserves_all }` preserve every live caller GPR across calls without hidden caller spills. Exceeding allocatable registers (`x86_64`: 12 scalar, 14 `u32x4`; `arm64`: 22 scalar, 22 `u32x4`) is refused with a concrete stack plan rather than spilled silently.
- *Orthogonal stages and control flow:* Runtime iteration uses counted `for i in lo..hi [step k] [invariant ...]` (constant `k > 0`; auto-tracking `lo <= i <= hi` and `decreases hi - i`; output prefix ranges written uniformly as `invariant out[0..i] == f(...)[0..i]`) or `while cond [invariant ...] decreases E`. Static compile-time replication uses `unroll i in lo..hi { ... }`. `proto`/`mixin`/`fix` resolve open recursion (`self`/`super`/`override`) with contravariant `needs(...)`, and contracted `inline fn`s (with `comptime` args and higher-order lambdas) expand hygienically before type checking—zero vtables, zero indirect jumps, zero verifier bloat. Acyclic `join invariant ...` merges sequential `if`/`else` diamonds while preserving prior output writes and completed ranges across the join.
- *Prover resource limits vs. language semantics:* Straight-line proof search uses a configurable prover guard `ODE_PROVE_MAX_FACTS` (default `1600` linear facts per path; set `ODE_PROVE_MAX_FACTS=0` for no cap) and reports the exact `.ode` source line when reached so the coder can place `join invariant ...` or factor a helper. Reaching this cap is a prover resource-limit diagnostic, not a language rule or proof of error.
- *Explicit raw assembly escape (`for <arch> asm`):* When a kernel requires hand-scheduled instructions from `core/x86.tab` or `arm64/arm64.tab`, mark the target block explicitly with `for x86_64 asm { ... }` or `for arm64 asm { ... }`. Raw blocks are newline-terminated and support `reg idx = rcx`, `frame { ... }`, `unroll`, `loop`/`if` on flags, `@label:`, and explicit `place { ... }` annotations (`name`, `slot`, `fact`, `decreases`, `wrote`, `keep`, `keep_slot`, `keep_vec`).

#block(breakable: false)[
  Figure 4 shows the low-level assembly target blocks of `all_zero.ode` (its portable Ode 2.0 counterpart `paper/examples/all_zero_hl.ode` lowers to 13 instructions on both targets—48 B on x86-64, 52 B on AArch64—and verifies against the exact same canonical contract). At `@loop`, bytes `[0, idx)` have already tested zero, so `zeros(a) == zero_from(a, idx)` holds and `a_len - idx` strictly decreases.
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
  #raw(block: true, "use xxh = \"cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya\"  // std/xxh64.ode")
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

#block(width: 6.80in)[
*C-ABI subset.* External C or Rust callers enter any packed `.o` export (`ode_<52>`) via a closed 64-bit scalar/pointer subset: *System V AMD64* on Linux x86-64 (up to 6 args in `rdi..r9`, return `rax`, callee-saved `rbx, rbp, r12..r15`, entry `rsp % 16 == 8` with return address at `[rsp..rsp+8)`) and *AAPCS64* on AArch64 (up to 8 args in `x0..x7`, return `x0`, callee-saved `x19..x29` and low 64 bits of `v8..v15`, platform register `x18` preserved, entry `sp % 16 == 0`, return link `x30`). Executing vector `needs` instructions (`avx`, `avx2`, `avx512`, `aes`, `sha`) additionally assumes OS-enabled vector state on the host kernel.

*Admissible signatures.* Contracted `fn` parameters admit scalar (`u64`, `u32`, `u16`, `u8`, `bool`, and refined intervals `u64<lo..hi>`), dynamic byte-slice (`&[u8]`), fixed-array (`&[T; N]`, `&out [T; N]`, `&mut [T; N]`), and struct-capability (`&Struct`, `&out Struct`, `&mut Struct`) types; contracted `fn` results admit scalar types (`0 <= ret < 2^w` in full-width `rax`/`x0`) or void. SIMD vectors (`u32x4`, `u32x16`) are permitted as local variables (`let`/`var`, `frame var`, `var tmp: [u8; 64] align(64)`) and `inline fn` parameters, never across C-ABI boundaries.

*Foreign prototypes.* System V AMD64 and AAPCS64 permit a caller with a narrow `uint8_t`/`uint32_t` prototype to leave upper register bits unspecified, whereas Ode's desugared `requires 0 <= aK <= 2^w - 1` constrains the full 64-bit incoming register. Declare every scalar parameter—including `u8`/`u32` of width `w`—and every scalar return as full-width `uint64_t` in C (`u64` in Rust `extern "C"`), holding a value in `[0, 2^w - 1]`. Pass byte regions as `const uint8_t *` / `uint8_t *` (`*const u8` / `*mut u8`) and word regions as 4-byte-aligned `const uint32_t *` / `uint32_t *` (`*const u32` / `*mut u32`).

*Two object roles.* (1) An *exported `.o`* (`ode pack`) always exports `ode_<52>` under the platform C ABI (`ode pack` refuses custom `calling` on the exported entry, and `ode audit` refuses any `.proof` override of that entry's convention; pass `--c-abi` when exporting a function also called internally); (2) *private local helpers* (`STB_LOCAL` `STT_FUNC`) verify bottom-up under their inferred or explicit `calling` convention. Mutual recursion is forbidden; only direct self-recursion with `decreases` is permitted.
]

*Common call-edge rule & separate stack alignment.* Stack *capacity* (Table 4) never implies stack *alignment* (`mod 16`); every control-transfer edge separately checks both. At every call edge (ordinary, tail, or self-recursive), the verifier checks (a) arguments in ABI registers, (b) callee `requires`, region permissions, and pairwise output disjointness, (c) callee `needs` subset of caller `needs`, and (d) callee `trace` and `result` disclosure policies permitted by the caller. The four edge kinds differ only in stack capacity and alignment, summarized in Table 6.

#booktable(
  6, "Call-edge stack capacity and mod-16 alignment rules",
  columns: (1.12in, 1.88in, 1.92in, 1.88in),
  size: 7.75pt,
  breakable: false,
  ([Call edge], [Machine & frame state], [Capacity & mod-16 alignment], [Postcondition & return]),
  [*C-ABI call* (`call`/`bl` to C entry)], [Caller saves live caller-saved regs; callee restores platform callee-saved regs.], [*Capacity:* `local + ret_slot + callee.stack <= caller.stack`.\ *Alignment:* x86-64 `rsp % 16 == 0` before `call` (callee enters at `8`); AArch64 `sp % 16 == 0` at `bl` and every `sp`-based access.], [Return bound to callee `returns`/`below`; callee `writes`/`ensures` update caller memory; bytes outside written regions remain intact.],
  [*Private Ode call* (`call`/`bl` to helper)], [Caller regs outside callee `preserves` clobbered; on AArch64 `x30` saved in frame or in a callee-preserved register (`stack 0` non-leaf callers).], [*Capacity:* `local + ret_slot + callee.stack <= caller.stack`; acyclic bottom-up order.\ *Alignment:* only what callee's frame and edges need (AArch64 `sp`-based accesses still need `sp % 16 == 0`).], [Same return and memory-update propagation as C-ABI call.],
  [*Tail jump* (`jmp`/`b`)], [`rsp`/`sp` (and AArch64 `x30`) equals entry value; every register caller promised to preserve holds its entry value and is preserved by callee.], [*Capacity:* `local == 0` at jump; `callee.stack <= caller.stack`; acyclic earlier callee.\ *Alignment:* delivers callee's entry residue directly (`rsp % 16 == 8` x86-64 C-ABI; `sp % 16 == 0` AArch64).], [Callee writable footprint subset of caller's; callee `returns`/`below`/`ensures` imply caller's postconditions directly.],
  [*Direct self-recursion* (`call`/`bl` to self)], [Same frame and register saving as ordinary call (never lowered to a self tail-jump).], [*Capacity:* requires `decreases d` (`d` must be `trace`-typed); proves `0 <= d_next < d` and `local + ret_slot + stack(d_next) <= stack(d)`.\ *Alignment:* matches recursive entry residue.], [Same postcondition and memory-update propagation as ordinary call.],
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

`ode pack` compiles `.ode` source into an ELF64 relocatable object file (`.o`, emitting `SHT_PROGBITS` `.text` with `SHF_ALLOC | SHF_EXECINSTR`, canonical `.ode.ocl` with `sh_flags = 0`, and one `STB_GLOBAL` `STT_FUNC` symbol `ode_<52-char-ID>`) and a separate `.proof` file. `ode audit` enforces the acceptance predicate in `lang/ode_audit.py` (BLAKE3 `iiqxfvju3amuhcrxov3vwb4aachhmiico52ydigpwbbjdw3pw2ya`) together with the target decoders (`kcheck/kdecode.py`, `arm64/obj.py`), structured in five checks:

1. *Container & sections:* little-endian ELF64 relocatable (`ET_REL=1`) for `EM_X86_64=62` or `EM_AARCH64=183`, `e_shentsize=64`, bounds-checked section headers, *exactly one* audited `SHT_SYMTAB` section (let its section index be `symtab_idx`, with `size % 24 == 0`), *exactly one* non-empty `.text` section (`sh_size > 0`, `SHF_WRITE` clear; `ode pack` emits `SHT_PROGBITS`, `SHF_ALLOC | SHF_EXECINSTR`), and *zero other sections with `SHF_EXECINSTR`*.
2. *No startup/teardown hooks:* *zero* sections of type `SHT_INIT_ARRAY`/`FINI_ARRAY`/`PREINIT_ARRAY` or named `.init`/`.fini`/`.init_array*`/`.fini_array*`/`.preinit_array*`/`.ctors*`/`.dtors*`.
3. *Strict symbol predicate:* every symbol in the single audited `.symtab` beyond null index `0` must satisfy `st_shndx != SHN_UNDEF` (zero undefined symbols) and `st_bind in {STB_LOCAL, STB_GLOBAL, STB_WEAK}` (every other ELF binding value is refused). Quantifying over all defined non-local symbols (`st_bind != STB_LOCAL`, `st_shndx != 0`), there must be *exactly one*—which therefore has `STB_GLOBAL` or `STB_WEAK` (`ode pack` emits `STB_GLOBAL`), must have `st_type == STT_FUNC`, and must reside in `.text`. Every non-`STT_SECTION` `STB_LOCAL` symbol in `.text` must be a uniquely named `STT_FUNC` helper matching `.proof`'s `order:`.
4. *Active canonical contract `C` (embedded vs. external profile):* *at most one* `.ode.ocl` section (`sh_flags == 0`, canonical UTF-8 validated byte-for-byte against `ode_canon.py` and hashed verbatim). When `--contract FILE` is supplied, `ode_canon.canonicalize` parses and canonicalizes the `.ocl`/`.spec` file (and requires `<ID>.ocl` filename agreement for `.ocl` files). Three valid contract-source profiles exist (if neither `.ode.ocl` nor `--contract FILE` is supplied, the object is refused): (a) *embedded-only*: `C = .ode.ocl`, and the exported symbol name must equal `ode_<BLAKE3(C)>`; (b) *embedded + `--contract FILE`*: `BLAKE3(.ode.ocl)` must equal `BLAKE3(canonical(FILE))`, `C = .ode.ocl`, and the exported symbol must equal `ode_<BLAKE3(C)>`; (c) *external-only* (stripped `.o` with no `.ode.ocl`, `--contract FILE` supplied): `C = canonical(FILE)`, its digest `BLAKE3(C)` is compared against any `--expect-contract`, and `C` is bound directly to the exported symbol's `.text` span.
5. *Decoding, exhaustive relocation domain, and `.text` coverage:* every function in `order` decodes contiguously from *function-relative* offset `0` via `core/x86.tab`/`arm64/arm64.tab`. Quantifying over *every* relocation section in the object by its `sh_info` target section index (regardless of section name): any `SHT_REL` section (`type = 9`) targeting `.text` or `.rodata`, and any `SHT_RELA` section (`type = 4`) targeting `.rodata`, is *refused*; every `SHT_RELA` section with `sh_info == text_idx` must have `sh_link == symtab_idx` (resolving strictly in the single audited `.symtab`) and `size % 24 == 0`; across the *union* of all entries from all `SHT_RELA` sections with `sh_info == text_idx`, every `.text` patch site may appear at most once (zero object-wide duplicate sites), every entry must have `r_sym < len(syms)`, and only supported relocation types are admitted: (a) *x86-64 `R_X86_64_PC32` (type `2`)* on a RIP-relative `.rodata` 32-bit displacement field at `P` inside an instruction ending at `next_pc`: referenced symbol `S` (from the audited `.symtab`) must lie in `.rodata`, its resolved `.rodata` *section offset* `S_off + A + (next_pc - P)` plus access width must fit wholly inside `.rodata`, `.rodata`'s `sh_addralign` and resolved offset must meet any aligned-load requirement, and `.statement` binds that load to that exact `.rodata` piece and offset (the final linker checks signed 32-bit range of placed `S_addr + A - P_addr`); (b) *x86-64 `R_X86_64_PLT32` (type `4`)* on a `call`/`jmp` 32-bit displacement field `P` ending at `next_pc`: requires `A == -(next_pc - P)` (i.e., `A == -4` for `rel32`, canceling PC bias so direct resolution targets `S` exactly) and binds `S` to a local `.text` `STT_FUNC` entry verified under its local contract in `.proof` (final linker verifies signed 32-bit range and direct resolution without a PLT stub); (c) *AArch64 `R_AARCH64_CALL26` (type `283`) on `bl` and `R_AARCH64_JUMP26` (type `282`) on tail `b`* at 4-byte-aligned instruction-start offset `P`: requires `A == 0`, zero encoded `imm26` placeholder, and binds `S` to a 4-byte-aligned local `.text` `STT_FUNC` entry verified under its local contract (relocations on non-call/non-tail instructions or non-instruction-start AArch64 offsets are refused; final linker verifies 4-byte alignment, signed 26-bit word range for `(S_addr - P_addr) / 4`, and direct resolution without a veneer). Sorting decoded spans by section-relative start offset (longest first at ties), the first function must start at *section-relative* `.text` offset `0`; gaps between `covered_end` and the next span, and trailing bytes after the final `covered_end`, must contain only ISA NOP padding (`0x90` bytes on x86-64; complete little-endian `0xd503201f` NOP words on AArch64); an overlapping span is accepted *only* as an instruction-aligned shared-tail secondary entry (`start` equals a decoded instruction boundary inside the enclosing span and `end == covered_end`, verified independently under its own contract, with unique instruction starts counted once).

*Front-end binding postcondition (relied on, not Lean-proved):* in every supported profile, the front end pairs the unique exported symbol's `.text` span with the active canonical contract `C` under the selected platform C ABI (refusing any `.proof` calling-convention override for that export), pairs each local helper's `.text` span and relocated call destination with its proved local contract in `.statement`, binds every relocated `.rodata` load in `.statement` to the exact resolved `.rodata` piece and section offset, and emits `C` when `--show-contract` is requested.

*Mode decision rule:* after validating CLI flags (`--glossary` without `--show-contract` exits `2`), `ode audit` selects one of three modes:
+ *Match mode* (`--expect-contract ID` or `--contract FILE`): every supplied expectation's digest must equal `BLAKE3(C)`; any mismatch always returns `refused` without falling back (`--show-contract` may accompany match mode to print `C`).
+ *Review mode* (`--show-contract` without expectation flags): prints `C` (with optional `--glossary G` display names outside the contract hash) alongside full verification.
+ *Validate-embedded mode* (no mode flags): verifies the full ELF64, decoding, and proof obligations against embedded `.ode.ocl` without checking an external expectation.

#block(breakable: false)[
  Recorded output of `ode audit` on `quad.ode` (`arm64`, 2-function bundle: 18 verified AArch64 instructions = 72 B plus 4 B of validated NOP alignment padding = 76/76 B `.text`):
  #listing(label: "Example release-gate audit invocation and output (quad.ode, arm64)", width: 6.80in, size: 6.85pt)[
    #raw(block: true, "$ ode audit quad.o --proof quad.proof --verifier both \\\n    --expect-contract zxsgvhngszzby7rb6g4rv5aczmjb57lns6h3mc546ifcup25riuq\n\nBINARY:   quad.o\n  AUDIT MODE:        match independently expected contract\n  TARGET:            arm64\n  ABI:               AAPCS64 (arm64 C ABI)\n  BLAKE3(binary):    dblsndxmxkqwqkfhavjo2i6as4tmil5sid4h2xzrney6a64eylgq\n  BLAKE3(contract):  zxsgvhngszzby7rb6g4rv5aczmjb57lns6h3mc546ifcup25riuq  (embedded .ode.ocl)\n  SYMBOL:            ode_zxsgvhngszzby7rb6g4rv5aczmjb57lns6h3mc546ifcup25riuq\n  OBLIGATIONS:       requires=2 (a0 < 100000; a1 < 100000), needs=none, stack=16\n  TRACE POLICY:      nothing\n  COVERAGE:          100% of .text (2 functions (1 exported, 1 local), 18 instructions, 76/76 B;\n                     1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)\n  FRONT END:         ELF64 + decoder (Python)\n  VERIFIERS:         odeverify (shown), verify2 (shown)\n  VERDICT:           shown")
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
  [#text(font: "Menlo", size: 7.5pt, weight: "bold", fill: charcoal)[refused with a proof]], [`check`, `refute`: `1`], [Concrete interpreter execution of the decoded instruction-table semantics on an admissible input (satisfying `requires`) disagrees with the specification.], [Whether a repaired implementation meets the contract.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[no proof found] / `refused`], [`check`, `pack`, `audit`, verifiers: `1`], [Prover failed to close an obligation (or hit `ODE_PROVE_MAX_FACTS`), or audit/verifier rejected ELF structure, `.proof`, or contract ID.], [That the machine code is wrong (a rejected proof or ID mismatch does not refute the code).],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[budget FAIL] / CLI or syntax error], [`check`, `advise`: `2`; parser / invalid CLI flags: `2`], [Syntax, type, register-allocation, or invalid CLI flag error, or an author-side `budget`/`--max-*` exceeded (even after `shown` on `check`).], [Never alters Bob's `ode audit` verdict or proves runtime performance.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[run] / sampled check], [`spec-test`: `0`; `refute` (no hit): `0`], [Specification evaluated on chosen inputs (`spec-test`), or concrete fuzzing found no counterexample in sampled cases (`refute`).], [Anything about inputs not tested (never a proof).],
)

// ============================================================================
// 7. Feasibility Evaluation and Static Advice
// ============================================================================

= Feasibility Evaluation and Static Speed Advice

To evaluate whether proof-carrying native code can match hand-written assembly on substantial routines, single-threaded BLAKE3 (default 32-byte hash mode) is implemented and dual-verified (`--verifier both`) from `.ode` source on both x86-64 and AArch64 against a 95-line canonical contract whose specification passes all 105 official test vectors via `ode spec-test` (`run`). The verified suite also covers constant-time AES-128, ChaCha20, SHA-256, RFC parsers and codecs, four bytecode VMs (including an RFC 9669 eBPF VM; Thaler, 2024), and a dual-ISA Verifier-in-Ode ELF64 auditor (full inventory in `CATALOG.md`).

== Compact Feasibility Result: Single-Threaded BLAKE3

The x86-64 BLAKE3 bundle verifies 19 functions (3,837 instructions across 1-block SSE4.1/AVX-512, 16-way, and 32-way AVX-512 kernels); the AArch64 bundle verifies 8 functions (1,891 instructions across 4 `use`-linked files with a 4-way NEON kernel). Both compare against BLAKE3-Servil and official `blake3` 1.8.7 (`GiB/s` = $2^30$ B/s; on Linux the relocatable `.o` links directly via `cc`/`cargo`, while on Apple Silicon standalone tests resolve `.rela.text` into a `MAP_JIT` mapping):

- *AMD Ryzen 7 9700X (Zen 5, x86-64 Linux; medians of 45 interleaved trials on one reserved core):* 1.28 #box[GiB/s] at 64 B (99% of BLAKE3-Servil, 160% of `blake3` 1.8.7; ablation without private/tail calls or zero-copy block access: 0.67 #box[GiB/s]; Figure 7), 2.93 #box[GiB/s] at 4 KiB (88% of BLAKE3-Servil), 14.78 #box[GiB/s] at 64 KiB (93%), 16.30 #box[GiB/s] at 256 KiB (99%, 132% of `blake3` 1.8.7), and 15.76 #box[GiB/s] at 1 MiB (98%).
- *Apple M6 (AArch64; medians of 45 interleaved trials on a shared host without core pinning):* 1.18 #box[GiB/s] at 64 B (83% of `blake3` 1.8.7), 2.28 #box[GiB/s] at 4 KiB (90% of `blake3` 1.8.7), and ~2.2 #box[GiB/s] from 16 KiB to 1 MiB (83%–85% of `blake3` 1.8.7).

#fig(
  7,
  "figures/fig6-blake3-perf.svg",
  "Single-threaded BLAKE3 throughput on AMD Ryzen 7 9700X (Zen 5, reserved core)",
  [Medians of 45 interleaved trials (categorical input sizes). Left: short-input ablation comparing Ode without private/tail calls, full Ode bundle, BLAKE3-Servil, and `blake3` 1.8.7. Right: throughput across 4 KiB–1 MiB (peak 16.30 GiB/s at 256 KiB).],
  img_width: 6.55in,
)

== Static Advice and Author-Side Budgets (`ode advise`)

Contracts govern correctness and trace policy, not cycle latency. `ode advise` inspects a target ISA (`--target x86_64` or `arm64`) under calibrated pipeline models (`--arch NAME` or `--all-archs`) and never alters emitted bytes or the `ode audit` verdict. It reports code size, instruction-cache lines, variable-to-register mapping (`--asm`), SIMD lane flow (`--lanes`), and memory hazards (`line-split`, `stlf-width`, `stride-4k-alias`). Optional `budget { max_bytes N ... }` blocks or `--max-*` limits act as author-side build gates (exit status `2` on `ode advise` or after `shown` on `ode check`).

// ============================================================================
// 8. What Bob Relies On
// ============================================================================

= What Bob Relies On

#block(width: 6.80in)[
Reliance depends on the verifier mode selected. *All three modes* share the Python ELF64-to-statement front end (`ode audit`), the instruction tables (`x86.tab`/`arm64.tab`), the BLAKE3 contract-ID computation, and—in match mode—Bob's authoritative source of `EXPECTED_ID`. After decoding:
- *Lean-only (`--verifier odeverify`):* relies on the Lean 4 kernel (`propext`, `Classical.choice`, `Quot.sound`), `Main.lean`/`Reader.lean` CLI/parser glue, and faithful compilation via `lake`.
- *Rust-only (`--verifier verify2`):* relies on `rustc` (`overflow-checks = true`) and the standalone Rust verifier (an independent alternative, *not* backed by the Lean soundness theorem).
- *Dual (`--verifier both`):* requires both binaries to answer `shown`, detecting verifier disagreements (though agreement cannot catch shared front-end or specification defects).

Table 8 summarizes the assurance split and Table 9 reports measured component sizes.
]

#booktable(
  8, "Assurance split: reliance set, machine-checked proofs, cross-checks, and boundaries",
  columns: (1.20in, 1.48in, 4.12in),
  size: 7.45pt,
  y_inset: 3.1pt,
  breakable: false,
  ([Assurance class], [Component], [Exact claim, dependency, and boundary]),
  [*Relied on*], [Shared Python front end (`ode audit`)], [Checks the accepted ELF64 subset and `.text` coverage, resolves canonical contract `C` (checking `BLAKE3(C)` against expectations in match mode and `ode_<52>` when embedded), translates contracts to `.statement`, binds spans and call edges, and decodes object bytes for both verifiers. Tested on negative controls; not Lean-proved.],
  [*Relied on*], [Instruction tables (`x86.tab`, `arm64.tab`)], [Define instruction encodings, register/memory transitions, and trace addresses (#F.tables.x86_rows x86-64 rows, #F.tables.arm64_rows AArch64 rows).],
  [*Relied on*], [Verifier build & runtime (`odeverify` / `ode-verify2`)], [For `odeverify`: Lean 4 kernel + three standard axioms, CLI/parser glue, and native build via `lake`. For `ode-verify2`: `rustc` (`overflow-checks = true`) and standalone Rust verifier without a Lean proof.],
  [*Proved relative to*], [`odeverify` soundness (`Sound*.lean`)], [Eleven machine-checked theorems (zero `sorry`) prove `verdictAll` returning `shown` implies contract correctness, termination, two-run trace equality under `traceAgree`, and result agreement on the table semantics for x86-64, AArch64, private calls, tail calls, and `keep_vec`.],
  [*Proved relative to*], [AArch64 table agreement], [#F.tables.arm64_rows_proved_agree/#F.tables.arm64_rows AArch64 table rows machine-checked in Lean 4 against Google DeepMind's `arm64-semantics`.],
  [*Cross-checked & sampled*], [Independent Rust `ode-verify2`], [Standalone Rust verifier (zero Lean or prover code shared) checking the same `.statement` and `.proof` file. Detects verifier disagreements, not shared front-end decoding errors.],
  [*Cross-checked & sampled*], [CPU sampling & Verifier-in-Ode], [Random silicon cross-tests (sampled): #F.tables.x86_rows_run_on_a_processor/#F.tables.x86_rows x86-64 and #F.tables.arm64_rows_run_on_a_processor/#F.tables.arm64_rows AArch64 rows (omits control transfer and data-address loads). A verifier written in Ode itself checks dual-ISA ELF64 bundles and refuses adversarial mutants.],
  [*Not covered*], [Out-of-model hazards], [OS calls, I/O, concurrency, dynamic allocation; microarchitectural side channels (speculation, power, variable latency); omissions in the reviewed contract; post-link edits.],
)

#v(0.5em)
#booktable(
  9, "Measured sizes of shared front end, independent verifiers, soundness proofs, and tables",
  columns: (2.15in, 1.35in, 3.30in),
  align: (left, right, left),
  size: 7.75pt,
  y_inset: 2.8pt,
  breakable: false,
  ([Component], [Size], [Role in reliance set]),
  [Shared Python ELF-to-statement front end], [#commas(F.frontend.lines) lines], [#F.frontend.files files (`ode_audit.py`, `ode_canon.py`, `statement.py`, ELF/ISA decoders); relied on by both verifiers.],
  [Lean verifier & machine model], [#commas(F.lean.model_lines) lines], [#F.lean.model_files Lean files (`Core.lean`: #commas(F.lean.core_lines) lines) implementing `odeverify` and semantics; *not* the Lean kernel.],
  [Independent Rust verifier (`ode-verify2`)], [#commas(F.verify2.lines) lines], [#F.verify2.files files in `proof-core/verify2-rs/src/`; independent alternative or cross-check to `odeverify`.],
  [Lean soundness proofs (`Sound*.lean`)], [#commas(F.lean.sound_lines) lines], [#F.lean.sound_files files checked by Lean's kernel; Bob does not need to read or execute them.],
  [Instruction tables], [#F.tables.x86_rows x86-64, #F.tables.arm64_rows AArch64 rows], [`core/x86.tab` and `arm64/arm64.tab` (rows are not additive across components).],
)

#block(width: 6.80in)[
*Verification of this report.* All measured counts, canonicalization vectors, BLAKE3 pins (`ode_canon.py`, `ode_audit.py`), CLI flags, grammar closure, and `all_zero.ode` dual-verifier replays are re-checked from the repository tree via `paper/test_paper.py` and `proof-core/test_sound.py`.
]

// ============================================================================
// Appendix A: CLI Commands
// ============================================================================

#pagebreak()

#heading(level: 1, numbering: none)[Appendix A · Command Reference]

#block(width: 6.80in)[Invoke every command from the repository root as `python3 lang/ode_tool.py <cmd> ...` (abbreviated `ode <cmd>`). `--target T` selects the target ISA (`x86_64` or `arm64`), `--arch NAME` or `--all-archs` selects calibrated pipeline models, and `--store DIR` (`-S`, repeatable) adds content-addressed module roots. Exit status `0` denotes success or `shown`; `1` denotes refusal, `no proof found`, or a counterexample; `2` denotes a syntax, register, CLI flag, or `budget` error.]

#booktable(
  10, "Command summary for lang/ode_tool.py",
  columns: (6.80in,),
  size: 8.2pt,
  y_inset: 4.0pt,
  ([Command synopsis & behavior (defaults and per-command exit statuses)],),
  [`audit OBJ [--proof PROOF] [--expect-contract ID] [--contract FILE] [--verifier V] [--show-contract] [--glossary G] [--json]`\
  Bob's auditor (section 6). `V` is `odeverify` (default), `verify2`, or `both`. `--glossary` requires `--show-contract` (exit `2` otherwise); mismatched expectation always returns `refused` (exit `1`). Prints `AUDIT MODE`, `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY`, `COVERAGE`, `FRONT END`, `VERIFIERS`, `VERDICT`. Exit `0` iff `shown`.],
  [`spec-test SPEC --call NAME [--arg JSON]... [--store DIR]... [--glossary G]`\
  Evaluates pure `spec fn` `NAME` (canonical `f0` or authored name via `--glossary`) on concrete JSON inputs (`run`). Exit `0` on evaluation.],
  [`canon SPEC [--fn NAME | --contract NAME] [--target T] [--store DIR]... [--out-dir DIR] [--glossary-out G] [--json]`\
  Prints canonical `.ocl` and 52-char BLAKE3 ID (`--contract` is a CLI alias for `--fn` on `canon` only); `--out-dir` writes `<ID>.ocl`. Exit `0`.],
  [`hash FILE...`\
  Prints the 52-char lowercase base-32 BLAKE3-256 raw file digest of each `.ode` module (for `use` imports). Exit `0`.],
  [`pack SRC --out OBJ --proof PROOF [--fn NAME] [--target T] [--c-abi] [--verifier V] [--store DIR]... [--glossary-out G] [--json]`\
  Compiles (`--fn` defaults to last `fn` in `SRC`; `--c-abi` forces C ABI on exported entry), proves, packs `.o` + `.proof`, and audits with `V`. Exit `0` iff `shown`, `1` on refusal, `2` on syntax/CLI error.],
  [`check SRC [--fn NAME]... [--target T] [--out DIR] [--arch NAME] [--all-archs] [--trace] [--store DIR]... [--max-bytes N ...] [--json]`\
  Development loop: compiles, proves, verifies via `odeverify`, reports counterexamples when found (exit `1`), and evaluates `budget`/limit flags (exit `2` on syntax/CLI error or `budget FAIL` even after `shown`).],
  [`advise SRC [--fn NAME] [--target T] [--asm] [--lanes] [--arch NAME] [--all-archs] [--trace] [--store DIR]... [--max-bytes N] [--json]`\
  No-Lean static analysis: register map + lowered assembly (`--asm`), SIMD lane flow (`--lanes`), pipeline simulation, and `budget` check (exit `0` ok, `2` on budget or syntax error).],
  [`compare A B [--fn NAME] [--target T] [--verify] [--arch NAME] [--all-archs] [--trace] [--store DIR]... [--json]`\
  Side-by-side static advice (and verification when `--verify` is supplied) for two `.ode` variants.],
  [`refute SRC [--fn NAME]... [--target T] [--cases N] [--seed S] [--store DIR]... [--json]`\
  Concrete fuzzing without Lean; exits `1` with counterexample (`refused with a proof`) if violated, `0` if no counterexample appeared in sampled cases (not a proof).],
  [`serve`\
  Persistent line-delimited JSON stdin/stdout worker reusing loaded instruction tables.],
)

// ============================================================================
// Appendix B: Closed Dialect-Labeled Grammar
// ============================================================================

#pagebreak()

#heading(level: 1, numbering: none)[Appendix B · Closed Dialect-Labeled Grammar]

#block(width: 6.80in)[Ode 2.0 separates three syntactic views parsed by one unified front end (`lang/ode2_parse.py`): (1) authored Ode 2.0 `.ode` source, (2) raw assembly target bodies inside `for <arch> asm`, and (3) structural grammar of canonical `.ocl` contracts (canonical byte recognition uses `lang/ode_canon.py`). Every nonterminal appearing on any right-hand side below is defined in this appendix.]

#listing(label: "Lexical rules and Dialect 1 — Authored Ode 2.0 .ode top-level declarations", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "// Lexical tokens (comments `//` to end of line; whitespace separates tokens outside raw `asm`;
// reserved keywords are defined by lang/ode2_parse.py)
IDENT        ::= [A-Za-z_][A-Za-z0-9_]*
LABEL        ::= '@' [A-Za-z_][A-Za-z0-9_]*
NL           ::= '\\n'
INT          ::= [0-9]+ | '0x' [0-9A-Fa-f]+
STRING       ::= '\"' [^\"\\n]* '\"'
REG          ::= IDENT
VREG         ::= ('xmm'|'ymm'|'zmm') [0-9]+ | ('v'|'q') [0-9]+
FLAG_COND    ::= 'e'|'ne'|'b'|'ae'|'be'|'a'|'eq'|'hs'|'lo'|'hi'|'ls'|'lt'|'ge'|'gt'|'le'
ASM_MNEM     ::= IDENT ('.' [A-Za-z0-9]+)*
ASM_INSN     ::= ASM_MNEM (asm_op (',' asm_op)*)?
asm_op       ::= REG | VREG | INT | LABEL | mem_size? '[' asm_addr ']'
mem_size     ::= ('byte' | 'word' | 'dword' | 'qword' | 'xmmword' | 'zmmword') 'ptr'
asm_addr     ::= REG ((',' | '+' | '-') (REG | INT | '#' IDENT))*

qident       ::= IDENT ('.' IDENT)?
id_list      ::= IDENT (',' IDENT)*
param_list   ::= param (',' param)*
expr_list    ::= expr (',' expr)*

// Dialect 1 — Top-level authored Ode 2.0 .ode file
file         ::= ( use_decl | const_decl | type_decl | struct_decl
                 | spec_fn | inline_fn | fn_decl | proto_decl | mixin_decl | module_decl )*
use_decl     ::= 'use' IDENT '=' STRING
const_decl   ::= 'const' IDENT ':' type '=' expr
type_decl    ::= 'type' IDENT idx_params? '=' type
struct_decl  ::= 'struct' IDENT idx_params? '{' (field_decl | fn_decl)* '}'
field_decl   ::= IDENT ':' type ','?
idx_params   ::= '<' id_list '>'

spec_fn      ::= 'spec' 'fn' IDENT idx_params? '(' param_list? ')' '->' type
                 clause* '{' stmt* expr? '}'
inline_fn    ::= 'inline' 'fn' IDENT idx_params? '(' param_list? ')' ('->' ret_spec)?
                 clause* '{' stmt* '}'
fn_decl      ::= ('extern' STRING)? 'override'? 'fn' IDENT idx_params? '(' param_list? ')'
                 ('->' ret_spec)? clause* calling_blk? '{' stmt* '}'
proto_decl   ::= 'proto' IDENT needs_cl? '{' (spec_fn | fn_decl)* '}'
mixin_decl   ::= 'mixin' IDENT 'on' IDENT needs_cl? '{' (spec_fn | fn_decl)* '}'
module_decl  ::= 'module' IDENT '=' 'fix' '(' IDENT ('mix' IDENT)* ')'

param        ::= 'comptime'? IDENT ':' type
ret_spec     ::= type | '(' IDENT ':' type ')'
type         ::= 'trace'? base_type ('align' '(' INT ')')?
base_type    ::= int_type ('<' expr? ('..' | '..=') expr? '>')?
               | 'bool' | 'nat' | 'u32x4' | 'u32x16' | IDENT idx_args?
               | '[' type ';' expr ']' | '[' type ']'
               | '&' ('out' | 'mut')? type ('~>' type)?
               | 'inline' 'fn' '(' type_list? ')' ('->' type)?
int_type     ::= 'u8' | 'u16' | 'u32' | 'u64'
idx_args     ::= '<' expr_list '>'
type_list    ::= type (',' type)*
arch         ::= 'x86_64' | 'arm64'

clause       ::= 'requires' expr_list | 'ensures' expr_list | 'reveal' expr_list
               | 'decreases' expr | 'stack' '(' expr ')' | needs_cl
needs_cl     ::= 'needs' '(' id_list ')'
calling_blk  ::= 'calling' '{' calling_item* '}'
calling_item ::= 'preserves_all' | 'args' '(' reg_bind (',' reg_bind)* ')'
               | 'ret' '(' REG ')' | 'preserves' '(' id_list ')' | 'preserves_vec' '(' id_list ')'
reg_bind     ::= IDENT '=' REG")
]

#listing(label: "Dialect 1 — Statements and unified expressions (Layer 0 `spec fn` and Layer 1 `fn`)", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "stmt         ::= storage? 'let' IDENT (':' type)? '=' expr
               | storage? 'var' IDENT ':' type (':=' expr)?
               | lvalue ':=' expr | expr '(' expr_list? ')'
               | '{' stmt* '}' | if_stmt
               | 'for' IDENT 'in' expr '..' expr ('step' INT)? loop_clause* '{' stmt* '}'
               | 'while' expr loop_clause* '{' stmt* '}'
               | 'unroll' IDENT 'in' expr '..' expr '{' stmt* '}'
               | 'join' ('invariant' expr_list)+
               | 'for' arch needs_cl? '{' stmt* '}'
               | 'for' arch asm_meta* 'asm' '{' asm_line* '}'
               | 'drop' IDENT | 'break' | 'continue' | 'return' expr?
storage      ::= 'frame' ('(' arch ')')?
asm_meta     ::= needs_cl | 'stack' '(' expr ')' | calling_blk
if_stmt      ::= 'if' expr '{' stmt* '}' ('else' (if_stmt | '{' stmt* '}'))?
lvalue       ::= IDENT | lvalue '[' expr ']' | lvalue '.' IDENT | IDENT '.' width_m '(' expr ')'
width_m      ::= 'u32' | 'u64' | 'u32x4' | 'u32x16'
loop_clause  ::= 'invariant' expr_list | 'decreases' expr

expr         ::= INT | 'true' | 'false' | qident
               | expr '[' expr ']' | expr '[' expr? '..' expr? ']' | expr '.' IDENT
               | expr '(' expr_list? ')' | '&' ('out' | 'mut')? expr | 'old' '(' expr ')'
               | '[' expr_list? ']' | '[' expr 'for' IDENT 'in' expr '..' expr ']'
               | IDENT '{' (IDENT ':' expr (',' IDENT ':' expr)*)? '}'
               | 'if' expr '{' stmt* expr '}' 'else' ('if' expr '{' stmt* expr '}' | '{' stmt* expr '}')
               | 'inline' 'fn' '(' param_list? ')' ('->' ret_spec)? clause* '{' stmt* '}'
               | unop expr | expr binop expr | '(' expr ')'
unop         ::= '!' | '~' | '-'
binop        ::= '+' | '-' | '*' | '+%' | '-%' | '*%' | '/' | '%' | '&' | '|' | '^'
               | '<<' | '>>' | '>>>' | '==' | '!=' | '<' | '<=' | '>' | '>=' | '&&' | '||'")
]

#listing(label: "Dialect 2 (raw asm) and Dialect 3 (canonical Ode 2.0 .ocl; emitter: lang/ode_canon.py)", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "// Dialect 2 — Raw assembly lines inside `for <arch> asm { ... }` (blank/comment lines ignored)
asm_line     ::= NL | asm_stmt NL
asm_stmt     ::= 'reg' reg_bind (',' reg_bind)*
               | 'frame' '{' NL? (IDENT ':' INT NL?)* '}'
               | 'place' '{' NL? (place_item NL?)* '}' | LABEL ':'
               | 'unroll' IDENT 'in' expr '..' expr '{' asm_line* '}'
               | 'loop' '{' asm_line* '}'
               | 'if' FLAG_COND '{' asm_line* '}' ('else' '{' asm_line* '}')?
               | REG ':=' (REG | INT) | ASM_INSN
place_item   ::= 'name' IDENT '=' REG | 'slot' IDENT '=' INT | 'fact' expr
               | 'keep' REG+ | 'keep_slot' INT+ | 'keep_vec' VREG+
               | 'wrote' IDENT '[' ('..' expr | expr '..') ']' '=' expr
               | 'lane' IDENT VREG+ '=' expr 'after' expr | 'decreases' expr

// Dialect 3 — Structural grammar of canonical Ode 2.0 .ocl (exact byte emitter: lang/ode_canon.py)
ocl_file     ::= ocl_top* 'contract' '(' ocl_params? ')' ('->' ret_spec)? '{' clause* '}'
ocl_top      ::= 'const' OCL_C ':' type '=' expr
               | 'spec' 'fn' OCL_F '(' ocl_params? ')' '->' type clause* '{' stmt* expr '}'
ocl_params   ::= ocl_param (',' ocl_param)*
ocl_param    ::= OCL_A ':' type
OCL_C        ::= 'C' [0-9]+
OCL_F        ::= 'f' [0-9]+
OCL_A        ::= 'a' [0-9]+")
]

#heading(level: 1, numbering: none)[References]

#block(width: 6.80in)[
  #set text(size: 8.1pt, fill: charcoal)
  #set par(justify: false, leading: 0.46em, spacing: 0.24em)
  - L. de Moura and S. Ullrich (2021). _The Lean 4 Theorem Prover and Programming Language._ CADE-28.
  - Google DeepMind (2025). _arm64-semantics_ (Lean 4 formal AArch64 ISA specification in `google-deepmind/code-verification`).
  - M. S. Miller (2006). _Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control._ PhD thesis, Johns Hopkins University (Section 5.1, reliance sets).
  - J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn (2020). _BLAKE3: one function, fast everywhere._ Specification and reference `blake3` crate.
  - D. Thaler, ed. (2024). _BPF Instruction Set Architecture (ISA)._ IETF RFC 9669.
]
