// The Ode Language Report, Revision 30 (December 2026).
//
// Code examples are read from tested repository files, repository counts from paper/facts.json
// and paper/measured.json, and audit transcripts recorded from `ode audit`.
// Build (from the repository root):
//   pypy3 paper/render-paper.py

#let rev      = 29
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
#let bob = read("examples/bob.ode")
#let quad_from_step = quad.slice(quad.position("fn step("))
#let step_x86 = quad_from_step.slice(0, quad_from_step.position("    for arm64 calling {")).trim(at: end) + "\n    // ... for arm64 calling { ... } asm { ... }\n}"
#let quad_x86 = quad.slice(quad.position("extern \"C\" fn quad("), quad.position("    for arm64 stack(16) asm {")).trim(at: end) + "\n    // ... for arm64 stack(16) asm { ... }\n}"

#let xxh_lane = excerpt("/std/xxh64.ode", "fn xxh64_mix_lane(", "\n}")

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

#let booktable(num, title, columns: auto, align: left, size: 8.1pt, x_inset: 5.5pt, y_inset: 4.2pt, breakable: true, header, ..rows) = block(width: 6.80in, breakable: breakable, above: 0.95em, below: 0.90em)[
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
    inset: (x: x_inset, y: y_inset),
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
    [#text(size: 8.4pt, style: "italic", fill: slate)[Object-code Direct Evidence — exact instructions, embedded proofs, independent audit.]],
    [#text(size: 8.2pt, fill: slate)[December 2026]],
  )
]

#v(0.32em)

Suppose someone sends you a fast hash, parser or memory routine compiled for x86-64 or AArch64. It passes your tests. What about the next input? Can it read past a buffer, or branch on a key byte? You want answers about the instructions you received, without having to read thousands of lines of assembly or rely on the sender’s compiler.

Ode separates what a routine _promises_ from how it is _built_. Alice sends one library: a relocatable ELF64 object (`.o`) containing the instructions, the canonical contract in `.accord` and the certificate in `.accord.proof`. The contract ID is the BLAKE3-256 digest of the canonical text in 52 lowercase base-32 characters. Bob supplies the ID of the contract he wants.

#block(width: 6.80in)[
*What does `shown` mean?* Bob runs `ode audit`. The _statement_ consists of the decoded instructions and the contracts of private helpers. Each verifier reads the ordered contract from its own text. `shown` means every selected verifier accepted the proof that the instructions meet it. To conclude that the object meets the contract he ordered, Bob checks three kinds of assumption (§8):
+ *Verifier soundness.* Acceptance implies that the decoded instructions meet the contract the verifier read under the instruction-table semantics.
+ *Binding.* The shared Python front end must find the right contract, decode the instructions, resolve the calls and account for all of `.text`, including padding (§6).
+ *Expectation.* In match mode (`--expect-contract` or `--contract`) Bob checks the ID against an independent choice. He compares `TARGET` and `ABI` with his processor and calling convention (§6).

Table 9 details Bob’s _reliance set_ for that conclusion. The audit stops at the object. To make a claim about a linked executable, Bob also needs the linker and loader to preserve the verified code and its call targets.
]

#fig(
  1,
  "figures/fig1-boundary.svg",
  "What Alice delivers and what Bob checks",
  [The compiler, assembler and prover stay on Alice’s side. The Lean and Rust verifiers share the front end but no verification code. The AArch64 proof compares table rows with a model. Table 9 lists separate tests on processors.],
  img_width: 6.80in,
)

// ============================================================================
// 1. Design principles
// ============================================================================

#pagebreak()

= Design Principles

Suppose a routine should return true exactly when every byte in a slice is zero. The empty slice must give true. Returning early on a nonzero byte changes the _trace_, the sequence of instruction and memory addresses. The contract must say whether those addresses may depend on the bytes.

#with_rubric(
  "Reliance sets",
  [A _reliance set_ is the set of components one party depends on for one conclusion (Miller, 2006). Bob's reliance set for `shown` is drawn in Figure 1 and inventoried in section 8.],
)[
  *1. Keep what Bob relies on small.*
  Ode separates _finding_ a proof (the prover, on Alice's side) from _checking_ a proof (the verifier, on Bob's side). Proof search, linear-inequality elimination, speed advice, and source lowering stay on Alice's side; Bob runs the ELF-to-statement reader and one or both verifiers on the compiled object bytes and proof certificate.
]

*2. Keep lowering deterministic and inspectable.*
The programmer chooses the order of computations and the use of the stack. The compiler lowers statements in written order, without adding spills. Each multi-instruction operation has a fixed lowering. For example, `select` uses a comparison and a conditional move or select. If too many values must remain live in registers, the compiler stops and suggests where the programmer could use stack storage.

*3. A contract is a closed caller–callee boundary.*
A contract separates *caller duties* (`requires`, `needs`, `stack`, valid and disjoint parameters `x: T`, `out x: T` and `mut x: T`, C ABI at `extern "C"` entry) from *callee guarantees* (`ensures`, termination via `decreases`, what may show in the trace (`vartime`, `reveal`), restored callee-saved state). All explicit clauses and inferred resource bounds enter canonical `.acc`.

*4. Two instruction sets under one verification model.*
Private register assignments and `frame(arch)` hints do not enter the contract. The x86-64 and AArch64 bodies of `all_zero` need no stack and give the same canonical bytes and ID. In `quad` the stack bounds differ: 8 bytes on x86-64 and 16 on AArch64. The two contracts therefore differ too (§2.2).

// ============================================================================
// 2. Specifications, numeric domains, and canonical contracts
// ============================================================================

= Specifications, Value Domains, and Canonical Contracts

Bob needs to know what result to expect before he can judge a program. A `spec fn` defines the result mathematically (Ode-Spec). A machine function `fn` must deliver it on every admissible input (Ode-Total).

#block(breakable: false)[
  Consider `all_zero`: given `a: []vartime u8`, it returns `true` (`1`) if every byte is zero (`[0, 0]` → `true`; `[0, 7]` → `false`; `[]` → `true`), and may stop early on the first nonzero byte.
  #listing(label: "Authored .ode — paper/examples/all_zero.ode (specification and contract)")[#raw(az_contract, block: true)]
]

`zero_from(a, at)` asks whether every remaining byte is zero. At the end, the answer is `true`. A nonzero byte settles the question the other way. A zero byte leaves the same question about a shorter suffix.

The first call starts at `0`. Each recursive call advances `at` only while `at < a.len`. Thus each read is in bounds and `a.len - at` decreases to zero if the search continues.

The `extern "C" fn` contract promises `result == zeros(a)` and no local stack beyond the return slot. The slice supplies a pointer and a 64-bit length. Its `vartime` annotation permits early exit based on the bytes.

== Value Domains, Machine Types, and Operator Semantics

An address calculation must not wrap. A hash round often must. Table 1 distinguishes exact arithmetic from arithmetic modulo the width of a machine value.

#booktable(
  1, "Values, operations and proof obligations",
  columns: (1.02in, 1.38in, 2.15in, 2.25in),
  size: 7.9pt,
  ([Type], [Values], [Operations], [Machine code and proof]),
  [`nat` / `bool` (spec)], [Natural numbers; truth values represented by 0 and 1], [Exact `+` and `*`; `-` requires a nonnegative result; `/` and `%` require a positive divisor.], [The proof must show that exact results fit their machine type. In code a `bool` occupies a register.],
  [`u8`, `u16`, `u32`, `u64` (spec & code)], [Integers in $[0, 2^w)$; `u64 in lo..hi` excludes `hi`, `..=hi` includes it.], [Exact `+`, `-` and multiplication by a constant; modular `+%`, `-%`, `*%` and `~` wrap at their operands' width. Bitwise `& | ^` and constant scalar shifts by 0 to 63 bits. `>>>` turns a `u32` right by a constant: 0 to 31 bits in code, 0 to 32 in a specification.], [Parameters and results can give both bounds. A result `u64 in 1..9` promises 1 through 8. Result bounds must be constants. Integer fields allow only a constant upper bound.],
  [Parameter modes], [Read-only unmarked `x: T`, exclusive `out x: T` or `mut x: T`], [Length `a.len`, element `a[i]`, slice `a[lo..hi]` and field `s.field`.], [The verifier checks permissions and disjointness (§3). Arrays of records use strided byte runs.],
  [`u32x4`, `u32x16` (code)], [4 or 16 lanes of 32 bits each], [Per-lane modular arithmetic, bitwise operations, shifts, shuffles and selected cryptographic instructions.], [Four lanes use `xmm` or `v` registers. Sixteen lanes require x86-64 `zmm` registers.],
  [`select(cmp, t, f)` (code)], [Scalar selection], [Both arms evaluate. Both must meet their obligations. Bind calls before the selection.], [`cmp` and `cmov*` on x86-64 or `csel` on AArch64; no branch on the comparison.],
)

*Duties of a specification.* Calls and results must match their declared types. A `spec fn` must terminate on its domain. A recursive definition needs a `decreases` measure. The verifiers check the decoded statement, which omits the types of specification formals and results. Review these types, domains and termination separately.

*Widths.* A wrap works at the width of its operands, wherever its result goes: for `x, y: u32`, `u64(x +% y)` is $(x + y) mod 2^32$. Operands of two widths use the wider, and a literal or a `nat` takes the other's width (64 bits if neither has one). At 32 and 64 bits each is one machine instruction. There are none for 8 and 16 bits, so there the source must cut the result: `u8(x +% y)`, a store of that width or a mask. A program without the cut is refused.

*Arrays.* An array of wider elements given to a definition that takes `u8` elements stands for its bytes, low byte first, and a promise may give either. A function that does two things to one array of words can promise each part: `ensures a[0..8] == f(x), a[8..16] == g(y)`. In the order written, the clauses about `a` cover each of its words once. After a call the caller knows each part by its own definition.

*Definedness.* Floor division `a / b` and remainder `a % b` require `b > 0`; `a - b` on `nat` requires `a >= b`; `a[i]` requires `0 <= i < a.len`.

*Precedence.* Each group below binds more tightly than the next. Binary operators at the same level group to the left, except that comparisons cannot chain (`a < b < c`).
#block(above: 0.55em, below: 0.55em)[
  #set par(justify: false)
  1–5. Call, index and field → unary `! ~ -` → `* *% / %` → `+ - +% -%` → `<< >> >>>`\
  6–11. `&` → `^` → `|` → `== != < <= > >=` → `&&` → `||`
]
`=` binds a definition, `:=` stores a value and `==` tests equality. In Ode, unlike C, `x & 1 == 0` tests `(x & 1) == 0`.

== Canonical-Text Contract Identifiers

How can Bob tell whether an object carries the contract he chose, even if the programmer renamed the parameters? `ode canon` keeps the contract and the definitions it uses, removes comments and hardware assignments, and numbers names in a fixed order.

#fig(
  2,
  "figures/fig2-canon.svg",
  "From an Ode contract to its identifier",
  [The 52-character ID is the digest of the canonical bytes, in lowercase RFC 4648 base 32 without padding. Long lines wrap for display.],
)

The contract ID is the BLAKE3-256 digest of the canonical `.acc` text (O’Connor et al., 2020). The object carries that text in `.accord`. Renaming bound variables consistently preserves the ID. Rewriting an equation can change it. The module ID (`ode hash file.ode`) covers the entire file, comments included. Table 2 lists the inputs to the contract digest.

#booktable(
  2, "Field-by-field canonicalization: what enters .accord and the 52-char BLAKE3 identifier",
  columns: (1.55in, 1.05in, 4.20in),
  size: 8.0pt,
  ([Contract / source item], [Enters ID?], [Effect on canonical `.acc` and caller contract]),
  [Reachable `const` / `spec fn`], [*Yes*], [Inlined across `use` imports, stripped of comments, alpha-renamed (`C0`, `f0`, `a0`, `v0`, ...); unreachable defs dropped.],
  [Parameters, modes & `vartime`], [*Yes*], [Typed slots `a0: []vartime u8`, `out a0: [4]u32`, `a0: u64 in 0..100000`, return type `-> vartime bool`, etc.],
  [`requires` & `ensures`], [*Yes*], [Every precondition, postcondition (`ensures result == ...`, `ensures a0 == ...`, `ensures a0[0..8] == ...`), and `reveal` clause is hashed into `.accord`.],
  [`decreases`, `needs`, `stack`], [*Yes*], [Required CPU extensions (`needs(...)`) and stack bound (`stack(...)`, explicit or compiler-inferred) are caller duties; `decreases` records recursive termination. Implementation changes that alter inferred `stack` or `needs` change `.accord` and its ID.],
  [Author names & comments], [No], [Stripped; optional display glossaries map `f0`/`a0` back to names without affecting the hash.],
  [`calling { ... }`, `inline fn`, `proto`, `mixin`, `fix`], [No], [Private register manifests (`calling { preserves_all }` or custom regs) and compile-time staging are erased before `.acc`.],
  [`for <arch>` body, `frame`, `frame(arch)`, `budget`], [No], [Instructions, stack-slot hints and speed budgets stay out of `.accord`.],
)

#block(width: 4.50in, breakable: false)[
  #set par(justify: false)
  *Canonical serializer (`lang/ode_canon.py`):*\
  BLAKE3 `mmkou7c47bmygfm5xfxkj34wk7vdjfkzbvl4pd4pahjau3a4aaoq`
]
Appendix B describes the structure of a contract. For the exact bytes use the serializer identified above. To check the embedded contract:
+ Parse the text with `lang/ode2_parse.py`. The serializer numbers parameters in signature order, numbers definitions at first use, and emits dependencies before their callers.
+ Compare the bytes with the canonical emission: UTF-8, LF, one final LF, four-space indentation, a blank line between blocks, decimal literals and no comments. Clause order is `requires`, `ensures`, `reveal`, `needs`, `decreases`, `stack`.
+ Hash the original bytes only after they match. An inferred stack bound and an explicit one of the same value give the same clause.

Table 3 pairs the contract text or its summary with the resulting identifier.

#booktable(
  3, "Contract IDs for two literal texts and two programs on both targets",
  columns: (1.40in, 2.09in, 3.31in),
  size: 7.45pt,
  ([Source / target], [Literal `.acc` (+ trailing LF) or summary], [Exact 52-char BLAKE3-256 ID]),
  [`all_zero` (both)], [Figure 2: `stack(0)` for the assembly and portable bodies.], [#text(font: "Menlo", size: 7.1pt, F.all_zero.id)],
  [Identity on `u8` via a specification function (107 B incl. LF)], [#raw(block: true, "spec fn f0(a0: u8) -> u8\n{\n    a0\n}\n\ncontract (a0: u8) -> u8 {\n    ensures result == f0(a0)\n    stack(0)\n}")], [#text(font: "Menlo", size: 7.1pt, "tjfssbgkfz3nxgfkdf3q6sawodkxrfg65svlkpqab2eshvvqh34q")],
  [Constant `42` as `u64` (61 B incl. LF)], [#raw(block: true, "contract () -> u64 {\n    ensures result == 42\n    stack(0)\n}")], [#text(font: "Menlo", size: 7.1pt, "zgqlfan4pwaubyhttpubmhhkjugscqowz5ktm35ysx6sxfjp5mdq")],
  [`quad` (`x86_64`)], [`a0` and `a1` below 100000; `stack(8)`.], [#text(font: "Menlo", size: 7.1pt, F.quad.x86_64_id)],
  [`quad` (`arm64`)], [`a0` and `a1` below 100000; `stack(16)`.], [#text(font: "Menlo", size: 7.1pt, F.quad.arm64_id)],
)

// ============================================================================
// 3. Memory, Stack, and Trace Semantics
// ============================================================================

= Memory Permissions, Stack Accounting, and Trace Policies

#block(breakable: false)[
A contract states an implication. The caller supplies valid buffers, the required stack space, a processor with the specified features and the entry conditions in §§3.2 and 5. The callee must then terminate, meet its postconditions, respect memory permissions, restore the stack pointer and preserved registers, and keep its trace within the specified policy.
]

== Memory Permissions, Aliasing, and Stack Accounting

A machine pointer alone tells the callee neither how many bytes it may access nor which bytes it may change. The contract gives each pointer a length and a permission. For example, `all_zero` receives `[]vartime u8`. It can read bytes in the slice but cannot write them. A zero-length slice permits no read.

In `quad` (§5), the x86-64 caller needs no local frame and its helper needs no stack, but `call` pushes a return address: `0 + 8 + 0 = 8` bytes. Table 4 gives the general rules.

#booktable(
  4, "Memory permission modes, aliasing, access widths, and stack-budget equations",
  columns: (1.42in, 5.38in),
  breakable: false,
  size: 7.9pt,
  ([Resource], [Rules for the caller and callee]),
  [*Permissions*], [An unmarked aggregate parameter `x: T` reads `[p, p + len)` and may alias other read-only parameters. An exclusive `out x: T` writes only. Its `ensures` clause describes the final bytes; the function may also return a scalar. An exclusive `mut x: T` may read entry bytes/words until overwritten and then the values recorded as written. `mut x: T ~> U` specifies a change of type. A loan preserves bytes outside the lent region (Figure 3).],
  [*Separation*], [Regions end at or below $2^64$ and miss the stack frame and return slot. An exclusive region must be disjoint from the other arguments’ regions, code and read-only data. `requires disjoint(a, b, G)` also separates whole blocks of `G` bytes ($G > 0$): `(a + i) / G != (b + j) / G` for all valid `i, j`.],
  [*Width, byte order and alignment*], [Multibyte accesses are *little-endian*. `le_bytes(w, xs)` writes each element in `w` bytes (`w` is 1, 2, 4 or 8). A run of `u32` words requires four-byte alignment. For arbitrary byte addresses use byte buffers with `words` and `bytes_of`. `ode audit` lists the entry’s alignment and separation requirements. `vmovdqu` and `ldr q` allow arbitrary byte addresses; `vmovntdq` requires 16 or 64 bytes of alignment.],
  [*Stack capacity* (`stack(E)`)], [Measure capacity below the entry stack pointer. An ordinary outgoing call costs `R = 8` bytes for its return address on x86-64 and `R = 0` on AArch64. With `L` bytes in the local frame, check each path:\
  • *Leaf:* `L <= E`\
  • *Ordinary call:* `L + R + callee_stack <= E`\
  • *Tail call (`jmp` or `b`):* `L == 0` at the jump and `callee_stack <= E`\
  • *Direct self-recursion:* `L + R + stack(d_next) <= stack(d)`. Use a linear bound `C + D * d` or `C + D * bits(d / K)` with `K > 0`. Here `bits(0) = 0` and `bits(n) = floor(log2(n)) + 1` for positive `n`.],
  [*Read-only data*], [Mapped `.rodata` pieces must be readable and disjoint from all writable frames and outputs.],
)

#fig(
  3,
  "figures/fig3-memory.svg",
  "A caller lends a sub-slice of a record",
  [The caller holds pairwise-disjoint pieces and lends `input` read-only as `src` and `[32, 96)` of `nd` as writable `block`. Every byte of `nd` outside `[32, 96)` is preserved across the call.],
)

== Trace Equivalence Theorem vs. Sufficient Checking Rule

On `[1, 0]` and `[0, 1]`, `all_zero` returns the same answer but reads different addresses. Its contract permits this. The architectural _trace_ records instruction and memory addresses, including software prefetches. Changing a value kept out of the trace must leave that sequence intact.

#with_rubric(
  "Model boundary",
  [Equal architectural traces rule out control-flow branches and cache-line addresses depending on inputs kept out of the trace. Speculative execution, power draw, and variable arithmetic latency lie outside the architectural model.],
)[
  *One run.* For a linked program whose proof `verdictAll` accepts, `verify_all_sound` establishes `Meets` for each function. At entry the read-only pieces must be loaded (`Loaded`), code and data separated from writable regions (`clear`), and the caller’s obligations satisfied (`pre`). The function must return with the result and preservation guarantees of its contract.

  *Two runs.* Take two valid entry states of the same function that agree on the fixed machine state and the permitted inputs and expressions (`traceAgree`, Table 5). The theorem `verify_all_trace` says that any two terminating runs of the plain machine from those states emit identical traces.
]

A sufficient rule is to check every branch condition and every computed memory address for dependence only on permitted values. Slice lengths agree at entry and across calls. Table 5 distinguishes what is fixed from what the contract may disclose.

#booktable(
  5, "Trace-visibility classification (two-run theorem vs. sufficient checking rule)",
  columns: (1.50in, 2.55in, 2.75in),
  size: 7.9pt,
  ([Category], [Implicitly / explicitly allowed in trace], [Notes & example]),
  [*Fixed machine state (`traceAgree`)*], [Entry `rip`, `.rodata` bases `data`, initial `trace`, `rsp`/`sp`, return address (`[rsp..rsp+8)`/`x30`), entry buffer pointers, and slice lengths (`a.len`).], [Equal across the two entry states in `traceAgree` and automatically allowed by the rule for branches and addresses at entry and calls.],
  [*`vartime`-typed scalars & buffers*], [Any parameter typed `vartime T` (`k: vartime u64`, `a: []vartime u8`, or expanded by `vartime fn`), plus local stack arrays filled by a callee whose inputs are all `vartime`-visible.], [Default (no `vartime` modifier): neither scalar values nor buffer bytes may influence any branch or memory address.],
  [*Computed disclosure (`reveal`)*], [A pure contract expression listed in `reveal expr`, e.g., `reveal same_ct(want, tag)`.], [Bounds information flow to the named predicate (e.g., permitting control flow to depend on match/mismatch without disclosing `tag` bytes).],
)

// ============================================================================
// 4. Writing Code
// ============================================================================

= Writing Code

To keep a specification and its implementations together, put them in one `.ode` file. Each file has a closed local namespace. Define values with `const`, `type`, `record` and `spec fn`. A machine `fn` gives a contract and either a portable body or separate `for x86_64` and `for arm64` bodies. Use `proto`, `mixin`, `fix` and `inline fn` for compile-time composition.

== High-Level Ode 2.0 and Raw Assembly Target Blocks

To test for an all-zero buffer, you can write the loop once or select each processor’s instructions yourself. The portable loop in `all_zero_hl.ode` takes 13 instructions on each processor (48 bytes on x86-64, 52 on AArch64). The assembly blocks in Figure 4 take 14 on x86-64 and 13 on AArch64.

#block(width: 6.80in)[
#set par(justify: false)
- *Registers and stack.* Bind `let x = e` or declare `var i: u64 := 0`. Use `frame` for stack storage, `frame(x86_64)` on just that target and `var tmp: [N]T` for an array. The allocator stops when it runs out of registers. It has 12 scalar and 14 four-lane registers on x86-64; AArch64 has 22 of each.
- *Vector operands.* All 32 AVX-512 registers can hold variables. A temporary needs a free register only at its own statement. For example, `vpaddd(a, m.u32x16(i + k))` adds from memory with index register `i` and constant byte offset `k`.
- *Loops and dispatch.* A decreasing measure proves termination. In `for i in lo..hi step k`, the loop evaluates `lo` once and `k` defaults to 1. A fixed linear bound `hi` gives the measure `hi + k - 1 - i`. For `while p < n`, write `invariant p <= n decreases n - p` and prove both clauses. Use `join invariant` to merge paths. In `.ode` source (never `.acc`), `case x { K1, K2 => { ... } else { ... } }` dispatches on an integer local or parameter with distinct constant labels and a final `else` default, expanding in written order to `if`/`||`.
- *Templates.* At compile time `unroll` copies a block and `inline fn` expands a template. Each copy has its own scope. Its index and `comptime` arguments can determine array sizes. Runtime branches may assign a template’s result; return it after the branch. A repeated loop test must expand to an expression alone.
- *Proof search.* When a path exceeds the linear fact limit (`ODE_PROVE_MAX_FACTS`, default `1600`; `0` removes the limit), the prover stops and reports the source line. A helper contract or join can reduce the facts needed there.
]

#block(breakable: false)[
  Write one instruction per line in `for x86_64 asm` or `for arm64 asm`. At `@loop` the invariant says that searching from `idx` gives the same answer as searching from the beginning.
  #figs.step()
  #fullwidth[
    #grid(
      columns: (1fr, 10pt, 1fr),
      [#listing(label: "Raw asm — x86-64 (" + str(M.all_zero.x86_64.instructions) + " insns, " + str(M.all_zero.x86_64.bytes) + " B)", size: 6.75pt)[#raw(az_x86, block: true)]],
      [],
      [#listing(label: "Raw asm — AArch64 (" + str(M.all_zero.arm64.instructions) + " insns, " + str(M.all_zero.arm64.bytes) + " B)", size: 6.75pt)[#raw(az_arm, block: true)]],
    )
    #v(2pt)
    #caption("Figure", 4, "One canonical contract, two processors", [Counts for `paper/examples/all_zero.ode` include the initialization of `idx` and exclude `place` annotations. Both blocks meet contract #raw(F.all_zero.id).])
  ]
]

#pagebreak(weak: true)
== Multi-File Content-Addressed Modules (`use`)

#block(width: 6.80in)[Your source uses a definition from another file. How do you know that it still says what you read there? You name the file by its hash. `ode hash` prints the 52-character digest of a source file, and `use` gives it a local alias:]

#listing(label: "Content-addressed module import (closed local namespace)", width: 6.80in)[
  #raw(block: true, "use xxh = \"cglbp4jzo2nh57oz6xmauss2j7r42nc2zzmidijrxurjnmtnfzya\"  // std/xxh64.ode")
]

#block(width: 6.80in)[A module has no other name, so no file system has a say in what your source means. Ode searches the importing directory and the stores, including `std/`, for the file with that digest, follows its imports, and loads each file once.]

#block(width: 6.80in)[#grid(
  columns: (3.55in, 1fr), column-gutter: 12pt,
  listing(label: "One helper from std/xxh64.ode")[#raw(xxh_lane, block: true)],
  [Names are local. In the file with the import above, `xxh.xxh64_mix_lane(acc, lane)` calls this helper. The caller reasons from its promise, which says `xxh64_step`, and need not look at the multiplication in its body.],
)]

== Calling a Function by Its Contract

#block(width: 6.80in, breakable: false)[
Bob may write his function before Alice has written the one it calls. Her contract is enough: for an argument below 100 the result is 42. The declaration names it by its ID. `answer` is Bob’s own name, and the call uses the C convention.
#v(-2pt)
#grid(
  columns: (3.55in, 1fr), column-gutter: 12pt,
  listing(label: "A call by contract (paper/examples/bob.ode)", size: 6.60pt)[#raw(bob.replace("answer = ", "answer =\n    ").replace("fn bob(x: vartime u64 in 0..50) -> vartime u64", "fn bob(\n    x: vartime u64 in 0..50) -> vartime u64"), block: true)],
  [`ode pack` reports `CONDITIONAL`: `bob` keeps his contract in every program in which the function he calls keeps hers. His object names her contract by the undefined symbol `accord_<ID>`. To audit it, give the text with `--requires`. When her object arrives, `ode link` puts both into one, without searching for a proof, and audits it in full. It refuses contracts that rely on each other in a circle, since then a call might never end.],
)
A linker may join objects that have no read-only data: verdicts add up, if each relies only on those before it (`add_up`).
]

// ============================================================================
// 5. Calls Between Ode Functions
// ============================================================================

= Calls Between Ode Functions

#block(width: 6.80in)[
The caller might need its inputs after a helper returns. Which registers can it count on? External calls use the platform C convention. For private calls, the two sides can agree on argument, result and preserved registers.

In `paper/examples/quad.ode`, the x86-64 caller needs `rdi`, `rsi` and `r8` after its second call. The helper’s `preserves` list includes all three, so the caller keeps the original inputs and the first result in registers.
]

#fullwidth[
  #grid(
    columns: (1fr, 10pt, 1fr),
    [#listing(label: "Helper — private calling convention", size: 7.0pt)[
      #raw(step_x86.replace(", b: u64", ",\n        b: u64").replace("r8, rbx", "r8,\n                  rbx"), block: true)
    ]],
    [],
    [#listing(label: "Caller — C entry, two private calls", size: 7.0pt)[
      #raw(quad_x86.replace(", y: u64", ",\n                   y: u64"), block: true)
    ]],
  )
]

#block(width: 6.80in)[
The helper uses no stack. On x86-64, each `call` pushes an eight-byte return address. The calls are successive, so `stack(8)` covers both. On AArch64, `bl` writes the link register `x30`. The caller saves it in a 16-byte frame. The same mathematical result therefore comes with a different stack promise.
]

#pagebreak(weak: true)
#block(width: 6.80in)[
#set par(spacing: 0.58em)
*External calls.* An export uses the platform C calling convention. Declare scalar arguments and results as `uint64_t` in C or `u64` in Rust `extern "C"`. For an Ode `u8` argument, the caller must put a value from 0 to 255 in the full register. Pass regions by pointer with the declared alignment and permissions. For example, use `const uint32_t *` for read-only words aligned to four bytes.

- *System V AMD64 (Linux x86-64).* Use `rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9` in order; return in `rax`. Preserve `rbx`, `rbp` and `r12..r15`. At entry `rsp % 16 == 8` and the return address occupies `[rsp..rsp+8)`.
- *AAPCS64 (AArch64).* Use `x0..x7`; return in `x0`. A callee preserves `x19..x29` and the low 64 bits of `v8..v15`. An Ode export must preserve all bits of those eight vectors. `x18` is the platform’s: on macOS it can change between any two instructions, and code that names it is refused. At entry `sp % 16 == 0` and `x30` holds the return link.

*Signatures.* A `fn` accepts scalars, slices (pointer and length), fixed arrays and records. If it declares a scalar result, end every high-level path with `return EXPR`. For example, `return x` can take just `ret` when `x` is in the result register. A helper returning `u64 in 345..501` must prove both bounds on every exit, so its caller can subtract 345. Keep vectors in locals or `inline fn` parameters. Vector features in `needs` require operating system support for the register state.

*Private calls.* `ode pack` exports `accord_<52>`. Use `--c-abi` when the export is also called internally. Local helpers (`STB_LOCAL`, `STT_FUNC`) use their own inferred or explicit conventions. Check callees before callers. Only direct self-recursion with `decreases` is permitted.

*At a call.* Check argument registers, preconditions, permissions, output disjointness and processor features. The callee’s trace and result policies must respect the caller’s. Figure 5 shows three calls. Table 6 gives the stack requirements: `L` is the local frame size, `R` the return slot (8 bytes on x86-64, 0 on AArch64), `S` the caller’s stack bound and `T` the callee’s.
]

#booktable(
  6, "Stack capacity and alignment at a call",
  columns: (1.12in, 1.88in, 1.92in, 1.88in),
  size: 7.75pt,
  breakable: false,
  ([Call edge], [Machine & frame state], [Capacity & mod-16 alignment], [Postcondition & return]),
  [*C ABI*\ `call` or `bl`], [The caller saves live values the callee may overwrite. The callee preserves the registers the ABI requires.], [`L + R + T <= S`\ x86-64: `rsp % 16 == 0` before `call`, 8 at callee entry. AArch64: `sp % 16 == 0` at `bl` and each access via `sp`.], [Use the callee’s result and output guarantees. Memory outside the writable regions and frame stays intact.],
  [*Private call*\ `call` or `bl`], [Registers outside `preserves` may change. Save `x30` in the frame or in a register the helper preserves.], [`L + R + T <= S`\ Meet the callee’s frame and call alignment requirements. AArch64 accesses via `sp` still require 16-byte alignment.], [Use the helper’s result, output and register guarantees.],
  [*Tail jump*\ `jmp` or `b`], [Restore entry stack pointer, link and promised registers. The callee must preserve those registers too.], [`L == 0` and `T <= S`\ Match the callee’s entry alignment without pushing a return address.], [The callee’s writable footprint fits in the caller’s, and its postconditions imply the caller’s.],
  [*Direct*\ *recursion*], [Save registers and link as at an ordinary call. Prove `0 <= d_next < d` for the `trace`-typed measure.], [`L + R + T <= S`\ Here `S = stack(d)` and `T = stack(d_next)`. Match the recursive entry alignment.], [Use the result and output guarantees for the smaller argument.],
)

#fig(
  5,
  "figures/fig4-calling.svg",
  "Three ways to pass control",
  [Left: the C ABI. Middle: an AArch64 caller saves `x30` in `x15` by private agreement with the helper. Right: a tail jump reuses the caller’s return frame.],
)

// ============================================================================
// 6. Auditing Delivered Artifacts
// ============================================================================

#pagebreak()

= Auditing Delivered Artifacts

#block(width: 6.80in)[Bob wants to rule out two mistakes: checking only part of the code and checking the right code against the wrong contract. He supplies the expected contract separately. The front end must account for every executable byte and bind each function to the right promise.]

== Binding an ELF64 Object to a Contract

#block(width: 6.80in)[
For given contents `ode audit` accepts one file only: byte for byte the one `ode pack` writes. It reads the library once, takes out its parts, writes that file again and compares the two. A linker is the reason. It acts on more of an object than the instructions: a flag lets it merge equal pieces of a section, a second table of relocations can change a constant, and code in an LTO section can take the place of `.text`.

The proof comes only from the library’s own `.accord.proof` section. A second file or a prover cannot supply it.

#block(above: 0.72em, below: 0.72em)[*Audit rules:* `lang/ode_audit.py` · BLAKE3 `oxv4iuj5xibx5tmk2e7yo3dcikyi5jrm47pdxbvj4mxk3bj74mta`]

+ *Header.* Little-endian ELF64, `ET_REL`, for machine `EM_X86_64` (62) or `EM_AARCH64` (183). Fields with no use in an object are zero.
+ *Code and constants.* `.text` comes first, with flags `SHF_ALLOC | SHF_EXECINSTR` and alignment 16. If the code reads constants, `.rodata` follows, with flag `SHF_ALLOC` and alignment 64. An empty `.note.GNU-stack` asks for a stack that is not executable.
+ *Calls and data references.* `.rela.text` holds every relocation, and no two patch the same place. It is left out if there is none.
+ *Names.* `.symtab` lists the null symbol, a section symbol for `.rodata`, the local functions, the single global function and last, undefined, an `accord_<ID>` for each contract that the object relies on. `.strtab` and `.shstrtab` follow. A library’s helper block begins with `=== accord-helpers ===` and has an `order:` line that names every local function once, then the export.
+ *Contract.* `.accord` holds the contract, with flags zero. Verify that its bytes are canonical UTF-8, hash them and require the export name `accord_<ID>`. With `--contract FILE`, canonicalize the supplied contract, check the filename for a hash-named `.acc` and require its ID to match any embedded ID. If the object lacks the section, require the external file and bind its contract to the sole export. Check any supplied `--expect-contract` against the resulting ID.
+ *Proof.* `.accord.proof` is the last section, with flags zero.
+ *Instructions.* Decode each function contiguously from relative offset zero using the selected ISA table. The size in the function’s symbol is that of the decoded instructions.
]

#block(width: 6.80in)[A relocation changes bytes after audit. Table 7 limits each patch to a specified field and target. `P` is the patch location, `A` the addend and `S` the referenced symbol. The audit binds a load to the data and offset, or a call to a local function with its own proved contract or to a function that is assumed to keep the contract in its name. The linker checks the final displacement.]

#booktable(
  7, "Relocations targeting .text",
  columns: (1.53in, 3.41in, 1.86in),
  size: 8.1pt, breakable: false,
  ([Relocation], [Object check], [After placement]),
  [x86-64 `R_X86_64_PC32` (2)], [RIP-relative 32-bit load displacement. The load starting at `S_off + A + (next_pc - P)` must fit inside `.rodata`. Section alignment and offset must meet the load’s alignment.], [`S_addr + A - P_addr` fits a signed 32-bit displacement.],
  [x86-64 `R_X86_64_PLT32` (4)], [32-bit displacement of `call` or `jmp`. Require `A == -(next_pc - P)`, i.e. `-4` for `rel32`, so the transfer targets `S` exactly.], [Signed 32-bit range, direct to the function without a PLT stub.],
  [AArch64 `R_AARCH64_CALL26` (283) or `R_AARCH64_JUMP26` (282)], [`bl` for a call or `b` for a tail jump. Require `A == 0`, an encoded `imm26` of zero and 4-byte alignment of the instruction start `P` and local entry `S`.], [4-byte alignment; `(S_addr - P_addr) / 4` fits a signed 26-bit word displacement. No veneer.],
)

#block(width: 6.80in)[
*Coverage.* Sort spans by section offset, longest first at ties. The first starts at zero. Only NOP padding may occupy gaps or the remaining tail: `0x90` bytes on x86-64, whole little-endian `0xd503201f` words on AArch64. An overlapping entry must start at a decoded instruction boundary and end at the same address as the enclosing function. Verify each such entry separately and count a shared instruction once.

*Binding and deployment.* The statement pairs the exported span with the selected contract under the platform C ABI. This convention applies regardless of the helpers’ calling conventions. The caller relies on the linker and loader to preserve these spans and call edges, map read-only data faithfully, resolve the intended entry point and keep executable pages write-protected.
]

#block(width: 6.80in, breakable: false)[
*Choose what to check.* Use the first mode for a release. A glossary supplies display names only; `--glossary` requires `--show-contract`.
+ *Match.* Supply `--expect-contract ID` or `--contract FILE`, or both. Each supplied expectation must match the active contract. A mismatch stops the audit. Add `--show-contract` to print it.
+ *Review.* With `--show-contract` and no expectation, inspect the embedded text alongside the verification result.
+ *Validate.* With no mode flags, check internal consistency without comparing the contract to an independent expectation.
]

#block(width: 6.80in, breakable: false)[
  In this audit of `quad.ode`, the 18 AArch64 instructions occupy 72 bytes. A four-byte NOP aligns the second function. Together they account for all 76 bytes of `.text`.
  #listing(label: "Example release-gate audit invocation and output (quad.ode, arm64)", width: 6.80in, size: 6.85pt)[
    #raw(block: true, "$ ode audit quad.o --verifier both \\\n    --expect-contract zxsgvhngszzby7rb6g4rv5aczmjb57lns6h3mc546ifcup25riuq\n\nBINARY:   quad.o\n  AUDIT MODE:        match independently expected contract\n  TARGET:            arm64\n  ABI:               AAPCS64 (arm64 C ABI)\n  BLAKE3(binary):    ku3nfsywd6bd3v3agrqszsuzpr63dqr5z5cnae3j7yym6azgdtma\n  BLAKE3(contract):  zxsgvhngszzby7rb6g4rv5aczmjb57lns6h3mc546ifcup25riuq  (embedded .accord)\n  SYMBOL:            accord_zxsgvhngszzby7rb6g4rv5aczmjb57lns6h3mc546ifcup25riuq\n  OBLIGATIONS:       requires=2 (a0 < 100000; a1 < 100000), needs=none, stack=16\n  TRACE POLICY:      nothing\n  COVERAGE:          100% of .text (2 functions (1 exported, 1 local), 18 instructions, 76/76 B;\n                     1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)\n  PROOF:             1319 B in .accord.proof\n  FRONT END:         ELF64 + decoder (Python)\n  VERIFIERS:         odeverify (shown), verify2 (shown)\n  VERDICT:           shown")
  ]
]

#block(width: 6.80in)[
Check `TARGET`, `ABI`, `OBLIGATIONS`, `TRACE POLICY` and `COVERAGE` as well as `AUDIT MODE` and `VERDICT`. An ID names a contract; it does not select a processor.

*Proof records.* If a certificate begins with helper source, `audit` reads it through the `=== accord-proof ===` line. Each verifier receives the remaining bytes exactly as supplied, or the whole section if there is no helper block.

Statements and raw proofs use UTF-8. Writers end lines with LF. Readers also accept CRLF and a final line ending at EOF. Separate words with ASCII spaces, which may repeat or pad a line. Blank lines add no items. No other whitespace or control characters may occur within a line.

Each function has one `for NAME` header, even if it needs no steps. The verifiers check helpers before callers. Sparse rows (`d CONST COL:COEF ...`) populate a per-function row dictionary; each atomic `q` record cites premise row IDs and optional `|` combination steps (omitting `|` sums the premises with unit weights). Use `ode advise OBJ --line N` to inspect a group after both verifiers accept it.
]

== Verifier Verdicts vs. Command Exit Statuses

Check the verdict as well as the exit status. A counterexample and a failed search both give status 1, but only the former shows a fault. `CONDITIONAL` (status 0) is `shown` on a condition: that the functions which are called and not there keep the contracts listed. Table 8 distinguishes the other outcomes.

#booktable(
  8, "Verifier verdicts, tool outcomes, exit statuses and limits",
  columns: (1.30in, 1.35in, 2.20in, 1.95in),
  size: 7.85pt, breakable: false,
  ([Outcome], [Tool(s) & exit code], [What happened], [What it does not establish]),
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[shown]], [`audit`, `pack`: `0`\ `check`: `0` (`2` if over budget)], [All selected verifiers accepted the decoded program and its proof.], [That the contract expresses the desired result, the linker preserves it, or timing is independent of the input.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[refused with a proof]], [`check`, `pack`, `refute`: `1`], [A counterexample: a concrete execution on admissible input violates the contract under the table semantics.], [Whether a repaired implementation meets the contract.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[no proof found] / `refused`], [`check`, `pack`, `audit` or verifier refusal: `1`], [Search stopped, or the tool rejected the object, proof or ID. At a search limit the question is a sample.], [That the machine code is wrong.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[budget FAIL] / input error], [`check`, `advise`, `compare` or parser: `2`], [An author limit failed or an input was invalid.], [A performance measurement or a change in what the proof shows.],
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[run]], [`spec-test` or `refute` with no hit: `0`], [The tool evaluated selected inputs.], [A result for inputs outside the test.],
)

// ============================================================================
// 7. Feasibility Evaluation and Static Advice
// ============================================================================

#pagebreak(weak: true)
= Feasibility Evaluation and Static Speed Advice

Can explicit instruction control and proof coexist with competitive throughput? Figure 6 and the following measurements apply to the BLAKE3 builds recorded at revision `b16eded`.

== Compact Feasibility Result: Single-Threaded BLAKE3

The experiment used the default 32-byte single-threaded hash. The x86-64 bundle had 19 functions and 3,837 instructions, including 16-way and 32-way AVX-512 kernels. The AArch64 bundle had 8 functions and 1,891 instructions, including a four-way NEON kernel. The comparison used BLAKE3-Servil and `blake3` 1.8.7 (one GiB is $2^30$ bytes):

- *AMD Ryzen 7 9700X (Zen 5, x86-64 Linux; medians of 45 interleaved trials on one reserved core):* 1.28 #box[GiB/s] at 64 B (99% of BLAKE3-Servil, 160% of `blake3` 1.8.7; ablation without private/tail calls or zero-copy block access: #box[0.67 GiB/s;] Figure 6), 2.93 #box[GiB/s] at 4 KiB (88% of BLAKE3-Servil), 14.78 #box[GiB/s] at 64 KiB (93%), 16.30 #box[GiB/s] at 256 KiB (99%, 132% of `blake3` 1.8.7), and 15.76 #box[GiB/s] at 1 MiB (98%).
- *Apple M6 (AArch64; medians of 45 interleaved trials on a shared host without core pinning):* 1.18 #box[GiB/s] at 64 B (83% of `blake3` 1.8.7), 2.28 #box[GiB/s] at 4 KiB (90% of `blake3` 1.8.7), and about 2.2 #box[GiB/s] from 16 KiB to 1 MiB (83%–85% of `blake3` 1.8.7).

#fig(
  6,
  "figures/fig6-blake3-perf.svg",
  "Single-threaded BLAKE3 throughput on AMD Ryzen 7 9700X (Zen 5, reserved core)",
  [Medians of 45 interleaved trials. The panels use different vertical scales and categorical input sizes. Left: short inputs with and without private calls, tail calls and zero-copy block access. Right: Ode peaks at 16.30 GiB/s at 256 KiB. The end labels give throughput at 1 MiB.],
  img_width: 6.55in,
)

== Optional Performance Advice (`ode advise`)

Will a loop fit in one cache line? Use `ode advise` on source with `--asm` to inspect the instructions. `--all-archs` compares static estimates for the target. `--arch NAME --trace` simulates one sample call including helpers. Measure speed on hardware. Author limits (`budget` or `--max-*`) can stop a build with exit `2` even after `shown`. The verifier uses no cycle estimates.

// ============================================================================
// 8. What Bob Relies On
// ============================================================================

#pagebreak(weak: true)
= What Bob Relies On

#block(width: 6.80in)[
Will the code in the ELF file meet the contract Bob chose? When `ode audit` reports `shown`, a verifier has accepted a proof about the decoded instructions. Bob must also establish that he will run those instructions (§6).

Two implementations share a Python front end. Bob can run either verifier or require both.
- *Lean* (`--verifier odeverify`). For the soundness theorem Bob relies on the Lean kernel and three axioms: `propext`, `Classical.choice` and `Quot.sound`. For the verdict he also relies on the readers (`FnRead.lean`, `Reader.lean`), `Main.lean` and their compilation to preserve the statement, proof and answer.
- *Rust* (`--verifier verify2`). For this verdict Bob relies on `ode-verify2` and its compilation by `rustc` with overflow checks. The Lean theorem covers only the Lean verifier.
- *Both* (`--verifier both`). Both must report `shown` for the same contract, statement and proof bytes. A disagreement stops the audit. Each has its own reader of contracts. An error in the shared decoder or in the contract itself can affect both.

Table 9 shows where Bob needs assumptions, what the proofs and tests cover and what he must check separately.
]

#booktable(
  9, "Evidence for the verdict and its limits",
  columns: (0.97in, 1.42in, 4.41in),
  size: 8pt,
  x_inset: 6pt,
  y_inset: 5pt,
  breakable: false,
  ([Evidence], [Component], [What Bob needs or can conclude]),
  [*Assumptions*], [Contract identity], [The audit compares the hash of the canonical text and the ID in the entry symbol with Bob’s `EXPECTED_ID` (§2.2). Bob relies on BLAKE3’s collision resistance to identify that text.],
  [], [Shared Python front end], [The front end must read the ELF64 file, account for all of `.text`, resolve calls and decode the instructions faithfully. Tests exercise these steps. The Lean theorem starts with their result and the bytes of the chosen contract.],
  [], [Instruction tables], [Each row describes an instruction form. On both machines, decoding, register and memory effects, and address calculations must match the processor. Agreement with another model alone cannot establish this.],
  table.hline(stroke: 0.55pt + slate),
  [*Proofs*], [Lean verifier], [Suppose the loaded programs match the decoded instructions (`Linked`). From a valid entry state, each accepted program terminates and meets its contract (`verify_all_sound`); for the function Bob asked about, that is the contract read from the bytes he chose, with no definition of Alice’s in it (`verifyFunctionBytes_sound`). The theorems `verify_all_trace` and `verify_all_result` establish agreement of traces and results under the policies of §3.2, and `verifyAssuming_sound` covers `CONDITIONAL`.],
  [], [AArch64 semantics], [Lean proves agreement for #F.tables.arm64_rows_proved_agree/#F.tables.arm64_rows AArch64 rows against Google DeepMind’s `arm64-semantics` model.],
  table.hline(stroke: 0.55pt + slate),
  [*Tests*], [Processor samples], [Tests exercise #F.tables.x86_rows_run_on_a_processor of #F.tables.x86_rows x86-64 rows and #F.tables.arm64_rows_run_on_a_processor of #F.tables.arm64_rows AArch64 rows on hardware. The remaining rows (#(F.tables.x86_rows - F.tables.x86_rows_run_on_a_processor) x86-64, #(F.tables.arm64_rows - F.tables.arm64_rows_run_on_a_processor) AArch64) require a control transfer, a system call or a data address from a file.],
  table.hline(stroke: 0.55pt + slate),
  [*Other duties*], [Meaning of the contract], [The decoded statement omits the declared types of `spec fn` arguments and results. Check each definition on its full domain (§2.1) and check that the contract states every required property.],
  [], [Execution environment], [The Linux model covers reads, writes and exit. Bob assesses other OS behavior, concurrency, allocation, speculation, power, variable latency and changes after linking.],
)

#block(width: 6.80in)[How much code is there to review? Table 10 separates the audit from the proof of soundness. It counts whole files, including comments and blank lines, and omits the Lean kernel, compilers and system libraries.]
#booktable(
  10, "Code for an audit and for the proof of soundness",
  columns: (2.10in, 1.16in, 3.54in),
  align: (left, right, left),
  size: 8pt,
  x_inset: 6pt,
  y_inset: 4.4pt,
  breakable: false,
  ([Component], [Size], [Scope]),
  [Shared Python front end], [#commas(F.frontend.lines) lines], [#F.frontend.files files including the command line, contract reader, ELF reader and instruction decoders.],
  [Lean verifier and machine model], [#commas(F.lean.model_lines) lines], [#F.lean.model_files files including the readers of contracts, the Linux model and #commas(F.lean.core_lines) lines in `Core.lean`.],
  [Independent Rust verifier], [#commas(F.verify2.lines) lines], [#F.verify2.files files in `proof-core/verify2-rs/src/`.],
  [Instruction tables], [#(F.tables.x86_rows + F.tables.arm64_rows) rows], [#F.tables.x86_rows in `core/x86.tab` and #F.tables.arm64_rows in `arm64/arm64.tab`.],
  table.hline(stroke: 0.55pt + slate),
  [Lean soundness proofs], [#commas(F.lean.sound_lines) lines], [The Lean kernel checks these #F.lean.sound_files files (`Sound*.lean`) ahead of time, separately from each audit.],
)

#block(width: 6.80in)[
#set text(size: 8.1pt)
*Reproduce the checks.* `paper/test_paper.py` checks the counts, hashes, commands, grammar and examples. `proof-core/test_sound.py` checks the Lean theorem statements and their axiom dependencies.
]

// ============================================================================
// Appendix A: CLI Commands
// ============================================================================

#pagebreak()

#heading(level: 1, numbering: none)[Appendix A · Command Reference]

#block(width: 6.80in)[Invoke every command from the repository root as `python3 lang/ode_tool.py <cmd> ...` (abbreviated `ode <cmd>`). `--target T` selects the target ISA (`x86_64` or `arm64`), `--arch NAME` or `--all-archs` selects calibrated pipeline models, and `--store DIR` (`-S`, repeatable) adds content-addressed module roots. Exit status `0` denotes success or `shown`; `1` denotes refusal, `no proof found`, or a counterexample; `2` denotes a syntax, register, CLI flag, or `budget` error.]

#booktable(
  11, "Command summary for lang/ode_tool.py",
  columns: (6.80in,),
  size: 9.0pt,
  y_inset: 5.4pt,
  ([Command synopsis & behavior (defaults and per-command exit statuses)],),
  [`audit BIN [--expect-contract ID] [--contract FILE] [--verifier V] [--show-contract] [--glossary G] [--json]`\
  `audit LIB --contract A` or `audit RUNNER --contract B --requires A` or `audit OBJ --requires A`\
  `V` is `odeverify`, `verify2` or `both` (default for archives; `odeverify` otherwise). A is a directory of canonical `<ID>.acc` files or one such file, B an executable contract. Exit `0` means `shown` except with `--requires`: then the proof holds if the functions that are called and not there keep the contracts in A.],
  [`spec-test SPEC --call NAME [--arg JSON]... [--store DIR]... [--glossary G]`\
  Evaluates pure `spec fn` `NAME` (canonical `f0` or authored name via `--glossary`) on concrete JSON inputs (`run`). Exit `0` on evaluation.],
  [`canon SPEC [--fn NAME | --contract NAME] [--target T] [--store DIR]... [--out-dir DIR] [--glossary-out G] [--json]`\
  Prints canonical `.acc` and 52-char BLAKE3 ID (`--contract` is a CLI alias for `--fn` on `canon` only); `--out-dir` writes `<ID>.acc`. Exit `0`.],
  [`export-lean TARGET [--out FILE] [--namespace NAME] [--json]`\
  Exports canonical `.accord` definitions from an ELF64 `.o` object (checking `BLAKE3(.accord)` against the exported `accord_<ID>` symbol) or a standalone `.acc` file as Mathlib-free Lean 4 definitions pinned to `contractB32`. Exit `0`.],
  [`hash FILE...`\
  Prints the 52-char lowercase base-32 BLAKE3-256 raw file digest of each `.ode` module (for `use` imports). Exit `0`.],
  [`pack SRC --out OBJ [--fn NAME] [--target T] [--c-abi] [--verifier V]`\
  `    [--store DIR]... [--glossary-out G] [--show-search] [--json]`\
  Proves and audits the entry (last local `fn` by default) and its callees. `pack SRC --target T --contract A --out LIB` instead packs all C exports against A. Each member carries its contract and proof.],
  [`build-runner --contract B --requires A --out RUNNER [--preset P] [--target T] [--verifier V]`\
  Builds a runner archive and checks its conditional proof before the library arrives.],
  [`link OBJ... --out OBJ [--verifier V] [--json]`\
  Makes one object of the first and those that keep the contracts it relies on, and audits it. No proof search.],
  [`link-exec --runner RUNNER --library LIB --requires A --contract B --out BIN [--verifier V]`\
  Checks both archives, binds calls by contract ID and audits the complete Linux executable against B without proof search.],
  [`build-exec --out BIN [--preset P] [--impl primary|alt] [--target T] [--contract FILE] [--verifier V] [--json]`\
  Builds both parts and links in one command. Presets: `b3stdin-stream` (default) and `b3stdin-1k` (one chunk).],
  [`check SRC [--fn NAME]... [--target T] [--verifier V] [--arch NAME] [--all-archs] [--trace]`\
  #h(1.5em)`[--arg REG=VALUE]... [--store DIR]... [--max-bytes N] [--json]`\
  Compile, prove and check with `odeverify` (default) or `both`. Report costs after `shown`. See Table 8 for exits.],
  [`advise SRC [--fn NAME] [--target T] [--asm] [--lanes] [--arch NAME] [--all-archs] [--trace]`\
  #h(1.5em)`[--arg REG=VALUE]... [--store DIR]... [--max-bytes N] [--json]`\
  Inspect instructions and registers (`--asm`), SIMD lanes (`--lanes`) or a sample call (`--trace`). No proof search.],
  [`advise OBJ [--expect-contract ID] [--line N] [--fn SYMBOL] [--target T] [--asm] [--json]`\
  Checks the embedded certificate with both verifiers, then displays proof items. `--line` selects the group containing line `N` of `.accord.proof` (count from 1).],
  [`compare A B [--fn NAME] [--target T] [--verify] [--arch NAME] [--all-archs] [--trace]`\
  #h(1.5em)`[--arg REG=VALUE]... [--store DIR]... [--max-bytes N] [--json]`\
  Compare two sources. Apply limits to both. `--verify` also asks `odeverify` to check each proof.],
  [`refute SRC [--fn NAME]... [--target T] [--cases N] [--seed S] [--store DIR]... [--json]`\
  Concrete fuzzing without Lean; exits `1` with counterexample (`refused with a proof`) if violated, `0` if no counterexample appeared in sampled cases (not a proof).],
  [`serve`\
  Persistent line-delimited JSON stdin/stdout worker reusing loaded instruction tables.],
)

// ============================================================================
// Appendix B: Source, instructions and contracts
// ============================================================================

#pagebreak()

#heading(level: 1, numbering: none)[Appendix B · Grammar for Source, Instructions and Contracts]

#block(width: 6.80in)[Use this appendix to read source files, raw instruction blocks and canonical contracts. The source and contract grammars share the front end in `lang/ode2_parse.py`. For the exact byte spelling of canonical text, see §2.2 and `lang/ode_canon.py`.]

#listing(label: "Lexical rules and top-level declarations in an .ode file", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "// Lexical tokens. A comment starts with // and ends at the next newline.
// Newlines separate instructions in raw assembly. See lang/ode2_parse.py for keywords.
IDENT        ::= [A-Za-z_][A-Za-z0-9_]*
LABEL        ::= '@' [A-Za-z_][A-Za-z0-9_]*
NL           ::= '\\n'
INT          ::= [0-9]+ | '0x' [0-9A-Fa-f]+
STRING       ::= '\"' [^\"\\n]* '\"'
HASH         ::= '\"' [a-z2-7]{52} '\"'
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

// Top-level declarations in an .ode file
file         ::= ( use_decl | called_decl | const_decl | type_decl | record_decl
                 | spec_fn | inline_fn | fn_decl | proto_decl | mixin_decl | module_decl )*
use_decl     ::= 'use' IDENT '=' HASH
called_decl  ::= 'extern' STRING 'fn' IDENT '=' HASH
const_decl   ::= 'const' IDENT ':' type '=' expr
type_decl    ::= 'type' IDENT idx_params? '=' type
record_decl  ::= 'record' IDENT idx_params? '{' (field_decl | fn_decl)* '}'
field_decl   ::= IDENT ':' type ','?
idx_params   ::= '[' (IDENT ':' type (',' IDENT ':' type)* ','?)? ']'

spec_fn      ::= 'spec' 'fn' IDENT idx_params? '(' param_list? ')' '->' type
                 clause* '{' stmt* expr? '}'
inline_fn    ::= 'vartime'? 'inline' 'fn' IDENT ('<' generic (',' generic)* '>')? '(' param_list? ')'
                 ('->' ret_spec)? clause* '{' stmt* '}'
generic      ::= IDENT | 'const' IDENT ':' type
fn_decl      ::= ('extern' STRING)? 'override'? 'vartime'? 'fn' IDENT idx_params? '(' param_list? ')'
                 ('->' ret_spec)? clause* calling_blk? '{' stmt* '}'
proto_decl   ::= 'proto' IDENT needs_cl? '{' (spec_fn | fn_decl)* '}'
mixin_decl   ::= 'mixin' IDENT 'on' IDENT needs_cl? '{' (spec_fn | fn_decl)* '}'
module_decl  ::= 'module' IDENT '=' 'fix' '(' IDENT ('mix' IDENT)* ')'

// Parameters and types
param        ::= 'comptime'? ('out' | 'mut')? IDENT ':' type ('~>' type)?
ret_spec     ::= type | '(' IDENT ':' type ')'
type         ::= ('vartime' | 'align' '(' INT ')')* base_type ('align' '(' INT ')')?
base_type    ::= int_type ('in' bound? ('..' | '..=') bound?)?
               | 'bool' | 'nat' | 'u32x4' | 'u32x16' | IDENT idx_args?
               | '[' expr ']' type | '[' ']' type
               | 'inline' 'fn' '(' fn_ty_params? ')' ('->' type)?
bound        ::= INT | IDENT | '(' expr ')'
int_type     ::= 'u8' | 'u16' | 'u32' | 'u64'
idx_args     ::= '[' expr_list? ']'
fn_ty_params ::= ('out' | 'mut')? type (',' ('out' | 'mut')? type)*
arch         ::= 'x86_64' | 'arm64'

// Contract clauses and register bindings
clause       ::= 'requires' expr_list | 'ensures' expr_list | 'reveal' expr_list
               | 'decreases' expr | 'stack' '(' expr ')' | needs_cl
needs_cl     ::= 'needs' '(' id_list ')'
calling_blk  ::= 'calling' '{' calling_item* '}'
calling_item ::= 'preserves_all' | 'args' '(' reg_bind (',' reg_bind)* ')'
               | 'ret' '(' REG ')' | 'preserves' '(' id_list ')' | 'preserves_vec' '(' id_list ')'
reg_bind     ::= IDENT '=' REG")
]

#listing(label: "Statements and expressions in specifications and machine functions", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "stmt         ::= storage? 'let' IDENT (':' type)? '=' expr
               | storage? 'var' IDENT ':' type (':=' expr)?
               | lvalue ':=' expr | expr '(' expr_list? ')'
               | '{' stmt* '}' | if_stmt | case_stmt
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
case_stmt    ::= 'case' IDENT '{' (case_labels '=>' '{' stmt* '}')+ 'else' '{' stmt* '}' '}'
case_labels  ::= (INT | IDENT) (',' (INT | IDENT))*
lvalue       ::= IDENT | lvalue '[' expr ']' | lvalue '.' IDENT | IDENT '.' width_m '(' expr ')'
width_m      ::= 'u32' | 'u64' | 'u32x4' | 'u32x16'
loop_clause  ::= 'invariant' expr_list | 'decreases' expr

expr         ::= INT | 'true' | 'false' | qident
               | expr '[' expr ']' | expr '[' expr? '..' expr? ']' | expr '.' IDENT
               | expr '(' call_args? ')' | 'old' '(' expr ')'
               | '[' expr_list? ']' | '[' expr 'for' IDENT 'in' expr '..' expr ']'
               | IDENT '{' (IDENT ':' expr (',' IDENT ':' expr)*)? '}'
               | 'if' expr '{' stmt* expr '}' 'else' ('if' expr '{' stmt* expr '}' | '{' stmt* expr '}')
               | case_expr
               | 'inline' 'fn' '(' param_list? ')' ('->' ret_spec)? clause* '{' stmt* '}'
               | unop expr | expr binop expr | '(' expr ')'
call_args    ::= ('out' | 'mut')? expr (',' ('out' | 'mut')? expr)*
case_expr    ::= 'case' IDENT '{' (case_labels '=>' '{' stmt* expr '}')+ 'else' '{' stmt* expr '}' '}'
unop         ::= '!' | '~' | '-'
binop        ::= '+' | '-' | '*' | '+%' | '-%' | '*%' | '/' | '%' | '&' | '|' | '^'
               | '<<' | '>>' | '>>>' | '==' | '!=' | '<' | '<=' | '>' | '>=' | '&&' | '||'")
]

#listing(label: "Assembly blocks and canonical contracts", width: 6.80in, size: 6.60pt)[
  #raw(block: true, "// Raw assembly lines inside `for <arch> asm { ... }` (blank/comment lines ignored)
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

// Structure of a canonical .acc file (exact byte emitter: lang/ode_canon.py)
ocl_file     ::= ocl_top* 'contract' '(' ocl_params? ')' ('->' ret_spec)? '{' clause* '}'
ocl_top      ::= 'const' OCL_C ':' type '=' expr
               | 'spec' 'fn' OCL_F '(' ocl_params? ')' '->' type clause* '{' stmt* expr '}'
ocl_params   ::= ocl_param (',' ocl_param)*
ocl_param    ::= ('out' | 'mut')? OCL_A ':' type ('~>' type)?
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
