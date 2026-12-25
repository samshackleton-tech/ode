// The Ode Language Report, Revision 30 (December 2026).
//
// Code examples are read from tested repository files, repository counts from paper/facts.json
// and paper/measured.json, and audit transcripts recorded from `ode audit`.
// Build (from the repository root):
//   pypy3 paper/render-paper.py

#let rev      = 30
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

Ode separates what a routine _promises_ from how it is _built_. Alice sends one file: an ELF64 object (`.o`) with the instructions, the canonical contract in `.accord` and the certificate in `.accord.proof`. The contract ID is the BLAKE3-256 digest of the canonical text in 52 lowercase base-32 characters. Bob supplies the ID of the contract he wants.

#block(width: 6.80in)[
*What does `shown` mean?* Bob gives that ID and the file to a verifier: `odeverify ID FILE`. The verifier reads the contract, the instructions and the proof in the file itself. It answers `shown` if the contract there has Bob’s ID, the proof shows that the instructions meet it, and the file holds nothing else that a linker acts on. `ode audit` asks one verifier or both, and prints what the contract asks of a caller. Bob relies on three things (§8):
+ *The verifier.* Its answer must be right. For `odeverify` a theorem in Lean says what the answer means, starting from the bytes of the file.
+ *The instruction tables* inside the verifier. His processor must do what they say.
+ *The contract.* It must say all that Bob wants, for his processor and calling convention (§6).

Table 8 gives the evidence for each. A verdict on an object stops at the object. If another linker makes a program of it, Bob also relies on that linker and on the loader to keep the code and its calls. A program made by `ode link` is itself a file that a verifier reads.
]

#fig(
  1,
  "figures/fig1-boundary.svg",
  "What Alice delivers and what Bob checks",
  [The compiler, assembler and prover stay on Alice’s side. The two verifiers share no code. They read the same instruction tables, which a proof compares with a model of AArch64, and tests with processors.],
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

Bob needs to know what result to expect before he can judge a program. A `spec fn` defines the result mathematically. A machine function `fn` must deliver it on every admissible input.

#block(breakable: false)[
  Consider `all_zero`: given `a: []vartime u8`, it returns `true` (`1`) if every byte is zero (`[0, 0]` → `true`; `[0, 7]` → `false`; `[]` → `true`), and may stop early on the first nonzero byte.
  #listing(label: "Authored .ode — paper/examples/all_zero.ode (specification and contract)")[#raw(az_contract, block: true)]
]

`zero_from(a, at)` asks whether every remaining byte is zero. At the end, the answer is `true`. A nonzero byte settles the question the other way. A zero byte leaves the same question about a shorter suffix.

The first call starts at `0`. Each recursive call advances `at` only while `at < a.len`. Thus each read is in bounds, and `a.len - at` falls until the search ends.

The `extern "C" fn` contract promises `result == zeros(a)` and no local stack beyond the return slot. The slice supplies a pointer and a 64-bit length. Its `vartime` annotation permits early exit based on the bytes.

== Value Domains, Machine Types, and Operator Semantics

An address calculation must not wrap. A hash round often must. Table 1 distinguishes exact arithmetic from arithmetic modulo the width of a machine value.

#booktable(
  1, "Values, operations and proof obligations",
  columns: (1.02in, 1.38in, 2.15in, 2.25in),
  size: 7.9pt,
  ([Type], [Values], [Operations], [Machine code and proof]),
  [`nat` / `bool` (spec)], [Natural numbers; truth values represented by 0 and 1], [Exact `+` and `*`; `-` requires a nonnegative result; `/` and `%` require a positive divisor.], [The proof must show that exact results fit their machine type. In code a `bool` occupies a register.],
  [`u8`, `u16`, `u32`, `u64` (spec & code)], [Integers in $[0, 2^w)$; `u64 in lo..hi` excludes `hi`, `..=hi` includes it.], [Exact `+`, `-` and multiplication by a constant; modular `+%`, `-%`, `*%` and `~` wrap at their operands' width. Bitwise `& | ^` and constant scalar shifts by 0 to 63 bits. `>>>` rotates a `u32` right by a constant: 0 to 31 bits in code, 0 to 32 in a specification.], [Parameters and results can give both bounds. A result `u64 in 1..9` promises 1 through 8. Result bounds must be constants. Integer fields allow only a constant upper bound.],
  [Parameter modes], [Read-only unmarked `x: T`, exclusive `out x: T` or `mut x: T`], [Length `a.len`, element `a[i]`, slice `a[lo..hi]` and field `s.field`.], [The verifier checks permissions and disjointness (§3). Arrays of records use strided byte runs.],
  [`u32x4`, `u32x16` (code)], [4 or 16 lanes of 32 bits each], [Per-lane modular arithmetic, bitwise operations, shifts, shuffles and selected cryptographic instructions.], [Four lanes use `xmm` or `v` registers. Sixteen lanes require x86-64 `zmm` registers.],
  [`select(cmp, t, f)` (code)], [Scalar selection], [Both arms evaluate. Both must meet their obligations. Bind calls before the selection.], [`cmp` and `cmov*` on x86-64 or `csel` on AArch64; no branch on the comparison.],
)

*Widths.* A wrap works at the width of its operands, wherever its result goes: for `x, y: u32`, `u64(x +% y)` is $(x + y) mod 2^32$. Operands of two widths use the wider, and a literal or a `nat` takes the other's width (64 bits if neither has one). At 32 and 64 bits each is one machine instruction. Ode has none that wraps at 8 or 16 bits, so there the source must cut the result: `u8(x +% y)`, a store of that width or a mask. A program without the cut is refused.

*Arrays.* An array is the list of its elements. Giving it to a definition changes nothing in it, so a definition of `u8` elements takes no array of `u32`. The bytes of an array `a` of `u32`, the low byte of each element first, are `le_bytes(4, a)`. A function that does two things to one array of words can promise each part: `ensures a[0..8] == f(x), a[8..16] == g(y)`. In the order written, the clauses about `a` cover each of its words once. After a call the caller knows each part by its own definition.

*Definedness.* Floor division `a / b` and remainder `a % b` require `b > 0`; `a - b` on `nat` requires `a >= b`; `a[i]` requires `0 <= i < a.len`. Where that does not hold, the expression and all that is made of it have no value. A verifier accepts a promise only if it has a value for each call that the contract allows.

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
  BLAKE3 `mlgzgund436n3hzum4ehggcm63dhd27vdwnhoguemeqwzd6bqfxa`
]
Appendix B describes the structure of a contract, and the serializer its exact bytes: UTF-8 with LF and one final LF, four-space indentation, a blank line between blocks, decimal literals and no comments. Parameters are numbered in the order of the signature, and definitions at first use, each after those that it calls. The clauses are `requires`, `ensures`, `reveal`, `needs`, `decreases` and `stack`, in this order. The tools of `ode` refuse a contract in any other form. The two verifiers leave that to them: they hash the text that is there.

Table 3 pairs a contract text, or its summary, with its ID.

#booktable(
  3, "Contract IDs: a text to try your own serializer on, and two programs",
  columns: (1.40in, 2.09in, 3.31in),
  size: 7.45pt,
  ([Source / target], [Literal `.acc` (+ trailing LF) or summary], [Exact 52-char BLAKE3-256 ID]),
  [`all_zero` (both)], [Figure 2.], [#text(font: "Menlo", size: 7.1pt, F.all_zero.id)],
  [Constant `42` as `u64` (61 B incl. LF)], [#raw(block: true, "contract () -> u64 {\n    ensures result == 42\n    stack(0)\n}")], [#text(font: "Menlo", size: 7.1pt, "zgqlfan4pwaubyhttpubmhhkjugscqowz5ktm35ysx6sxfjp5mdq")],
  [`quad` (`x86_64`)], [`a0` and `a1` below 100000; `stack(8)`.], [#text(font: "Menlo", size: 7.1pt, F.quad.x86_64_id)],
  [`quad` (`arm64`)], [`a0` and `a1` below 100000; `stack(16)`.], [#text(font: "Menlo", size: 7.1pt, F.quad.arm64_id)],
)

== What a Contract Declares Is So

May Bob believe the types that he reads in a contract? A definition that says `-> u8` and gives 300 would mislead him, although a verifier is right to accept a function that returns 300. So `ode canon` gives a contract an ID only if each value has its declared type, each recursion ends (at the call, the number after `decreases` is above zero, and it falls), and some call meets the `requires`.

`ode` works out the least and the greatest value of an expression from the types of its names and the comparisons around it, as in `if x < 8 { ... }`. Where a value may not fit, write the bound into the definition, where Bob sees it too: a wider type, a cast such as `u8(e)`, or one more comparison. A definition has no `requires` and no ranges, since nothing would hold its uses to them. The verifiers ask none of this: it is about the text, not about the file.

// ============================================================================
// 3. Memory, Stack, and Trace Semantics
// ============================================================================

= Memory Permissions, Stack Accounting, and Trace Policies

#block(breakable: false)[
A contract states an implication. The caller supplies valid buffers, the required stack space, a processor with the specified features and the entry conditions in §§3.2 and 5. The callee must then terminate, meet its postconditions, respect memory permissions, restore the stack pointer and preserved registers, and keep its trace within the specified policy.
]

== Memory Permissions, Aliasing, and Stack Accounting

A machine pointer alone tells the callee neither how many bytes it may access nor which bytes it may change. The contract gives each pointer a length and a permission. For example, `all_zero` receives `[]vartime u8`. It can read bytes in the slice but cannot write them. A zero-length slice permits no read.

In `quad` (§5), the x86-64 caller needs no local frame and its helper needs no stack, but `call` pushes a return address: `0 + 8 + 0 = 8` bytes. See Table 4.

#booktable(
  4, "Memory permission modes, aliasing, access widths, and stack-budget equations",
  columns: (1.42in, 5.38in),
  breakable: false,
  size: 7.9pt,
  ([Resource], [Rules for the caller and callee]),
  [*Permissions*], [An unmarked aggregate parameter `x: T` reads `[p, p + len)` and may alias other read-only parameters. An exclusive `out x: T` writes only. Its `ensures` clause describes the final bytes; the function may also return a scalar. An exclusive `mut x: T` may read entry bytes/words until overwritten and then the values recorded as written. `mut x: T ~> U` specifies a change of type. A loan preserves bytes outside the lent region (Figure 3).],
  [*Separation*], [Regions end at or below $2^64$ and miss the stack frame and return slot. An exclusive region must be disjoint from the other arguments’ regions and from the code. `requires disjoint(a, b, G)` also separates whole blocks of `G` bytes ($G > 0$): `(a + i) / G != (b + j) / G` for all valid `i, j`.],
  [*Width, byte order and alignment*], [Multibyte accesses are *little-endian*. `le_bytes(w, xs)` writes each element in `w` bytes (`w` is 1, 2, 4 or 8). A run of `u32` words requires four-byte alignment. For arbitrary byte addresses use byte buffers with `words` and `bytes_of`. `ode audit` lists the entry’s alignment and separation requirements. `vmovdqu` and `ldr q` allow arbitrary byte addresses; `vmovntdq` requires 16 or 64 bytes of alignment.],
  [*Stack capacity* (`stack(E)`)], [Measure capacity below the entry stack pointer. An ordinary outgoing call costs `R = 8` bytes for its return address on x86-64 and `R = 0` on AArch64. With `L` bytes in the local frame, check each path:\
  • *Leaf:* `L <= E`\
  • *Ordinary call:* `L + R + callee_stack <= E`\
  • *Tail call (`jmp` or `b`):* `L == 0` at the jump and `callee_stack <= E`\
  • *Direct self-recursion:* `L + R + stack(d_next) <= stack(d)`. Use a linear bound `C + D * d` or `C + D * bits(d / K)` with `K > 0`. Here `bits(0) = 0` and `bits(n) = floor(log2(n)) + 1` for positive `n`.],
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
  *One run.* For a linked program whose proof `verdictAll` accepts, `verify_all_sound` establishes `Meets` for each function. At entry the code must lie apart from every region that the function may write (`clear`), and the caller’s obligations must be satisfied (`pre`). The function must return with the result and preservation guarantees of its contract.

  *Two runs.* Take two valid entry states of the same function that agree on the fixed machine state and the permitted inputs and expressions (`traceAgree`, Table 5). The theorem `verify_all_trace` says that any two terminating runs of the plain machine from those states emit identical traces.
]

A sufficient rule is to check every branch condition and every computed memory address for dependence only on permitted values. Slice lengths agree at entry and across calls. Table 5 distinguishes what is fixed from what the contract may disclose.

#booktable(
  5, "Trace-visibility classification (two-run theorem vs. sufficient checking rule)",
  columns: (1.50in, 2.55in, 2.75in),
  size: 7.9pt,
  ([Category], [Implicitly / explicitly allowed in trace], [Notes & example]),
  [*Fixed machine state (`traceAgree`)*], [Entry `rip`, initial `trace`, `rsp`/`sp`, return address (`[rsp..rsp+8)`/`x30`), entry buffer pointers, and slice lengths (`a.len`).], [Equal across the two entry states in `traceAgree` and automatically allowed by the rule for branches and addresses at entry and calls.],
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
  [`ode pack` reports `CONDITIONAL`: `bob` keeps his contract in every program in which the function he calls keeps hers. His object names her contract by the undefined symbol `accord_<ID>`. To audit it, name her contract with `--requires`. When her object arrives, `ode link` puts both into one, without searching for a proof, and audits it in full. It refuses contracts that rely on each other in a circle, since then a call might never end.],
)
Any other linker may join them too: verdicts add up, if each relies only on those before it (`add_up`).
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

#block(width: 6.80in)[Bob wants to rule out two mistakes: checking only part of a file, and checking the right code against the wrong contract. So a verifier takes the whole file and the ID of the contract that Bob chose. Nothing else comes from Alice.]

== One File for Given Contents

#block(width: 6.80in)[
A linker acts on more of an object than its instructions: a flag lets it merge equal pieces of a section, a second table of relocations can change a constant, and code in an LTO section can take the place of `.text`. So for given code, contract and proof there is one file, and a verifier takes no other. It reads these parts, writes the file that Ode writes for them, and compares the two byte for byte.

#block(above: 0.72em, below: 0.72em)[*The file, exactly:* `proof-core/Object.lean` · BLAKE3 `jwxgbitt2rhgp5lvd4ftyrxazj5knpy3zwt7lhvogaeyexv37l4a`]

+ *Header.* Little-endian ELF64 for `EM_X86_64` (62) or `EM_AARCH64` (183): `ET_REL` for an object, `ET_EXEC` for a Linux program. Fields with no use are zero.
+ *Code.* `.text` is the only section that is loaded. It has each function after those it calls, at a multiple of 16, with NOPs between them. Each byte of a function belongs to one of its instructions. An empty `.note.GNU-stack` asks for a stack that is not executable.
+ *Calls.* In an object the displacement of a call or tail jump to a function is zero, and an entry of `.rela.text`, which has them in the order of the code, names the function for the linker: `R_X86_64_PLT32` with addend `-4`, or `R_AARCH64_CALL26` (`bl`) and `R_AARCH64_JUMP26` (`b`) with addend 0. In a program the calls are in place.
+ *Names.* `.symtab` lists the private functions, then the one that is exported: `accord_<ID>`, or `_start` in a program. Last, undefined, come the functions that are called and are not there, each named `accord_<ID>` for the contract it has to keep.
+ *Contract.* `.accord` holds the canonical text. The verifier hashes it and compares the result with Bob’s ID.
+ *Proof.* `.accord.proof` holds the contracts of the private functions and then the proof. No second file or prover can supply it.
+ *Loading.* A program’s first page, at `0x400000`, is read-only. The code follows at `0x401000` and cannot be written. The entry point is `_start`.
]

#block(width: 6.80in)[
*What the linker still does.* It places an object’s code and fills in the calls. The displacement must fit: 32 bits with a sign on x86-64, 26 bits counted in instructions on AArch64. Bob relies on the linker and the loader to keep the code as it is, to resolve each name to the function with that contract, and to keep executable pages write-protected. The exported function follows the platform’s C ABI, whatever its private functions do among themselves.
]

#block(width: 6.80in, breakable: false)[
*Choose what to check.* Use the first mode for a release. A glossary supplies display names only; `--glossary` requires `--show-contract`.
+ *Match.* `--contract ID` names the contract that Bob chose. With any other contract in the file the audit stops. Add `--show-contract` to print it.
+ *Review.* `--show-contract` alone prints the contract in the file, for Bob to read alongside the verdict.
+ *Validate.* With neither, `shown` says that the code meets the contract it carries, whatever that says.
]

#block(width: 6.80in, breakable: false)[
  In this audit of `quad.ode`, a private function and the exported one together have 18 AArch64 instructions, or 72 bytes.
  #listing(label: "Example release-gate audit invocation and output (quad.ode, arm64)", width: 6.80in, size: 6.85pt)[
    #raw(block: true, "$ ode audit quad.o --verifier both --contract khgjjdnjwhd35n25lta5ef4kl6bfmxoawy6hryrbh55ag6c3b3hq\n\nBINARY:   quad.o\n  AUDIT MODE:        match independently expected contract\n  TARGET:            arm64\n  ABI:               AAPCS64 (arm64 C ABI)\n  BLAKE3(binary):    xyslx3lmrxvni4a4buc7ati3yqhxj4att76heuc2eqrtjwho5ffq\n  BLAKE3(contract):  khgjjdnjwhd35n25lta5ef4kl6bfmxoawy6hryrbh55ag6c3b3hq\n  SYMBOL:            accord_khgjjdnjwhd35n25lta5ef4kl6bfmxoawy6hryrbh55ag6c3b3hq\n  OBLIGATIONS:       requires=2 (a0 < 100000; a1 < 100000), needs=none, stack=16\n  RESULT TYPE:       u64\n  TRACE POLICY:      nothing\n  CODE:              2 functions (1 private), 72 B\n  PROOF:             1224 B in .accord.proof\n  VERIFIERS:         odeverify (shown), verify2 (shown)\n  VERDICT:           shown")
  ]
]

#block(width: 6.80in)[
Check `AUDIT MODE` and `VERDICT`, and that `TARGET` and `ABI` are those you need: an ID names a contract and selects no processor. What the caller owes and what the trace may show is in the contract with that ID, which Bob has read. `OBLIGATIONS` and `TRACE POLICY` repeat a part of it. The verdict is the verifiers’ own: `ode audit` prints it, and you can ask them without it.

*Proof records.* Proofs use UTF-8. Writers end lines with LF. Readers also accept CRLF and a final line ending at EOF. Separate words with ASCII spaces, which may repeat or pad a line. Blank lines add no items. No other whitespace or control characters may occur within a line.

Each function has one `for NAME` header, even if it needs no steps. The verifiers check private functions before those that call them. Sparse rows (`d CONST COL:COEF ...`) populate a per-function row dictionary; each atomic `q` record cites premise row IDs and optional `|` combination steps (omitting `|` sums the premises with unit weights). Use `ode advise OBJ --line N` to inspect a group after both verifiers accept it.
]

== Verifier Verdicts vs. Command Exit Statuses

Check the verdict as well as the exit status. A counterexample and a failed search both give status 1, but only the former shows a fault. `CONDITIONAL` (status 0) is `shown` on a condition: that the functions which are called and not there keep the contracts listed. Table 7 distinguishes the other outcomes.

#booktable(
  7, "Verifier verdicts, tool outcomes, exit statuses and limits",
  columns: (1.30in, 1.35in, 2.20in, 1.95in),
  size: 7.85pt, breakable: false,
  ([Outcome], [Tool(s) & exit code], [What happened], [What it does not establish]),
  [#text(font: "Menlo", size: 7.5pt, weight: "bold")[shown]], [`audit`, `pack`: `0`\ `check`: `0` (`2` if over budget)], [All selected verifiers accepted the file for this contract.], [That the contract expresses the desired result, the linker preserves it, or timing is independent of the input.],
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

Can explicit instruction control and proof coexist with competitive throughput? Figure 6 and the following measurements apply to the BLAKE3 builds of Ode’s revision `b16eded`.

== Compact Feasibility Result: Single-Threaded BLAKE3

The experiment used the default 32-byte single-threaded hash. The x86-64 bundle had 19 functions and 3,837 instructions, including 16-way and 32-way AVX-512 kernels. The AArch64 bundle had 8 functions and 1,891 instructions, including a four-way NEON kernel. The comparison used `blake3` 1.8.7, the official library, and BLAKE3-Servil, a faster version of it (one GiB is $2^30$ bytes):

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
Will the code in the file meet the contract Bob chose? When a verifier says `shown`, it has read that file and accepted a proof about the instructions in it.

Bob can ask either of two verifiers, or both. They have no code in common: each has its own reader of files, contracts, instruction tables and proofs.
- *Lean* (`--verifier odeverify`, the default). A theorem says what its answer means, from the bytes of the file on. For the theorem Bob relies on the Lean kernel and three axioms: `propext`, `Classical.choice` and `Quot.sound`. For the verdict he also relies on Lean’s compiler to make a program that computes what the theorem speaks of, and on `Main.lean` to print it.
- *Rust* (`--verifier verify2`). Bob relies on `ode-verify2` and on `rustc`, which compiles it with overflow checks. No theorem covers it, and it needs no Lean.
- *Both* (`--verifier both`). Both must say `shown` of the same bytes. Then only an error that both have could mislead Bob, or one in what both take as given: the instruction tables and the contract.

Table 8 shows where Bob needs assumptions, what the proofs and tests cover and what he must check separately.
]

#booktable(
  8, "Evidence for the verdict and its limits",
  columns: (0.97in, 1.42in, 4.41in),
  size: 8pt,
  x_inset: 6pt,
  y_inset: 5pt,
  breakable: false,
  ([Evidence], [Component], [What Bob needs or can conclude]),
  [*Assumptions*], [Contract identity], [The verifier compares the hash of the contract in the file with the ID that Bob gives. He relies on BLAKE3’s collision resistance: no other text has that ID (§2.2).],
  [], [Instruction tables], [Each row describes an instruction form. On both machines, decoding, register and memory effects, and address calculations must match the processor. Agreement with another model alone cannot establish this.],
  table.hline(stroke: 0.55pt + slate),
  [*Proofs*], [Lean verifier], [Suppose `odeverify` accepts a file for Bob’s ID. Then the contract in the file has that ID, the file is the one for its contents, and its instructions are those that the table reads in its code. From a valid entry state each run ends and meets the contract: `verifyObject_sound` for a function and `program_sound` for a program as it is loaded. Traces and results agree under the policies of §3.2. For `CONDITIONAL`, `add_up` and `program_adds_up` say that verdicts given one by one hold together.],
  [], [AArch64 semantics], [Lean proves agreement for #F.tables.arm64_rows_proved_agree/#F.tables.arm64_rows AArch64 rows against Google DeepMind’s `arm64-semantics` model.],
  table.hline(stroke: 0.55pt + slate),
  [*Tests*], [Processor samples], [Tests exercise #F.tables.x86_rows_run_on_a_processor of #F.tables.x86_rows x86-64 rows and #F.tables.arm64_rows_run_on_a_processor of #F.tables.arm64_rows AArch64 rows on hardware. The remaining rows (#(F.tables.x86_rows - F.tables.x86_rows_run_on_a_processor) x86-64, #(F.tables.arm64_rows - F.tables.arm64_rows_run_on_a_processor) AArch64) require a control transfer, a system call or a data address from a file.],
  table.hline(stroke: 0.55pt + slate),
  [*Other duties*], [Meaning of the contract], [Check that the contract states every required property. That its definitions keep the types they declare is what `ode canon` checks, and no verifier (§2.3).],
  [], [Execution environment], [The Linux model covers reads, writes and exit. Bob assesses other OS behavior, concurrency, allocation, speculation, power, variable latency and changes after linking.],
)

#block(width: 6.80in)[How much code is there to review? Table 9 separates the audit from the proof of soundness. It counts whole files, including comments and blank lines, and omits the Lean kernel, compilers and system libraries.]
#booktable(
  9, "Code for an audit and for the proof of soundness",
  columns: (2.10in, 1.16in, 3.54in),
  align: (left, right, left),
  size: 8pt,
  x_inset: 6pt,
  y_inset: 4.4pt,
  breakable: false,
  ([Component], [Size], [Scope]),
  [Lean verifier and machine model], [#commas(F.lean.model_lines) lines], [#F.lean.model_files files: what `odeverify` is made of, with the readers of files and contracts, the Linux model and #commas(F.lean.core_lines) lines in `Core.lean`.],
  [Independent Rust verifier], [#commas(F.verify2.lines) lines], [#F.verify2.files files in `proof-core/verify2-rs/src/`.],
  [Instruction tables], [#(F.tables.x86_rows + F.tables.arm64_rows) rows], [#F.tables.x86_rows in `core/x86.tab` and #F.tables.arm64_rows in `arm64/arm64.tab`. Each verifier has them inside.],
  [`ode audit`, in Python], [#commas(F.frontend.lines) lines], [#F.frontend.files files that ask the verifiers and print their answers. Bob can ask them himself. Among them is `ode_fit.py`, on which he relies for what §2.3 says of a contract.],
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
  10, "Command summary for lang/ode_tool.py",
  columns: (6.80in,),
  size: 9.0pt,
  y_inset: 5.4pt,
  ([Command synopsis & behavior (defaults and per-command exit statuses)],),
  [`audit FILE [--contract ID] [--requires ID...] [--store DIR]... [--verifier V] [--show-contract] [--glossary G] [--json]`\
  Asks the verifiers about an object or a program. `V` is `odeverify` (default), `verify2` or `both`. With `--requires`, exit `0` means that the proof holds if the functions that are called and not there keep these contracts, whose texts are in the current folder, that of the file or a `DIR`. `audit ARCHIVE --contract ID...` checks an archive of objects against all of these contracts, with both verifiers.],
  [`spec-test SPEC --call NAME [--arg JSON]... [--store DIR]... [--glossary G]`\
  Evaluates pure `spec fn` `NAME` (canonical `f0` or authored name via `--glossary`) on concrete JSON inputs (`run`). Exit `0` on evaluation.],
  [`canon SPEC [--fn NAME] [--target T] [--store DIR]... [--out-dir DIR] [--glossary-out G] [--json]`\
  Prints canonical `.acc` and 52-char BLAKE3 ID; `--out-dir` writes `<ID>.acc`. Exit `0`.],
  [`export-lean TARGET [--out FILE] [--namespace NAME] [--json]`\
  Exports canonical `.accord` definitions from an ELF64 `.o` object (checking `BLAKE3(.accord)` against the exported `accord_<ID>` symbol) or a standalone `.acc` file as Mathlib-free Lean 4 definitions pinned to `contractB32`. Exit `0`.],
  [`hash FILE...`\
  Prints the 52-char lowercase base-32 BLAKE3-256 raw file digest of each `.ode` module (for `use` imports). Exit `0`.],
  [`pack SRC --out OBJ [--fn NAME] [--target T] [--c-abi] [--verifier V]`\
  `    [--store DIR]... [--glossary-out G] [--show-search] [--json]`\
  Proves and audits the entry (last local `fn` by default) and its callees. `pack SRC --target T --contract ID... --out ARCHIVE` packs all C exports, which must keep exactly these contracts. Each member is a file of its own.],
  [`build-runner --contract ID --requires ID... --out OBJ [--store DIR]... [--preset P] [--target T] [--verifier V] [--json]`\
  Builds the part of a program that calls these functions, and checks it before any of them is there.],
  [`link FILE... --out FILE [--requires ID...] [--store DIR]... [--verifier V] [--json]`\
  Makes one file of the first and those that keep the contracts it requires, and audits it. The result is a function or a Linux program, as the first is. Archives of objects are taken too. No proof search.],
  [`build-exec --out FILE [--preset P] [--impl primary|alt] [--target T] [--store DIR]... [--verifier V] [--json]`\
  Builds both parts and links in one command. Presets: `b3stdin-stream` (default) and `b3stdin-1k` (one chunk).],
  [`check SRC [--fn NAME]... [--target T] [--verifier V] [--arch NAME] [--all-archs] [--trace]`\
  #h(1.5em)`[--arg REG=VALUE]... [--store DIR]... [--max-bytes N] [--json]`\
  Compile, prove and check with `odeverify` (default) or `both`. Report costs after `shown`. See Table 7 for exits.],
  [`advise SRC [--fn NAME] [--target T] [--asm] [--lanes] [--arch NAME] [--all-archs] [--trace]`\
  #h(1.5em)`[--arg REG=VALUE]... [--store DIR]... [--max-bytes N] [--json]`\
  Inspect instructions and registers (`--asm`), SIMD lanes (`--lanes`) or a sample call (`--trace`). No proof search.],
  [`advise OBJ [--contract ID] [--line N] [--fn SYMBOL] [--target T] [--asm] [--json]`\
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
                 ('decreases' expr)? '{' stmt* expr? '}'   // no 'vartime', 'align' or 'in'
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
