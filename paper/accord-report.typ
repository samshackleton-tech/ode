// The Accord Language Report (December 2026).
//
// Excerpts are read directly from tested repository files, so the repository
// root is passed to Typst via --root.
// Build (from the repository root):
//   typst compile --root . paper/accord-report.typ paper/ACCORD-REPORT.pdf

#let ink      = rgb("#1C1E21")
#let charcoal = rgb("#2E343D")
#let slate    = rgb("#5B6470")
#let muted    = rgb("#7D8590")
#let rulecol  = rgb("#CFC9BC")
#let accent   = rgb("#9E2A2B")
#let ivory    = rgb("#F7F5F0")
#let sand     = rgb("#EEEBE2")

#let F = json("/paper/facts.json")

// --- Live excerpts read from tested repository files ---

#let excerpt(path, start, stop) = {
  let s = read(path)
  let rest = s.slice(s.position(start))
  rest.slice(0, rest.position(stop) + stop.len())
}

#let az_src = read("/paper/examples/all_zero.ode")
#let az_fn_pos = az_src.position("extern \"C\" fn all_zero(")
#let az_body_pos = az_fn_pos + az_src.slice(az_fn_pos).position("\n{\n")
#let az_authored = az_src.slice(0, az_body_pos).trim(at: end) + "\n{ /* machine body omitted */ }"

#let az_canon = "spec fn f0(a0: []u8, a1: nat) -> bool\n    decreases a0.len - a1\n{\n    if a0.len <= a1 { true } else if a0[a1] != 0 { false } else { f0(a0, a1 + 1) }\n}\n\nspec fn f1(a0: []u8) -> bool\n{\n    f0(a0, 0)\n}\n\ncontract (a0: []vartime u8) -> vartime bool {\n    ensures result == f1(a0)\n    stack(0)\n}"

#let norm_before = "contract (x: u64 in ..=99) -> u64 {\n    requires x >= 1 && x <= 50\n    ensures result == x\n    stack(0)\n}"
#let norm_after = "contract (a0: u64 in 0..100) -> u64 {\n    requires 1 <= a0\n    requires a0 <= 50\n    ensures result == a0\n    stack(0)\n}"

#let poly_hdr = excerpt("/examples/poly1305/poly1305.ode", "extern \"C\" fn poly1305_mac(", "    stack(384)")
#let sha_hdr = excerpt("/examples/sha256/sha256.ode", "extern \"C\" fn sha256_compress(", "    stack(160)").replace("(mut h: [8]u32, block: [64]u8)", "(\n    mut h: [8]u32,\n    block: [64]u8,\n)")
#let b3_exec_raw = read("/examples/b3stdin/carol_b3stdin_x86_64.acc")
#let b3_exec_blk = b3_exec_raw.slice(b3_exec_raw.position("executable {")).trim(at: end)
#let b3_exec_g = b3_exec_raw.slice(b3_exec_raw.position("spec fn f2("), b3_exec_raw.position("spec fn f3(")).trim(at: end)
#let hmac_use = excerpt("/examples/hmac_sha256/hmac_sha256.ode", "extern \"C\" fn sha256_compress =", "y2r6bhp2j4n7swgbrtqpaqavbsfntwc3utheq33derraifim6b6q\"")
#let bob_src = read("/paper/examples/bob.ode").trim(at: end).replace("answer = ", "answer =\n    ").replace(") -> vartime u64", ")\n    -> vartime u64")
#let answer_acc = read("/paper/examples/answer.acc").trim(at: end)

// --- Page: unified 6.80in measure on US Letter (matching ODE.pdf palette & fonts) ---

#set document(title: "Accord: Language Report", date: none)

#set page(
  width: 8.5in,
  height: 11in,
  margin: (top: 0.66in, bottom: 0.62in, left: 0.85in, right: 0.85in),
  header: context {
    let pg = counter(page).get().first()
    if pg > 1 {
      let on_page = query(heading.where(level: 1)).filter(h =>
        h.location().page() == pg
      )
      let prev = query(selector(heading.where(level: 1)).before(here())).filter(h =>
        h.location().page() < pg
      )
      let title = if on_page.len() > 0 {
        on_page.first().body
      } else if prev.len() > 0 {
        prev.last().body
      } else {
        [Accord]
      }
      block(width: 100%, below: 0pt)[
        #set text(font: "Palatino", size: 7.9pt, fill: slate, tracking: 0.06em)
        #grid(
          columns: (1fr, auto),
          [#upper[Accord · Language Report]],
          [#emph(title)],
        )
        #v(3pt)
        #line(length: 100%, stroke: 0.45pt + rulecol)
      ]
    }
  },
  footer: context {
    if counter(page).get().first() > 1 {
      block(width: 100%)[
        #line(length: 100%, stroke: 0.4pt + rulecol)
        #v(4pt)
        #set text(font: "Palatino", size: 8.1pt, fill: slate)
        #grid(
          columns: (1fr, auto),
          [#text(size: 7.6pt, fill: muted)[Accord]],
          [#counter(page).display()],
        )
      ]
    }
  },
)

#set text(font: "Palatino", size: 9.6pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.61em, spacing: 0.84em, first-line-indent: 0pt)
#set heading(numbering: "1.1")

#show heading.where(level: 1): it => {
  block(breakable: false, sticky: true, above: 1.30em, below: 0.56em, width: 100%)[
    #set par(justify: false)
    #if it.numbering != none [
      #text(fill: accent, size: 11.4pt, weight: "bold")[§ #counter(heading).display()]
      #h(0.45em)
    ]
    #text(fill: ink, size: 12.2pt, weight: "bold")[#it.body]
    #block(above: 4pt, below: 0pt, line(length: 100%, stroke: 0.55pt + rulecol))
  ]
}

#show heading.where(level: 2): it => {
  block(breakable: false, sticky: true, above: 1.15em, below: 0.50em, width: 100%)[
    #set par(justify: false)
    #if it.numbering != none [
      #text(fill: accent, size: 9.6pt, weight: "semibold")[#counter(heading).display()]
      #h(0.42em)
    ]
    #text(fill: ink, size: 10.2pt, weight: "bold")[#it.body]
  ]
}

#show raw: set text(ligatures: false)
#show raw.where(block: false): it => box(text(font: "Menlo", size: 0.89em, fill: charcoal)[#it.text])
#show raw.where(block: true): set text(font: "Menlo", size: 7.35pt, fill: ink)

// --- Building blocks ---

#let tabs = counter("tables")

#let fullwidth(body) = block(width: 100%, breakable: false, above: 0.60em, below: 0.64em)[#body]

#let listing(label: none, strong: false, width: 100%, size: 7.3pt, breakable: false, body) = block(
  width: width,
  breakable: breakable,
  fill: if strong { sand } else { ivory },
  stroke: (left: 1.4pt + (if strong { charcoal } else { slate })),
  inset: (left: 9pt, right: 8pt, top: 5.5pt, bottom: 5.5pt),
  above: 0.45em,
  below: 0.58em,
)[
  #if label != none [
    #text(font: "Palatino", size: 7.5pt, fill: if strong { ink } else { slate }, weight: "bold", tracking: 0.03em)[#label]
    #v(2pt)
  ]
  #set par(justify: false, leading: 0.46em)
  #show raw.where(block: true): set text(size: size)
  #body
]

#let paired(left_label, left_code, right_label, right_code, cols: (1fr, 12pt, 1fr), size: 7.0pt, right_strong: false) = fullwidth[
  #grid(
    columns: cols,
    align: (top, top, top),
    [#block(width: 100%, fill: ivory, stroke: (left: 1.4pt + slate), inset: (left: 8.5pt, right: 7.5pt, top: 5.5pt, bottom: 5.5pt))[
      #text(font: "Palatino", size: 7.5pt, fill: slate, weight: "bold", tracking: 0.03em)[#left_label]
      #v(2pt)
      #set par(justify: false, leading: 0.46em)
      #show raw.where(block: true): set text(size: size)
      #raw(left_code, block: true)
    ]],
    [],
    [#block(width: 100%, fill: if right_strong { sand } else { ivory }, stroke: (left: 1.4pt + (if right_strong { charcoal } else { slate })), inset: (left: 8.5pt, right: 7.5pt, top: 5.5pt, bottom: 5.5pt))[
      #text(font: "Palatino", size: 7.5pt, fill: if right_strong { ink } else { slate }, weight: "bold", tracking: 0.03em)[#right_label]
      #v(2pt)
      #set par(justify: false, leading: 0.46em)
      #show raw.where(block: true): set text(size: size)
      #raw(right_code, block: true)
    ]],
  )
]

#let caption(kind, num, title) = block(width: 100%)[
  #set par(justify: false, leading: 0.48em)
  #text(size: 8.2pt, fill: accent, weight: "bold")[#kind #num.]
  #h(0.35em)
  #text(size: 8.2pt, fill: ink, weight: "bold")[#title.]
]

#let booktable(num, title, columns: auto, align: left, size: 8.05pt, x_inset: 5.5pt, y_inset: 4.5pt, breakable: true, header, ..rows) = block(width: 100%, breakable: breakable, above: 0.82em, below: 0.78em)[
  #tabs.step()
  #block(sticky: true, below: 5pt)[#caption("Table", num, title)]
  #set text(size: size)
  #set par(justify: false, leading: 0.48em)
  #show raw.where(block: false): it => box(text(font: "Menlo", size: 0.92em, fill: charcoal)[#it.text])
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

#block(width: 100%)[
  #text(size: 8.0pt, fill: accent, weight: "bold", tracking: 0.14em)[LANGUAGE REPORT · CANONICAL CONTRACTS]
  #v(4pt)
  #text(size: 22pt, weight: "bold", fill: ink)[Accord]
  #v(2pt)
  #text(size: 11.6pt, style: "italic", fill: slate)[Nameless, Content-Addressed Contracts for Verified Machine Code]
  #v(7pt)
  #line(length: 100%, stroke: 0.9pt + ink)
  #v(5pt)
  #grid(
    columns: (1fr, auto),
    [#text(size: 8.3pt, style: "italic", fill: slate)[Syntax, canonical serialization, value and machine semantics, and reliance boundaries.]],
    [#text(size: 8.2pt, fill: slate)[December 2026]],
  )
]

#v(0.75em)

Bob needs a compiled routine from Alice: a hash, a message authentication code, or a parser running on x86-64 or AArch64. Can Bob write, compile, and prove his caller before Alice delivers any code? When both objects arrive, can Carol verify the composed binary against a contract she chose—without relying on Alice’s compiler, Bob’s compiler, or either party’s prover?

#v(0.15em)

*Accord* is the contract language used by the Ode toolchain to answer those questions. An Accord file (`.acc`) is *nameless*: it identifies a promise solely by the cryptographic hash of its self-contained mathematical specification and machine-level obligations, carrying no author-chosen symbol name (§2). Every delivered ELF64 object embeds that canonical text in `.accord`, its proof certificate in `.accord.proof`, and the linker symbol `accord_<ID>`. Two independent verifiers—`odeverify` in Lean 4 (de Moura & Ullrich, 2021), backed by a machine-checked soundness proof, and `ode-verify2` in Rust—read the canonical contract and machine instructions directly from the delivered bytes.

// ============================================================================
// 1. The Contract Boundary
// ============================================================================

= The Contract Boundary

Consider a routine that checks whether every byte in a slice is zero. On `[0, 0]` and `[]` it returns `true`; on `[0, 7]` it returns `false`. The author writes readable names in Ode source; canonicalization strips author names and emits the 15-line canonical `.acc` text (counting blank separator lines) whose digest identifies the promise.

#listing(label: "Authored Ode source (all_zero.ode)", size: 7.15pt)[#raw(az_authored, block: true)]
#listing(label: "Canonical Accord (.acc, " + str(F.all_zero.canonical_lines) + " lines, 307 B) · ID " + F.all_zero.id, strong: true, size: 7.15pt)[#raw(az_canon, block: true)]

In the contract above, `ensures result == f1(a0)` states the return value, `stack(0)` caps local stack usage at zero bytes beyond the return slot, and `vartime` permits early exit on the first nonzero byte (so the instruction and memory-address trace may depend on the input bytes, making side-channel trace policy explicit, §4.1). Every identifier inside the canonical text—`f0`, `f1`, `a0`, `a1`—is fixed mechanically by the contract’s structure: renaming `zero_from` to `scan` or `a` to `buf` yields identical canonical bytes and the identical contract ID (`accord_<ID>` in ELF symbol tables), whereas omitting `vartime` or raising `stack(0)` to `stack(16)` yields a distinct ID.

A party’s *reliance set* for a conclusion is the set of components whose failure could invalidate that conclusion (Miller, 2006). For Carol’s conclusion that a binary keeps her contract, her reliance set contains the verifiers, the instruction tables (the machine-semantics tables for x86-64 and AArch64), her chosen contract text, and the OS loader; checking the contract ID directly against the delivered bytes binds meaning to the contract text itself. Three roles meet at an Accord boundary, summarized in Table 1.

#booktable(
  1, [Actors, artifacts, and reliance sets around an Accord contract],
  columns: (0.85in, 1.85in, 1.95in, 2.15in),
  breakable: true,
  ([Actor], [Supplies], [Checks], [Relies on (for the conclusion)]),
  [*Alice*\ (supplier)], [ELF64 object `.o` carrying machine code, `.accord`, and `.accord.proof`.], [Compiles, proves, and runs both verifiers (`ode pack`) on the delivered `.o`.], [For `shown` on her `.o`: the verifiers she runs and the instruction tables.],
  [*Bob*\ (caller)], [Caller source naming Alice's 52-character ID (`extern "C" fn f = "<52>"`) and its `.acc` file.], [Proves and verifies his caller (`conditional`) before Alice delivers code.], [For `conditional`: his chosen `.acc` text, the verifiers, and the instruction tables.],
  [*Carol*\ (auditor)], [Her chosen 52-character contract ID(s) and the delivered `.o`, archive, or executable.], [Runs `odeverify ID FILE` and `ode-verify2 ID FILE` directly on the delivered bytes.], [For `shown`: the verifiers, the instruction tables, her contract text, and the OS loader (§5).],
)

#block(width: 100%, breakable: false, above: 0.45em, below: 0.72em)[
  In a typical workflow, Bob verifies his caller against Alice’s `.acc` file and obtains `conditional`; once Alice delivers her object and both are linked, Carol audits the combined file against her chosen ID and obtains `shown`. Tools distinguish four proof verdicts:
  #block(width: 100%, above: 0.60em, below: 0.60em)[
    #set par(justify: false, leading: 0.55em, spacing: 0.34em)
    - `shown`: both verifiers accepted the delivered ELF64 file against the chosen contract ID, with no external callee contracts remaining.
    - `conditional`: the file meets its contract in every program where each listed external `accord_<ID>` callee keeps its contract; acyclic linking composes these verdicts into `shown` (§5).
    - `refused with a proof`: concrete execution under the instruction tables refuted the code with a reproducible counterexample input.
    - `no proof found`: the prover stopped without a certificate; the code may still meet its contract.
  ]
  *Testing outcome.* Concrete evaluation of a `spec fn` on sample inputs (`ode spec-test`) reports `run`, which is a test and never a proof.
]

// ============================================================================
// 2. Canonical Form and Content Identity
// ============================================================================

= Canonical Form and Content Identity

Two authors who write the same promise independently—using different parameter names, comments, module splits, or helper orderings—should obtain the same contract ID. A small example illustrates how canonicalization normalizes bounds, comparisons, conjunctions, and parameter names into exact bytes (`121 B`, ID `ho57lvnlvhwx4bwza6oq6xkjwjaulishfedc4aqqtvnkjproj3za`):

#paired(
  "Authored contract (before canonicalization)", norm_before,
  "Canonical Accord (121 B, after canonicalization)", norm_after,
  size: 7.0pt, right_strong: true,
)

Canonicalization is a deterministic syntactic normalization: it standardizes names, formatting, and a fixed set of clause rewrites while preserving expression structure, so `a + b` and `b + a` receive distinct IDs. Table 2 shows which parts of an authored `.ode` source enter `.accord` (and therefore affect the contract ID) and which private implementation details stay out—specifically register-convention manifests (`calling`), compile-time code templates (`inline fn`), stack-slot placement hints (`frame`), and per-architecture machine code blocks (`for <arch>`).

#booktable(
  2, [Inputs to canonical `.accord` text and the 52-character BLAKE3-256 contract ID],
  columns: (1.55in, 0.85in, 4.40in),
  breakable: true,
  ([Item], [Enters ID?], [Canonicalization rule]),
  [Reachable `const` / `spec fn`], [*Yes*], [Inlined across imports, deduplicated and ordered by structural digest (`C0`, `f0`, ...), renamed by position (`a0`, `v0`, ...).],
  [Parameters, modes, `vartime`], [*Yes*], [Signature order, `out`/`mut`, `vartime`, `align(N)`, integer refinements (`in lo..hi`, `{ x: T | P }`), and return type.],
  [`requires`, `ensures`, `reveal`], [*Yes*], [Normalized (`<`/`<=`, split `&&`, expanded `disjoint`), sorted where order-independent, and emitted in fixed clause order.],
  [`needs`, `decreases`, `stack`], [*Yes*], [Caller duties and recursion measure: required CPU extensions and stack limits are part of the contract.],
  [Author names and comments], [No], [Stripped before hashing. Optional JSON glossaries map `f0`/`a0` back to readable names for display only.],
  [`calling`, `inline fn`, `frame`], [No], [Private register manifests, compile-time templates, and stack-slot placement stay out of `.accord`.],
  [`for <arch>` machine bodies], [No], [x86-64 and AArch64 implementations with identical obligations share one ID (`all_zero`); different stack limits or `needs` clauses yield distinct IDs.],
)

== Canonicalization Rules

In general, canonicalization produces exact UTF-8 bytes in six deterministic steps:

#block(width: 100%, above: 0.42em, below: 0.68em)[
  #set par(justify: false, leading: 0.54em, spacing: 0.38em)
  1. *Reachability and erasure.* Inline every `const` and `spec fn` reachable from the contract root across imports; drop unreachable helpers, comments, `calling` blocks, `inline fn` templates, `frame` hints, and `for <arch>` machine bodies.
  2. *Clause normalization.* Rewrite `a > b` to `b < a` and `a >= b` to `b <= a`. For integer refinements with literal bounds: fold inclusive `lo..=hi` to `lo..(hi + 1)` as a decimal literal, fill an omitted lower bound `..hi` as `0..hi`, drop an upper bound equal to $2^w$ (`lo..` without upper limit), and drop `0..` back to bare `uW` (thus `u64 in ..=99` becomes `u64 in 0..100`, while `u8 in 0..=255` becomes `u8`). Split top-level `&&` conjunctions in `requires` and `ensures` into separate clauses, and expand `disjoint(a, b, ..., G)` into sorted pairwise `disjoint(x, y, G)` clauses.
  3. *Structural dependency ordering.* Compute a *structural digest* for each reachable `const` and `spec fn` by hashing its normalized syntax tree with bound names replaced by positional indices, callee references replaced by their own structural digests, and direct self-calls replaced by a fixed self-marker. Deduplicate definitions with equal digests, then emit `const` declarations (`C0`, `C1`, ...) followed by `spec fn` declarations (`f0`, `f1`, ...) in topological dependency order, breaking ties by ascending digest.
  4. *Positional renaming.* Number parameters left to right as `a0`, `a1`, ... inside each `spec fn` and `contract (...)`. Number `let` bindings and comprehension variables as `v0`, `v1`, ... in preorder, resetting to `v0` at each `spec fn` body and at each contract clause.
  5. *Fixed clause order and formatting.* Emit top-level declarations separated by one blank line, four-space indentation, decimal integer literals, Unix LF endings, and one trailing LF. Inside `contract { ... }`, emit `requires`, `ensures`, `reveal`, `needs`, `decreases`, `stack` in that order, sorting `requires` and `reveal` items by UTF-8 byte order and `needs` feature names alphabetically. Inside `executable { ... }`, emit `requires`, `ensures`, `needs`, `stack` in that order.
  6. *Idempotence and digest.* Canonicalizing canonical `.acc` text yields identical bytes. Hash those UTF-8 bytes with standard BLAKE3-256 (O’Connor et al., 2020) and encode the 256 bits in lowercase RFC 4648 base-32 without `=` padding (256 bits plus 4 trailing zero bits divide into $260 / 5 = 52$ characters in `[a-z2-7]{52}`), giving standalone file `<52>.acc` and ELF symbol `accord_<52>`.
]

== Test Vectors and Display Glossaries

Table 3 gives exact UTF-8 byte sizes, line counts (newline-delimited lines including blank separators and the final LF), and BLAKE3-256 IDs for eight test vectors covering six contracts. Two pairs illustrate platform-dependent caller duties: `quad` computes $4(x + y)$ via a leaf helper, so x86-64 needs 8 bytes for the pushed return address while AArch64 saves `x30` in a 16-byte local frame (§4.1); `b3stdin` requires `needs(avx)` on x86-64 and only baseline instructions on AArch64.

#booktable(
  3, [Canonical Accord test vectors (UTF-8 byte size, line count, and BLAKE3-256 ID)],
  columns: (1.28in, 2.22in, 3.30in),
  size: 7.45pt,
  breakable: false,
  ([Contract], [Canonical size & summary], [Exact 52-character BLAKE3-256 ID]),
  [Constant `42`], [4 lines, 61 B: `() -> u64`, `ensures result == 42`, `stack(0)`.], [#text(font: "Menlo", size: 7.05pt, fill: charcoal)[zgqlfan4pwaubyhttpubmhhkjugscqowz5ktm35ysx6sxfjp5mdq]],
  [`all_zero` (both ISAs)], [15 lines, 307 B (printed in §1).], [#text(font: "Menlo", size: 7.05pt, fill: charcoal, F.all_zero.id)],
  [`quad` (`x86_64`)], [`a0, a1: u64 in 0..100000`, `stack(8)`.], [#text(font: "Menlo", size: 7.05pt, fill: charcoal, F.quad.x86_64_id)],
  [`quad` (`arm64`)], [`a0, a1: u64 in 0..100000`, `stack(16)`.], [#text(font: "Menlo", size: 7.05pt, fill: charcoal, F.quad.arm64_id)],
  [`sha256_compress`], [92 lines, 2,609 B: `mut [8]u32`, `[64]u8`, `stack(160)`.], [#text(font: "Menlo", size: 7.05pt, fill: charcoal)[y2r6bhp2j4n7swgbrtqpaqavbsfntwc3utheq33derraifim6b6q]],
  [`poly1305_mac`], [133 lines, 4,543 B: `out [16]u8`, `[32]u8`, `[]u8`, `reveal a2.len`, `stack(384)`.], [#text(font: "Menlo", size: 7.05pt, fill: charcoal)[ebiqfuj3hcjoelqj46v66vvs4yuagdhllqjx5hudayd7vlnplgia]],
  [`b3stdin` (`x86_64`)], [93 lines, 2,844 B: `executable`, `stdin.len <= 1024`, `needs(avx)`, `stack(8192)`.], [#text(font: "Menlo", size: 7.05pt, fill: charcoal)[6jikghoc5w3vudhi4ql7ommryg7erni6lhwhs7nvz42tqpixgbmq]],
  [`b3stdin` (`arm64`)], [92 lines, 2,829 B: `executable`, `stdin.len <= 1024`, `stack(8192)`.], [#text(font: "Menlo", size: 7.05pt, fill: charcoal)[kca6xgtzo7yfa5swjjuckuzl645fuzi6bxgys2nxlpsdi7zofrca]],
)

An author may publish an optional JSON glossary mapping canonical names (`C0`, `f0`, `f0.a0`, `a0`) back to descriptive names. Display tools apply that map with scope-aware collision avoidance so existing canonical names are preserved; verifiers hash only the raw canonical bytes.


// ============================================================================
// 3. Value Domains, Types, and Expression Semantics
// ============================================================================

= Value Domains, Types, and Expression Semantics

Consider three small expressions: with `x: u32`, `x +% 1` wraps modulo $2^(32)$, whereas `x + 1` computes the exact integer sum; with literals alone, `1 -% 2` evaluates to $2^(64) - 1$; and passing `a: [2]u64` where `[]u8` is expected is refused because an array denotes its list of elements (to obtain its 16 little-endian bytes, write `le_bytes(8, a)`). Separating mathematical specifications from machine registers lets a contract distinguish exact address calculations from modular cryptographic rounds and make every partial operation explicit.

Every Accord specification expression is pure, deterministic, and evaluates in the verifier’s semantic model to one of three value kinds: an exact mathematical integer, a boolean (represented in machine registers as `0` or `1`), or a finite list of values. In the semantic model, division by zero, subtraction below zero (`a - b` when $a < b$), indexing outside `[0, a.len)`, or non-terminating recursion is undefined. A verifier accepts a contract promise only when its specification expression is defined on every admissible input.

== Types, Arithmetic, and Definedness

Table 4 summarizes Accord’s core specification types, operators, and definedness rules.

#booktable(
  4, [Accord core specification types, operators, and definedness rules],
  columns: (1.02in, 1.32in, 2.36in, 2.10in),
  breakable: false,
  ([Type / group], [Domain], [Operations], [Width & definedness rules]),
  [`nat` and `u8`..`u64`, `usize` (exact)], [$NN$ (`nat`); $[0, 2^w)$ for `uW` (`usize` has $w = 64$).], [Exact `+`, `-`, `*`, `/`, `%`; comparisons `<`, `<=`, `==`, `!=`; casts `u8(e)`..`u64(e)` computing $e mod 2^w$.], [Exact operations never wrap; `a - b` requires $a >= b$; `a / b` and `a % b` require $b > 0$.],
  [Wrapping & bitwise], [Machine-width integers (`u8`..`u64`, `usize`).], [Binary wrapping `+%`, `-%`, `*%`; unary complement `~`; bitwise `&`, `|`, `^`.], [Binary wrapping ops wrap at the wider operand's width ($64$ bits when neither has fixed width, e.g., `1 -% 2` $= 2^(64) - 1$).],
  [Shifts & rotates], [Machine-width integers.], [Constant shifts `<<`, `>>` ($k in 0..64$); right-rotate `>>>` (`u32`: $0..32$, `u64`: $0..64$).], [`<<` and `>>` compute exact $x dot 2^k$ and $floor(x / 2^k)$; `>>>` rotates within the operand's width.],
  [`bool`], [Truth values (`false`, `true`)], [Logical `!`, `&&`, `||`, `==`, `!=`, and `if c { a } else { b }`.], [`&&`, `||`, and `if` evaluate lazily. Comparisons do not chain.],
  [`[N]T`, `[]T`], [Finite list of `T` ($N > 0$ or slice).], [`a.len`, `a[i]`, `a[lo..hi]`, `[e0, ...]`, `[e for v in lo..hi]`, `a with [i: v]`, `words(a)`, `bytes_of(a)`, `le_bytes(w, a)`.], [`a[i]` requires $0 <= i < a."len"$; `a[lo..hi]` requires $0 <= "lo" <= "hi" <= a."len"$. Array arguments must match the callee's element width (refusing e.g. `[2]u64` for `[]u8`).],
  [Refinements], [Subset of `int_ty`: `in lo..hi`, `{ x: T | P }`.], [Contract parameters; scalar results allow `in lo..hi` with constant bounds.], [Enters caller preconditions (parameters) or callee postconditions (results); `spec fn` definitions carry no preconditions and therefore omit refinements.],
)

*Built-in helpers and array views.* Contracts also provide functional list updates and little-endian byte/word views:
#block(width: 100%, above: 0.42em, below: 0.65em)[
  #set par(justify: false, leading: 0.54em, spacing: 0.32em)
  - `lo(x)` and `hi(x)` extract the low 32 bits ($x mod 2^(32)$) and high 32 bits ($floor(x / 2^(32)) mod 2^(32)$) of a nonnegative integer; `counter(x)` computes $x mod 2^(64)$.
  - `words(b)` converts a byte list whose length is a multiple of 4 into little-endian 32-bit words (`b[4k] + 256*b[4k+1] + 65536*b[4k+2] + 16777216*b[4k+3]`); `bytes_of(ws)` is its inverse ($4 dot "ws"."len"$ bytes).
  - `le_bytes(w, xs)` generalizes `bytes_of` to constant element widths $w in {1, 2, 4, 8}$ bytes per element. Byte-view reads `a.u16(off)`, `a.u32(off)`, and `a.u64(off)` read a little-endian integer starting at byte offset `off` within byte array `a`.
  - `a with [i: v]` denotes a copy of list `a` with element `i` replaced by `v` (requiring $0 <= i < a."len"$). `select(c, a, b)` equals `a` when `c` holds and `b` otherwise, matching branchless selection in code.
]

Recursive `spec fn` definitions carry a `decreases E` measure. Before issuing a contract ID, `ode canon` checks that `E` stays nonnegative and strictly falls at every recursive call; during proof checking, `odeverify` and `ode-verify2` check each definition’s exact unfolding (replacing `f(args)` with its body under those arguments). A `spec fn` body consists of sequential `let` bindings followed by a tail expression. Below is `f2` from the canonical `b3stdin` contract—the BLAKE3 quarter-round `G`—binding `v0` to the wrapping 32-bit sum `a0[0] +% a0[1] +% a1`, `v1` to `(a0[3] ^ v0) >>> 16`, and returning the four updated words:

#listing(label: "Canonical spec fn — BLAKE3 quarter-round G (f2 in b3stdin)", width: 100%, size: 7.2pt)[#raw(b3_exec_g, block: true)]

// ============================================================================
// 4. Function Contracts and Executable Contracts
// ============================================================================

= Function Contracts and Executable Contracts

An Accord file ends with either a *function contract* (`contract (...) [-> T] { ... }`), specifying a C-ABI library entry point, or an *executable contract* (`executable { ... }`), specifying a complete Linux ELF64 program over `stdin` and `stdout`.

== Function Contracts: Memory, Stack, and Trace Policy

Why include memory permissions, stack bounds, and trace rules alongside functional equations? Machine code operates on shared raw pointers, finite stacks, and observable instruction and cache-line traces; a functional equation alone cannot rule out buffer overruns, stack overflow, or key-dependent branches. A function contract therefore separates *caller duties* (admissible values, valid and disjoint buffers, stack space, and CPU features `needs(...)`) from *callee guarantees* (termination, restored callee-saved registers and stack pointer, preservation of memory outside exclusive writable parameters, `ensures` postconditions, and architectural trace policy).

Two authored `.ode` contract headers show mutable word state, write-only outputs, and selective trace disclosure:

#paired(
  "Authored header — in-place word state (sha256_compress)", sha_hdr,
  "Authored header — selective trace disclosure (poly1305_mac)", poly_hdr,
  size: 6.9pt,
)

In `sha256_compress`, `mut h: [8]u32` grants exclusive read/write access to 32 four-byte-aligned bytes, `old(h)` denotes the entry value of `h`, and neither `h` nor `block` carries `vartime`, so every branch and memory address stays independent of both buffers. In `poly1305_mac`, `out tag: [16]u8` is exclusive and write-only, `key` and the bytes of `msg` are kept out of the trace, and `reveal msg.len` permits control flow and addresses to depend only on message length; canonicalization converts `0x10000000` into decimal `268435456` and renumbers identifiers. Table 5 lists the machine obligations enforced by `odeverify` and `ode-verify2`.

#booktable(
  5, [Memory permissions, aliasing, alignment, stack bounds, and trace policies],
  columns: (1.28in, 5.52in),
  breakable: true,
  ([Obligation], [Rules checked by `odeverify` and `ode-verify2`]),
  [*Calling convention & arity*], [External contracts use SysV AMD64 on x86-64 (at most 6 argument registers) and AAPCS64 on AArch64 (at most 8 argument registers). A slice `[]T` takes two registers (pointer and length); a fixed `[N]T` takes one pointer. Parameters cannot be named `result`.],
  [*Permissions & exclusivity*], [• Plain `x: [N]T` or `x: []u8`: read-only; may alias other read-only arguments.\ • Exclusive `out x: [N]T`: write-only; must be promised whole (`ensures x == E`, or ordered partitions `x[0..k] == E1, x[k..N] == E2` for `[N]u32`).\ • Exclusive `mut x: [N]T`: reads entry values (`old(x)`) and writes final values. Every byte outside exclusive writable parameters stays equal to entry.],
  [*Separation & alignment*], [No buffer wraps past the 64-bit address space or overlaps the stack frame and return slot. Each `out`/`mut` buffer is disjoint from all other arguments and executable code. `requires disjoint(a, b, G)` separates $G$-byte blocks ($G$ a power of two). `align(N)` and `requires aligned(x, N)` require $N$-byte alignment ($N$ a power of two); `[N]u32` requires 4-byte alignment.],
  [*Stack capacity* `stack(S)`], [Upper bound $S$ on bytes below the entry stack pointer so no call overflows the caller's stack, checked along every path and recursive call by the stack-budget equations below.],
  [*Trace policy* (`vartime`, `reveal`)], [• The architectural _trace_ is the sequence of executed instruction addresses and accessed memory addresses (including prefetches).\ • Entry pointers, slice lengths, `rip`, `rsp`/`sp`, and return addresses may always show in the trace; by default, scalar values and buffer bytes are kept out of the trace.\ • `vartime T` permits a parameter's values in the trace; `reveal E` permits only the value of pure expression `E`. Speculation, power draw, and variable instruction latency lie outside this model.],
)

*Stack-budget equations.* Let $L$ be the function’s local stack frame and $R$ the call-instruction return slot ($R = 8$ on x86-64, where `call` pushes a return address; $R = 0$ on AArch64, where `bl` writes `x30`). Every path and recursive call must satisfy:
$ "Leaf:" quad L <= S, wide "Call:" quad L + R + S_"callee" <= S, wide "Tail jump:" quad L = 0 and S_"callee" <= S. $
For example, in `quad` calling a leaf helper ($S_"callee" = 0$), x86-64 uses $L = 0, R = 8$ (`stack(8)`), while AArch64 saves `x30` in a 16-byte local frame ($L = 16, R = 0$, `stack(16)`). Direct self-recursion (`decreases x`) accepts a linear stack bound $C + D dot x$ or a logarithmic bound $C + D dot "bits"((x - s) / K)$ with constants $s >= 0, K > 0$ (where $"bits"(0) = 0$ and $"bits"(n) = floor(log_2 n) + 1$ for $n > 0$—for example, `stack(64 + 32 * bits(n / 1024))` for binary tree recursion).

== Executable Contracts

An *executable contract* specifies a complete, statically linked Linux ELF64 program (`_start`) directly over its `stdin` and `stdout` byte streams, extending verification across the entire executable binary. An optional `requires stdin.len <= N` (or `< N`) bounds input length, `ensures stdout == E` specifies every output byte, `needs(...)` lists required CPU extensions, and `stack(M)` gives a stack budget that is a multiple of 16 bytes (matching the 16-byte stack granularity of Linux ELF entry). Below is the `executable` block of `b3stdin`, where sibling definitions `f10` (BLAKE3 digest over `stdin`) and `f7` (64-character lowercase hex plus newline) reside in the same canonical `.acc` file:

#listing(label: "Canonical executable contract block (b3stdin, x86-64)", width: 100%, size: 7.2pt)[#raw(b3_exec_blk, block: true)]

// ============================================================================
// 5. Independent Composition, Delivery, and Reliance Boundaries
// ============================================================================

= Independent Composition, Delivery, and Reliance Boundaries

Why let a caller finish before its callee is implemented? Large systems are developed across teams and machines; Accord lets Bob declare an external dependency purely by its 52-character contract ID and prove his caller conditionally against that standalone `.acc` file.

#paired(
  "Caller before delivery (bob.ode)", bob_src,
  "Callee contract (answer.acc · ID em5gufx4...)", answer_acc,
  size: 6.9pt, right_strong: true,
)

In `bob.ode`, `x: u64 in 0..50` gives $x <= 49$, so $x + 50 <= 99 < 100$, meeting `answer`’s precondition `a0: u64 in 0..100` (contract ID `em5gufx4cjqtq4nlk35l4xj3sfuz6be5ooz3ijyopqd4ctho5eka`, shown in `bob.ode`). Since `answer.acc` promises `stack(0)`, Bob’s `stack(16)` cap satisfies $L + R + S_"callee" <= 16$ on both x86-64 ($0 + 8 + 0 <= 16$) and AArch64 ($16 + 0 + 0 <= 16$). The same mechanism scales to composed cryptographic protocols: in `hmac_sha256.ode`, Bob declares FIPS 180-4 SHA-256 block compression by its Table 3 contract ID—

#listing(label: "Contract-hash dependency in RFC 2104 HMAC-SHA256", width: 100%, size: 7.2pt)[#raw(hmac_use, block: true)]

—and verifies HMAC-SHA256 (`conditional`) before Alice delivers SHA-256 machine code. Once Alice delivers her object for that SHA-256 contract ID (Table 3), `ode link` joins both objects into one file, verifies that the call graph is acyclic, and runs both verifiers directly on the linked result to produce `shown`.

== Author Checks, Recipient Verification, and Reliance Sets

Contract canonicalization and verification divide cleanly between author and recipient. Before issuing a contract ID, `ode canon` checks declared integer type fit, recursion termination, and satisfiability of `requires`. At audit time, `odeverify` and `ode-verify2` parse the delivered ELF64 bytes directly, hash `.accord` against Carol’s chosen `ID`, verify whole-file section reconstruction (rejecting extra code, data, or relocations a linker could act on), and replay `.accord.proof` independently. At run time, Carol relies on the OS loader to map the verified ELF bytes into memory intact (and on an external linker only when linking library objects outside `ode link`).

Table 6 inventories Carol’s reliance set when `ode audit FILE --contract ID` reports `shown`.

#booktable(
  6, [Carol's reliance set for a #raw("shown") verdict on an Accord contract],
  columns: (1.38in, 1.38in, 4.04in),
  breakable: false,
  ([Component], [Role], [What Carol relies on it for, and the justification]),
  [`odeverify`\ (Lean 4)], [Primary verifier], [Soundness from ELF bytes to machine execution: machine-checked Lean 4 theorems guarantee that every `shown` verdict entails contract satisfaction, trace equivalence, and acyclic composition under Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).],
  [`ode-verify2`\ (Rust)], [Independent verifier], [Separate implementation reading the same `.o` and `.accord.proof` bytes; cross-checks every verdict independently of Lean's runtime and code.],
  [Instruction tables], [x86-64 & AArch64 ISA], [Reliance assumption that physical CPU behavior matches the table semantics; AArch64 rows are proved against `arm64-semantics` (Google DeepMind, 2025), and both tables are cross-checked against hardware.],
  [Chosen contract\ (`<52>.acc`)], [Carol's specification], [The contract text expresses everything Carol intends—value, memory permissions, stack cap, CPU features, and trace policy—for her ABI.],
  [OS loader (and external linker)], [Runtime placement], [Maps verified bytes into memory intact and binds calls to verified entries (linked executable contracts verified as whole programs rely solely on the OS loader).],
  [Compiler, prover, display glossaries], [Author-side artifacts], [Producing tools whose outputs are checked by both verifiers; any fault in compilation, proof discovery, or glossary renaming causes verification to refuse.],
)

// ============================================================================
// Appendix A: Concrete Grammar of Accord (.acc)
// ============================================================================

#pagebreak(weak: true)
#heading(level: 1, numbering: none)[Appendix A · Concrete Grammar of Accord (`.acc`)]

#block(width: 100%, above: 0pt, below: 0.55em)[
  #set par(justify: false)
  This EBNF specifies the syntax accepted by both contract readers (`odeverify` and `ode-verify2`). Single quotes mark literal tokens, `?` marks an optional item, `*` marks zero or more repetitions, and `|` separates alternatives. Both readers accept `0x` hex literals, `..=`, and `>`/`>=` in authored `.acc` files; canonical `.acc` files obey the formatting rules of §2.1 (decimal literals, `<`/`<=`, half-open `..`, no comments).
]

#listing(label: "Lexical tokens, declarations, types, and contract clauses", width: 100%, size: 6.35pt)[
  #raw(block: true, "IDENT         ::= [A-Za-z_][A-Za-z0-9_]*            // canonical: C0.., f0.., a0.., v0..
NAT           ::= [0-9]+ | '0x' [0-9A-Fa-f]+        // canonical uses decimal only
ACC_FILE      ::= top_decl* ( fn_contract | exec_contract )

top_decl      ::= 'const' IDENT ':' prim_ty '=' const_expr
                | 'spec' 'fn' IDENT '(' spec_params? ')' '->' spec_ty ('decreases' expr)? block
spec_params   ::= spec_param (',' spec_param)*
spec_param    ::= IDENT ':' spec_ty

fn_contract   ::= 'contract' '(' c_params? ')' ('->' c_type)? '{' fn_clause* '}'
c_params      ::= c_param (',' c_param)*
c_param       ::= ('out' | 'mut')? IDENT ':' c_type
fn_clause     ::= 'requires' expr_list | 'ensures' expr_list | 'reveal' expr_list
                | 'needs' '(' id_list? ')' | 'decreases' expr | 'stack' '(' stack_expr ')'
stack_expr    ::= const_expr | const_expr '+' const_expr '*' stack_term
stack_term    ::= stack_lin | 'bits' '(' stack_lin ')'
stack_lin     ::= IDENT | IDENT '-' const_expr | (IDENT | '(' IDENT '-' const_expr ')') '/' const_expr

exec_contract ::= 'executable' '{' exec_clause* '}'
exec_clause   ::= 'requires' 'stdin' '.' 'len' ('<=' | '<') NAT
                | 'ensures' 'stdout' '==' expr
                | 'needs' '(' id_list? ')' | 'stack' '(' NAT ')'    // multiple of 16

prim_ty       ::= 'nat' | 'bool' | 'u8' | 'u16' | 'u32' | 'u64' | 'usize'
int_ty        ::= 'u8' | 'u16' | 'u32' | 'u64' | 'usize'
spec_ty       ::= prim_ty | '[' const_expr ']' spec_ty | '[' ']' spec_ty
c_type        ::= ('vartime')? c_base ('align' '(' NAT ')')?
c_base        ::= prim_ty | int_ty 'in' bound? ('..' | '..=') bound?     // canonical uses '..'
                | '{' IDENT ':' c_type '|' expr '}' | '[' const_expr ']' c_type | '[' ']' c_type
bound         ::= NAT | IDENT | '(' const_expr ')'
const_expr    ::= NAT | IDENT | '(' const_expr ')' | const_expr ('+' | '-' | '*') const_expr")
]

#listing(label: "Blocks, expressions, and reserved names", width: 100%, size: 6.35pt)[
  #raw(block: true, "block         ::= '{' let_stmt* expr '}'
let_stmt      ::= 'let' IDENT (':' spec_ty)? '=' expr ';'?
expr_list     ::= expr (',' expr)*
id_list       ::= IDENT (',' IDENT)*

expr          ::= NAT | 'true' | 'false' | IDENT | '(' expr ')' | '[' expr_list? ']'
                | '[' expr 'for' IDENT 'in' expr '..' expr ']'
                | expr '[' expr ']' | expr '[' expr '..' expr ']'
                | expr '.' ('len' | 'u16' '(' expr ')' | 'u32' '(' expr ')' | 'u64' '(' expr ')')
                | expr 'with' '[' put_item (',' put_item)* ','? ']'
                | IDENT '(' expr_list? ')' | 'old' '(' expr ')'
                | 'if' expr block 'else' ( 'if' expr block 'else' ... | block )
                | ('!' | '~' | '-') expr | expr binop expr
put_item      ::= expr ':' expr
binop         ::= '||' | '&&' | '==' | '!=' | '<' | '<=' | '>' | '>=' | '|' | '^' | '&'
                | '<<' | '>>' | '>>>' | '+' | '-' | '+%' | '-%' | '*' | '/' | '%' | '*%'

// Keywords: const, spec, fn, contract, executable, requires, ensures, reveal, needs, decreases,
//   stack, out, mut, vartime, align, in, let, if, else, for, with, old, true, false
// Built-ins: u8, u16, u32, u64, lo, hi, counter, words, bytes_of, le_bytes, select, bits, aligned, disjoint")
]

#booktable(
  7, [Operator precedence (highest to lowest; binary ops left-associative; comparisons non-chaining)],
  columns: (0.42in, 2.98in, 0.42in, 2.98in),
  size: 7.4pt, y_inset: 2.6pt,
  breakable: false,
  ([Level], [Operators], [Level], [Operators]),
  [1], [Call, index `[]`, slice `[..]`, field `.`, `with`], [7], [Bitwise XOR `^`],
  [2], [Unary `!`, `~`, `-`], [8], [Bitwise OR `|`],
  [3], [Multiplicative `*`, `*%`, `/`, `%`], [9], [Comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`],
  [4], [Additive `+`, `-`, `+%`, `-%`], [10], [Logical AND `&&`],
  [5], [Shifts & rotates `<<`, `>>`, `>>>`], [11], [Logical OR `||`],
  [6], [Bitwise AND `&`], [], [],
)

#v(0.20em)
#block(width: 100%, breakable: false)[
#heading(level: 1, numbering: none)[References]
#set text(size: 7.8pt, fill: charcoal)
#set par(justify: false, leading: 0.43em, spacing: 0.22em, hanging-indent: 1.2em)
L. de Moura and S. Ullrich (2021). _The Lean 4 Theorem Prover and Programming Language._ CADE-28.

Google DeepMind (2025). _arm64-semantics_ (Lean 4 formal AArch64 ISA specification in `google-deepmind/code-verification`).

M. S. Miller (2006). _Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control._ PhD thesis, Johns Hopkins University (Section 5.1, reliance sets).

J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn (2020). _BLAKE3: one function, fast everywhere._ Specification and reference `blake3` crate.
]
