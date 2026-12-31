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
#let A = F.accord
#let written(name) = read("/paper/examples/accord/" + name + ".acc").trim()
#let mono(s) = raw(s, block: true)

// --- Page: unified 6.80in measure on US Letter (matching ODE.pdf palette & fonts) ---

#set document(title: "Accord: Language Report", date: none)

#set page(
  width: 8.5in,
  height: 11in,
  margin: (top: 0.64in, bottom: 0.60in, left: 0.85in, right: 0.85in),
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
#set par(justify: true, leading: 0.59em, spacing: 0.80em, first-line-indent: 0pt)
#set heading(numbering: "1.1")

#show heading.where(level: 1): it => {
  block(breakable: false, sticky: true, above: 1.12em, below: 0.50em, width: 100%)[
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
  #set par(justify: false, leading: 0.46em)
  #if label != none [
    #text(font: "Palatino", size: 7.5pt, fill: if strong { ink } else { slate }, weight: "bold", tracking: 0.03em)[#label]
    #v(2pt)
  ]
  #show raw.where(block: true): set text(size: size)
  #body
]

#let paired(left_label, left_code, right_label, right_code, cols: (1fr, 12pt, 1fr), size: 7.0pt, right_strong: false) = fullwidth[
  #grid(
    columns: cols,
    align: (top, top, top),
    [#block(width: 100%, fill: ivory, stroke: (left: 1.4pt + slate), inset: (left: 8.5pt, right: 7.5pt, top: 5.5pt, bottom: 5.5pt))[
      #set par(justify: false, leading: 0.46em)
      #text(font: "Palatino", size: 7.5pt, fill: slate, weight: "bold", tracking: 0.03em)[#left_label]
      #v(2pt)
      #show raw.where(block: true): set text(size: size)
      #raw(left_code, block: true)
    ]],
    [],
    [#block(width: 100%, fill: if right_strong { sand } else { ivory }, stroke: (left: 1.4pt + (if right_strong { charcoal } else { slate })), inset: (left: 8.5pt, right: 7.5pt, top: 5.5pt, bottom: 5.5pt))[
      #set par(justify: false, leading: 0.46em)
      #text(font: "Palatino", size: 7.5pt, fill: if right_strong { ink } else { slate }, weight: "bold", tracking: 0.03em)[#right_label]
      #v(2pt)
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

#let booktable(num, title, columns: auto, align: left, size: 8.05pt, x_inset: 5.5pt, y_inset: 4.5pt, breakable: true, header, ..rows) = block(width: 100%, breakable: breakable, above: 0.62em, below: 0.60em)[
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

#block(width: 100%)[
  #text(size: 8.0pt, fill: accent, weight: "bold", tracking: 0.14em)[LANGUAGE REPORT]
  #v(4pt)
  #text(size: 22pt, weight: "bold", fill: ink)[Accord]
  #v(2pt)
  #text(size: 11.6pt, style: "italic", fill: slate)[Verifying that proof-carrying code satisfies your requirements]
  #v(7pt)
  #line(length: 100%, stroke: 0.9pt + ink)
  #v(5pt)
  #grid(
    columns: (1fr, auto),
    [#text(size: 8.3pt, style: "italic", fill: slate)[Sections 1 to 4 are for readers with a file to verify. Sections 5 to 8 give the exact rules of the language.]],
    [#text(size: 8.2pt, fill: slate)[December 2026]],
  )
]

#v(0.75em)

Somebody gives you a compiled function for x86-64 or AArch64 and says that it does what you need. Accord lets you verify that claim. You write your requirements as a short text, called a contract. The file carries a proof alongside its machine code. Two separately written verifiers, with separate code and shared instruction tables that define each machine instruction, read the instructions and proof. They accept the file only if the proof shows that the instructions satisfy your contract on every input it allows. The verdict depends on the file alone, whatever its sender, source language, compiler, or prover. Section 4 lists what you rely on.

A contract says what the code returns, which memory it may write, and how much stack and which CPU features it may use. It also says which input values may influence the instructions that run or the memory addresses accessed, because anyone who times the code can learn those values. By default, argument values are barred from this influence. Verification is compositional: you can verify code that calls other functions using only their contracts, without any information from their implementations. Accord can also link compiled files, combine their proofs, and verify the whole linked binary.

= Verifying a File Against Your Requirement

A supplier has sent you `find.o`. Its function must return the index, counting from 0, at which a byte first occurs in a buffer, or the buffer's length if the byte is absent. In `[7, 9, 9]`, the first `9` is at index 1; for the absent byte `4`, the result is 3. You write this requirement in `find.acc`:

#listing(label: "find.acc, as its author wrote it", strong: false, size: 7.2pt)[#mono(written("find"))]

The `spec fn` is a mathematical definition. A `nat` is any non-negative integer, and the types `u8` to `u64` restrict a value to $[0, 2^w)$, where $w$ is the width in bits; thus `b: u8` is from 0 to 255. Ordinary arithmetic (`+`, `-`, `*`) on these types is exact. Values wrap only where you write a wrapping operator (`+%`, `-%`, `*%`) or a width conversion such as `u8(...)` (Section 5). An array in a `spec fn` is a list of values. `first_from(a, b, i)` is the first index at or after `i` at which `a` holds `b`, or `a.len` if there is none. The `decreases` line names a quantity that shrinks at each recursive call, which is how we know the recursion ends.

The `contract` block describes the machine function. Array elements in memory have the declared type (`u8`, `u16`, `u32`, or `u64`), so `a: []vartime u8` is a byte buffer, passed as a pointer and a length. A scalar argument travels in a 64-bit CPU register (`uint64_t` in C), so its type is `u64`, with an optional range restricting what the caller may pass. Here `b`, the byte to find, is a `u64 in 0..256`: a register holding 0 to 255. The function returns a 64-bit integer. The block makes two promises and gives one permission:

#block(width: 100%, above: 0.55em, below: 0.60em)[
  #set par(justify: false, leading: 0.55em, spacing: 0.34em)
  - `ensures result == first_from(a, b, 0)` promises the returned value for every buffer and byte.
  - `stack(0)` promises that the function uses zero bytes of stack.
  - `vartime` is a permission. The trace records the addresses of the instructions executed and of the memory accessed. (Instruction duration, speculative execution, and power consumption are outside the trace.) By default, the trace may depend on buffer lengths and addresses, with argument values kept out. `vartime` lets it also depend on the arguments it marks, here the buffer bytes and the byte to find. A search that stops at the first match needs this permission. On the result, `vartime` is a promise by the function: the returned number depends only on the marked inputs and on what the trace may always depend on, such as the buffer length. A caller with the same permissions may therefore branch on it (Section 6).
]

Some requirements apply to every function contract without a clause. The function returns. It restores the registers and stack pointer that the calling convention requires a callee to preserve. It writes only to its own stack, within the limit, and to buffers marked writable; this contract marks none.

The file carries a copy of its contract. You name the contract you expect by its ID:

#listing(label: "From a requirement and a file to a verdict", strong: false, size: 7.2pt)[#mono("accord id find.acc\naccord verify find.o --contract " + A.find.id)]

The first command prints the contract's ID, which you pass to the second. The ID is a hash of the contract's canonical text (Section 8), which numbers the names, drops comments, and fixes the spacing. A supplier who writes the same contract with different names gets the same ID. A difference that the canonical form keeps, such as an extra `vartime` or `stack(16)` for `stack(0)`, gives a different ID. You can therefore specify a delivery by sending your contract text, and use the ID to confirm that the returned file carries that contract.

`accord verify` runs both verifiers on the bytes of `find.o`. Each hashes the file's copy of the contract, compares the hash with your ID, reads the instructions, and replays the proof against them. A binary file is specific to one CPU architecture. For one implementation of `find`, the x86-64 file holds 39 bytes of code and a proof of 693 bytes, and the AArch64 file holds 52 bytes of code and a proof of 728 bytes. Each gets the verdict `shown` (Section 2). Both use the same ID, because this contract applies equally to both architectures.

= What a Verdict Tells You

`accord verify` gives one of three verdicts:

#block(width: 100%, above: 0.55em, below: 0.60em)[
  #set par(justify: false, leading: 0.55em, spacing: 0.34em)
  - `shown`: both verifiers accept the file against your ID, and all the code it calls is in the file. The instructions satisfy the contract on every input it allows.
  - `conditional`: both verifiers agree that the code in this file satisfies its contract in every program where each external function it calls satisfies the contract that the call specifies. The call fixes that contract by referring to the symbol `accord_<ID>`. The option `--requires <ID>` lists the external contract IDs that you allow the file to depend on (Section 3).
  - `refused`: at least one verifier rejects the file, and the lines under the verdict say why. The file may carry a different contract, a proof that fails for these instructions, a call to an external function whose contract ID you did not list with `--requires`, or bytes outside its code, contract, and proof.
]

Accord checks proofs. The supplier finds them with a separate prover, which reports two outcomes of its own when it cannot supply one. `refused with a proof` means that the prover has proved that the code breaks the contract on allowed inputs: it gives either one failing input, or two inputs whose traces differ where the contract requires them to be equal. `no proof found` means that the search ended without a proof or counterexample, so the question remains open.

Before you rely on a contract, try it on values whose answer you know:

#listing(label: "The index of the first 9 in [7, 9, 9]: prints 1", strong: false, size: 7.2pt)[#mono("accord eval find.acc --call first_from --arg '[7, 9, 9]' --arg 9 --arg 0")]

This command evaluates a definition in your contract on your values, helping you see whether the contract says what you meant.

= Compositional Verification

You can verify a caller using only the contracts of the functions it calls, without any information from their implementations. A callee may already exist, be kept separate, have yet to be written, or later be replaced by another implementation of the same contract.

Suppose `contains` reports whether a byte occurs in a buffer by calling `find`. Verifying `contains.o` uses only `find.acc`. The contract of `contains` is a separate text that begins with the same definition of `first_from` and continues:

#listing(label: "contains.acc, after the definition of first_from · ID " + A.contains.id, strong: false, size: 7.2pt)[#mono(written("contains").split("\n\n").last())]

This contract describes only what callers of `contains` can rely on. The implementer chooses whether to call `find` or search directly. Here, the machine code in `contains.o` calls the external symbol `accord_` followed by the ID of `find`'s contract, which fixes the exact contract the callee must satisfy. Whoever verifies the file (author, auditor, or downstream user) allows the dependency by listing that ID:

#listing(label: "Verifying contains.o from contracts alone", strong: false, size: 7.2pt)[#mono("accord verify contains.o --contract " + A.contains.id + " \\\n    --requires " + A.find.id)]

Without `--requires`, `accord verify` refuses a file that calls functions outside it. For each listed ID, Accord looks for the contract text `<ID>.acc` in the current folder, then the file's folder, then each folder given with `--store`, in order. It takes the first file found, computes the ID of its text, and stops if the IDs differ.

At each external call, the verifiers require the caller to meet the callee's contract. The arguments must satisfy its `requires` clauses. The CPU features and stack must suffice (`stack(32)` above leaves room for the call on both architectures, Section 6). Any value passed for a `vartime` argument or used by a `reveal` clause (Section 6) must be one that the caller's own contract lets its trace depend on. After the call, the verifiers assume the callee's guarantees, including that a `vartime` result may influence the caller's trace. Verified against `find.acc` alone, `contains.o` receives `conditional`. The code is 38 bytes in the x86-64 file and 60 bytes in the AArch64 file, with a proof of 246 bytes in each.

Given an implementation `find.o`, one command joins the two files:

#listing(label: "Joining contains and find", strong: false, size: 7.2pt)[#raw("accord link contains.o find.o --out linked.o", block: true)]

`accord link` joins files for the same architecture, requires one definition of `accord_<ID>` for each external call, and runs both verifiers on `linked.o`, which carries the contract of `contains`. The verifiers confirm that every call is bound to a function and that calls between different functions form no cycle. (A function may call itself directly if it carries `decreases`, Section 6.) The verdict is `shown`. The joined code is 77 bytes on x86-64 and 112 bytes on AArch64, and its proof is built from the two existing proofs. Any other implementation of `find` that satisfies the same contract links with `contains.o` the same way, using `contains.o` as it stands.

= What You Rely On

When you use a file because its verdict is `shown`, you rely on the five items in Table 1, each for the stated purpose and on the stated grounds.

#booktable(
  1, [What you rely on for a #raw("shown") verdict],
  columns: (1.00in, 1.80in, 4.00in),
  breakable: false,
  ([What], [You rely on it for], [Grounds]),
  [The two verifiers], [Accepting only files whose code satisfies their contract, provided that the processor behaves as the instruction tables say. Both must accept, so one catches a fault in the other unless both share it.], [`accord-verify-lean` is written in Lean 4, a proof assistant (de Moura & Ullrich, 2021). A Lean proof establishes that any file it accepts satisfies its contract under the instruction tables, trace rule included. `accord-verify-rust`, written separately with its own verifier code and built with the Rust compiler, has no such proof. You rely on Lean's small kernel and on the compilers that build the two verifiers. Both verifiers read the same instruction tables.],
  [The instruction tables], [Saying what each x86-64 and AArch64 instruction does. Both verifiers read them.], [Each row describes one form of an instruction. #F.tables.x86_rows_run_on_a_processor of #F.tables.x86_rows x86-64 rows and #F.tables.arm64_rows_run_on_a_processor of #F.tables.arm64_rows AArch64 rows were tested against real processors on random states. The remaining #(F.tables.x86_rows - F.tables.x86_rows_run_on_a_processor) x86-64 and #(F.tables.arm64_rows - F.tables.arm64_rows_run_on_a_processor) AArch64 rows (jumps, calls, system calls, code-relative addresses) were not compared with real processors. All #F.tables.arm64_rows AArch64 rows, including those #(F.tables.arm64_rows - F.tables.arm64_rows_run_on_a_processor), are proved to agree with Google DeepMind's published model (2025); x86-64 has no such proof.],
  [Your contract], [Saying everything you need, for your machine and calling convention.], [Only you can judge whether it says what you meant; `accord eval` (Section 2) helps you test it. A `shown` verdict establishes what follows from your contract and the rules for every file of its kind (Sections 1 and 6), given the other rows of this table.],
  [The hash], [Giving every other canonical text a different ID from yours.], [Someone who found two contracts with the same hash could show you one and deliver code for the other. The hash is BLAKE3 (O'Connor et al., 2020), for which no such pair is known.],
  [What loads and joins the code], [Bringing the verified bytes into memory intact, and binding each call to the verified function.], [`accord link` produces a single file, which is verified as a whole. With another linker, you rely on it for the binding.],
)

Because the verifiers examine the finished binary, a supplier may use any language and tools that emit machine code with a proof; if a compiler bug breaks the contract, verification fails. Each verifier also accounts for every byte of the file, rejecting stray bytes outside the defined sections. Instruction duration, speculative execution, and power consumption are outside the scope of `shown`.

= Values and Expressions

This section defines the value of every expression, so that a contract can say exactly what a function computes. Sections 5 to 8 are reference material; the grammar at the end gives the syntax.

Three examples show the main distinctions. With `x: u32`, `x + 1` is the exact sum, and `x +% 1` wraps modulo $2^(32)$. With literals alone, `1 -% 2` is $2^(64) - 1$. An array is a list of elements of any width, so where bytes are expected, an `a: [2]u64` must be converted: `le_bytes(8, a)` gives its 16 bytes.

A value is a non-negative integer, a boolean (`true` or `false`), or a finite list of values. An operation has no value when its operands break a condition in Table 2, and neither does a nonterminating recursion. An expression has no value when a part that it needs has none. `if`, `&&`, and `||` need only the parts that decide them: `i < a.len && a[i] == 0` has a value for every `i`. A verifier accepts a promise only if its expression has a value on every input the contract allows.

Each row of Table 2 covers a group of types: values, operations, and the conditions under which an operation has a value.

#booktable(
  2, [Types, operations, and the conditions for an operation to have a value],
  columns: (1.00in, 1.20in, 2.45in, 2.15in),
  breakable: true,
  ([Types], [Values], [Operations], [Conditions]),
  [`nat`, `u8`..`u64`], [$NN$ for `nat`, and $[0, 2^w)$ for `uW`.], [Exact `+`, `-`, `*`, `/`, `%`; exact `x << k` $= x dot 2^k$ and `x >> k` $= floor(x \/ 2^k)$; the comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`; `u8(e)`..`u64(e)` $= e mod 2^w$.], [`a - b` needs $a >= b$. `/` and `%` need a divisor above zero. In a shift, $k$ is a constant, $0 <= k <= 64$.],
  [The same, in machine arithmetic], [$[0, 2^w)$], [`+%`, `-%`, `*%`, and `~x`, which wrap at the width $w$; `&`, `|`, `^`; the rotation to the right `x >>> k`.], [`>>>` needs a `u32` with $k <= 32$ or a `u64` with $k <= 64$.],
  [`bool`], [`true`, `false`], [`!`, `&&`, `||`, `==`, `!=`.], [Numbers and booleans cannot be mixed. Comparisons cannot be chained: write `a < b && b < c`.],
  [`[N]T`, `[]T`], [Lists of `N` values, or of any length], [`a.len`, `a[i]`, `a[lo..hi]`, `[e0, e1]`, `[e for v in lo..hi]`, `a with [i: v]`.], [`a[i]` and `with` need $i < a."len"$. A slice needs $"lo" <= "hi" <= a."len"$. Arrays may be compared only in a clause that promises an array's contents (Section 6).],
  [Any], [], [`if c { a } else { b }`, a call of a `spec fn`.], [`c` is a boolean; `if` returns `a` for `true` and `b` for `false`. Both arms are numbers, or both are booleans, or both are arrays.],
  [Refinements], [A subset of a number type], [`u64 in lo..hi`, `{ x: u64 | P }`, for parameters. A result of any width may have `in lo..hi`.], [On a parameter, a requirement on the caller; on a result, a promise by the function. A `spec fn` cannot use refinements.],
)

*Width.* A literal, a `nat`, and `.len` have no width. An exact binary operation or `if` has the widest width of its operands, or none if neither has one. `<<` and `>>` have the width of `x`. `a[i]` has the element width of `a`, which for a written-out list is the widest among its elements. A call has the width of its return type (for `uW(e)` and `.uW(i)`, `W`). An operation that needs a width (`+%`, `-%`, `*%`, `~`) uses the widest operand width, or 64 if there is none, so `(1 + 1) +% x` wraps at 8 bits for `x: u8`. (`>>>` defaults to 32 on a bare literal.) An exact result may exceed its width. Where a type is declared (argument, result, `let`, or array element), the value must fit it; for example, `u8((x + y) >> 1)` always fits a `u8`. Every number fits `nat`.

*Built-in functions.* These convert between words and bytes:
#block(width: 100%, above: 0.42em, below: 0.65em)[
  #set par(justify: false, leading: 0.54em, spacing: 0.32em)
  - `le_bytes(w, a)` gives the bytes of the elements of `a`, `w` bytes each, low byte first. `w` is 1, 2, 4, or 8, and every element must fit. `bytes_of(a)` is `le_bytes(4, a)`, and `words(b)` is its inverse, for a list of bytes. The type of `b` must show that its length is a multiple of 4, as the type of `a[0..16]` does.
  - `a.u16(i)`, `a.u32(i)`, and `a.u64(i)` read 2, 4, and 8 bytes of the byte array `a`, starting at byte `i`, as a number with the low byte first.
]

*Definitions.* The body of a `spec fn` is any number of `let`s followed by one expression. A definition may call itself if it states a measure, `decreases E`. At each recursive call, `E` is evaluated for the current arguments and for those of the call; both values must be natural numbers, and the second smaller. `E` needs a value only where the definition recurses; in `first_from`, it is not needed when `i >= a.len`.

*What `accord id` establishes.* `accord id` prints an ID only for a text that both verifiers read as a contract, and only after establishing that every value fits its declared type; that wherever a definition calls itself, the measure is above zero and smaller in the call; and that some input satisfies all the `requires` clauses together. It derives these facts by linear arithmetic from the conditions under which each place is reached. Where that falls short, it reports which value or call it could not settle, and prints no ID.

= Function Contracts: Memory, Stack, and Trace

Machine code can return the right value and still write past a buffer, run out of stack, or reveal argument values through timing. A function contract covers all of these. An Accord file ends with one contract: either `contract (...) [-> T] { ... }`, for a function entered by the C calling convention, or `executable { ... }`, for a whole program (Section 7).

A contract divides the obligations. The caller supplies values that satisfy the types and `requires` clauses, valid buffers separated as Table 3 requires, the stack that the contract names, and a CPU with the features in `needs(...)`. The function returns, restores the callee-saved registers and stack pointer, writes only where allowed, makes every `ensures` true, and follows the trace policy.

Two contracts show features that `find` did not need. The left one adds one array of eight 32-bit words to another in place. The right one copies one of two 8-byte arrays, chosen by a flag, to an output.

#paired(
  "In-place update: mut and old", written("add_into"),
  "Write-only output, and no input in the trace", written("choose"),
  cols: (1fr, 12pt, 1.35fr), size: 6.8pt,
)

On the left, the function may read and write `mut acc`. The promise describes `acc` on return and refers to its contents at entry as `old(acc)`. On the right, the function may only write `out r`, and the contract must promise all of its contents. Without `vartime`, every value of `c`, `x`, and `y` is kept out of the trace, so the code on the right cannot branch on `c`. Adding `reveal c != 0` would let the trace depend on one fact about these values: whether `c` is zero.

Each row of Table 3 gives one kind of obligation and the rules that both verifiers enforce.

#booktable(
  3, [Calling convention, memory, stack, and trace],
  columns: (1.20in, 5.60in),
  breakable: true,
  ([Obligation], [Rules]),
  [*Arguments*], [SysV AMD64 on x86-64, with at most 6 argument registers, and AAPCS64 on AArch64, with at most 8. A slice `[]u8` takes two registers, for pointer and length; an array `[N]T` takes one. A scalar takes one and is a `u64`, with a range or condition if the caller may pass only some values. The result fills its whole register, whatever its type. A parameter may not be named `result`.],
  [*Permission to write*], [A parameter without a mark is read-only. `out x: [N]T` is write-only, and `mut x: [N]T` may be read and written. The function writes only to these arrays and its own stack. The contract must promise the contents of each `out` and `mut` array, either whole, `ensures x == E`, or in consecutive parts, indexed by element: `x[0..k] == E1, x[k..N] == E2`.],
  [*Places*], [Read-only arrays may overlap one another. An `out` or `mut` array must not overlap any other argument or the code. No array overlaps the function's stack or runs past the end of the address space. `requires disjoint(a, b, G)` requires that no block of $G$ bytes, $G$ a power of two, holds bytes of both arrays. `requires aligned(x, N)`, $N$ a power of two, requires an address that is a multiple of $N$; the address of a `[N]u32` is always a multiple of 4.],
  [*Conditions*], [Each further `requires` or `ensures` may be any comparison, or several joined by `&&`, `||`, `!`, and `if`. `P || Q` holds where either side holds, even if the other has no value. A `requires` refers to the function's inputs (`2 * n + 1 <= a.len`, `b[3] < 9`, `b.u64(8) <= N`). An `ensures` may refer to the inputs, to `result`, and to the numbers that the function leaves in a written array, each at a constant index (`result <= h[3]`, `2 * d.u64(8) <= x`); in it, `m[1]` is the value on return, and `old(m)[1]` is the value at entry.],
  [*CPU*, `needs(...)`], [The CPU has the features named: `avx`, `avx2`, `avx512`, `sha`, and `sse41` on x86-64, `sha2` and `sha3` on AArch64.],
  [*Stack*, `stack(S)`], [The function uses at most $S$ bytes below the stack pointer at entry, including its callees' stack.],
  [*Trace*, `vartime` and `reveal`], [The trace is the sequence of the addresses of the instructions executed and of the memory accessed, prefetches included. Take two executions, on allowed inputs, that begin with the same stack pointer, return address, array addresses, and lengths, that agree on every argument marked `vartime`, and that give each `reveal E` the same value. Their traces must be equal. `E` refers to the arguments at entry. In each such pair, a `vartime` result must also be equal, so a caller may let its own trace depend on it. Speculative execution, power, and instructions whose own duration depends on their operands are outside this model.],
)

*Room for a callee's stack.* With entry stack pointer $P$ and limit $S$, a function's stack area is $[P - S, P - 1]$ (excluding x86-64's incoming return address). Let $L = P - "SP"$ right before a transfer, $S_"callee"$ be the callee's limit for these arguments, and $R$ be the bytes pushed by a call (8 on x86-64, 0 on AArch64). Every stack access stays in $[P - S, P - 1]$, and:
$ "Anywhere:" quad L <= S, wide "Call:" quad L + R + S_"callee" <= S, wide "Tail jump to a function:" quad L = 0 and S_"callee" <= S. $
For `contains` (`stack(32)`) calling `find` (`stack(0)`), $L <= 24$ at the call on x86-64 and $L <= 32$ on AArch64. One function may therefore need per-architecture stack limits: `quad`, which computes $3(x + y) + 6$ via a `stack(0)` helper, needs `stack(8)` on x86-64 and `stack(16)` on AArch64 (Table 5).

A function that calls itself must carry `decreases E`, whose value at the recursive call must be a natural number smaller than at entry. With `decreases x`, its stack limit may grow with $x$: `stack(C + D * x)`, or `stack(C + D * bits((x - s) / K))` with constants $s$ and $K > 0$, where $"bits"(n)$ is the number of binary digits of $n$, and $"bits"(0) = 0$. For example, a recursion over a binary tree might use `stack(64 + 32 * bits(n / 1024))`.

= Executable Contracts

An executable contract describes a whole program by its input and output. This program receives at most 70,000 bytes. It prints `1` and a new line if all are zero, and otherwise `0` and a new line:

#listing(label: "An executable contract", strong: false, size: 7.2pt)[#mono(written("all_zero"))]

The program is a verified static Linux ELF64 file, entered at `_start`, that reads a finite byte stream. Its only system calls are `read` from standard input, `write` to standard output, and `exit_group`. A zero-byte `read` marks end of input, a positive short `read` continues, and a short `write` writes the rest. If every call succeeds, the program reads all its input, writes the bytes given by `ensures stdout == E`, and exits with status 0; on error it exits with nonzero status. The trace rule of Section 6 applies to function contracts only. `requires stdin.len <= N` caps the input at $N$ bytes (otherwise any finite input is allowed), `stack(M)` ($M$ a multiple of 16) limits the whole program, and `needs(...)` names required CPU features. Beyond Table 1, you rely on system calls to return and behave as specified, and on a nonempty `write` to transfer a positive count or report an error.

= Canonical Text and the ID

The ID of a contract is a hash of its canonical text, defined here byte for byte. This is the canonical text of `find.acc` from Section 1:

#listing(label: "Canonical text of find.acc · ID " + A.find.id, strong: true, size: 7.2pt)[#mono(A.find.text.trim())]

`first_from` became `f0`, and `a`, `b`, `i` became `a0`, `a1`, `a2`. The canonical form also fixes how bounds and clauses are written. The text on the left becomes the text on the right:

#paired(
  "As written", written("bounded"),
  "Canonical text · ID " + A.bounded.id, A.bounded.text.trim(),
  size: 7.0pt, right_strong: true,
)

The canonical text contains everything that a contract requires, with standard names, spacing, and order of definitions, and without comments. It describes required behavior and leaves the implementation open, so x86-64 and AArch64 code can satisfy one contract. The canonical form standardizes notation only: `a + b` and `b + a` stay as written, and give different IDs.

The canonical text and its ID are made in six steps:

#block(width: 100%, above: 0.42em, below: 0.68em)[
  #set par(justify: false, leading: 0.54em, spacing: 0.38em)
  1. *What is kept.* Keep each `const` and `spec fn` that the contract uses, directly or through another definition. Drop the others, and all comments.
  2. *Clauses and bounds.* Write `a > b` as `b < a`, and `a >= b` as `b <= a`, everywhere. In an integer type with bounds, write a missing lower bound as `0` in either range form; write `lo..=hi` with a literal `hi` as `lo..(hi + 1)`, with the sum computed, and keep any other `..=` as it is; leave out an upper bound that is $2^w$; and leave out bounds that are only `0..`. So `u8 in 0..=255` becomes `u8`. Write `a[..k]` as `a[0..k]`, and `a[k..]` as `a[k..a.len]`, before step 4. In `requires`, `ensures`, and `reveal`, turn each comma-separated item into its own clause; in `requires` and `ensures`, split each outermost `&&` into two clauses and drop `true`. Write `disjoint(a, b, ..., G)` as one clause for each pair, `disjoint(x, y, G)`, where `x` is the parameter that comes first. Write `else { if c { a } else { b } }` as `else if c { a } else { b }`.
  3. *Order of definitions.* Give each definition a _digest_, after the definitions that it uses have theirs. The digest is the hash, as in step 6, of a text made from the definition as steps 2 and 4 and Table 4 write it, without a line feed at its end. For a `spec fn` the text is `spec:` and then the definition, in which its own name is `F_SELF`, the name of any other `spec fn` is `F_` followed by that function's digest, and the name of a `const` is `C_` followed by its digest. The text for `first_from` begins `spec:spec fn F_SELF(a0: []u8, a1: u8, a2: nat) -> nat` and ends with `}`. For a `const` the text is `const:`, the type, `=`, and the expression, with nothing between them, as in `const:u32=100`, and with names of other constants written the same way. Definitions with identical canonical texts (and so equal digests) are written once. The constants come first, as `C0`, `C1`, and so on, then the `spec fn`s, as `f0`, `f1`, and so on. In each group, consider the definitions that use no definition of the group except themselves and those already taken, and take next the one with the least digest. Digests are compared as text, byte by byte, so `2` to `7` come before `a`. Definitions that use each other are refused.
  4. *Names.* The parameters of each `spec fn` and of the contract become `a0`, `a1`, and so on, from left to right. In each body of a `spec fn`, its measure included, and in each clause, the names given by `let`, by `for`, and by `{ x: T | P }` become `v0`, `v1`, and so on, in the order in which they come into scope: a `let` after its own expression, a `for` after its bounds and before its body, an `x` after `T` and before `P`. Numbering restarts at `v0` in the type of each parameter and in each constant.
  5. *Clauses in order.* In a `contract`: `requires`, `ensures`, `reveal`, `needs`, `decreases`, `stack`, each clause on its own line with one expression, and all `needs` names combined on one line (one `stack` is required, at most one `decreases`). In an `executable`: `requires`, `ensures`, `needs`, `stack`. Clauses of one kind are sorted by their bytes, as are the names in `needs`, and duplicates are written once. For an `ensures` clause `aN[lo..hi] == E` (literal `lo`, `hi`), the primary sort key is `aN`, then numeric `lo`, then the full clause bytes. Table 4 gives the writing rule for each part of the text.
  6. *Hash.* The ID is the BLAKE3-256 hash (O'Connor et al., 2020) of these bytes, in the lower-case base-32 alphabet of RFC 4648 (`a`..`z`, `2`..`7`), without padding: 52 characters. A file with this text is named `<ID>.acc`, and the linker symbol of a function that satisfies the contract is `accord_<ID>`.
]

#paired(
  "The shape of definitions: T is a type, E an expression", "const C0: T = E

spec fn f0(a0: T, a1: T) -> T
    decreases E
{
    let v0: T = E
    let v1 = E
    E
}",
  "And of a contract, with a clause of each kind", "contract (out a0: T, mut a1: T, a2: T) -> T {
    requires E
    ensures E
    reveal E
    needs(avx, sha)
    decreases E
    stack(E)
}",
  size: 7.0pt,
)

#booktable(
  4, [How a canonical text is written],
  columns: (1.02in, 5.78in),
  size: 7.9pt, y_inset: 3.6pt,
  breakable: false,
  ([Part], [Rules]),
  [Text], [Each definition and the contract is a block, laid out as above. One empty line separates two blocks. Every line, including the last, ends with a line feed, and is indented by four spaces or not at all. An absent optional part (`decreases`, a type after `let`, a result, a clause) is left out with its line. A contract without parameters begins `contract () `.],
  [Spaces], [One space stands on each side of a binary operator, of `=`, `->`, `with`, `for`, `in`, `|`, and `else`, inside `{ }` that stand in a line, before `{`, between two words, after `contract`, and after `,`, `:`, and `;`. No other space stands in a line: `!x`, `f0(a0, 1)`, `a0[2..a1]`, `[v0 + 1 for v0 in 0..4]`, `a0 with [0: 7, 1: 8]`.],
  [Types], [`u64 in 1..9`, `u64 in 5..`, `[4]u8`, `[]u8`, `{ v0: u64 | v0 < 9 }`. `vartime` stands before the type that it marks, after the brackets of an array: `[]vartime u8`.],
  [Expressions], [Numbers are decimal. `if E { E } else { E }`, with `else if` where the other arm is an `if`. A block in a line has its `let`s before its value, each followed by `;`.],
  [Parentheses], [They stand only around an operand that would be read differently without them: an operation that binds less tightly than the one it is an operand of; on the right of an operator, one that binds as tightly; a comparison on either side of a comparison; an `if` that is an operand; an operation or an `if` before `[`, `.`, or `with`; and a `with` before `[` or `.`.],
)

`accord id` prints an ID only for a contract that passes the checks of Section 5. An author may keep a glossary beside a contract: a JSON file that maps canonical names (`C0`, `f0`, `f0.a0`, `a0`) to the author's names. `accord id --glossary-out` writes it, and `accord verify --show-contract --glossary` prints the contract with those names. The glossary affects only this display; the verifiers work from the canonical text.

*In a file.* A function that satisfies a contract is delivered as an ELF64 object, and a program as an ELF64 executable. Besides the code, the file has a section `.accord`, which holds the canonical text, and a section `.accord.proof`, which holds the proof. Other code calls the function by the linker symbol `accord_<ID>`. `accord inspect find.o` lists a file's sections, symbols, and embedded contract. You can also run each verifier directly: `accord-verify-lean ID FILE` and `accord-verify-rust ID FILE`. The verifier sources (`proof-core/Object.lean`, `proof-core/Core.lean`, `proof-core/verify2-rs/src/`) define the permitted ELF headers, sections, symbols, relocations, and proof records, and the verifiers reject any byte outside them. Ode is one language whose toolchain produces such files.

#heading(level: 1, numbering: none)[Test Vectors]

Each row of Table 5 gives a contract, where its text appears, the length of its canonical text, and its ID. The two `quad` rows differ in stack limit and so in ID. The files are in the tools' repository.

#booktable(
  5, [Canonical texts and their IDs],
  columns: (1.37in, 1.83in, 0.38in, 3.22in),
  size: 7.4pt, y_inset: 2.5pt,
  breakable: false,
  ([Contract], [Where its text is], [Bytes], [ID]),
  ..(
    ("find", [`find`], [Section 8.]),
    ("contains", [`contains`], [Section 3, with `first_from`.]),
    ("add_into", [Addition in place], [Section 6, on the left.]),
    ("choose", [Choice of an array], [Section 6, on the right.]),
    ("all_zero", [All zero?], [Section 7.]),
    ("bounded", [Bounded number], [Section 8.]),
    ("answer", [The number 42], [`() -> u64`, `result == 42`, `stack(0)`.]),
    ("quad_x86_64", [`quad`, x86-64], [`quad_x86_64.acc`]),
    ("quad_arm64", [`quad`, AArch64], [`quad_arm64.acc`]),
  ).map(((name, what, place)) => (what, place, str(A.at(name).bytes), text(font: "Menlo", size: 7.0pt, fill: charcoal, A.at(name).id))).flatten()
)

#v(-0.35em)
#heading(level: 1, numbering: none)[Grammar]

#block(width: 100%, above: 0pt, below: 0.35em)[
  #set par(justify: false)
  An Accord file is a sequence of tokens separated by white space and `//` line comments. There is one layout rule: a `[` or `(` at the start of a line does not continue the expression before it. Tokens take the longest match. Keywords cannot be used as names, and a definition cannot reuse the name of a language function. Single quotes mark tokens, `?` means optional, `*` means zero or more, and `|` separates alternatives. Both verifiers use this grammar to read the canonical text.
]

#listing(label: "Declarations, types, and clauses", width: 100%, size: 6.25pt)[
  #raw(block: true, "file          ::= definition* contract
definition    ::= 'const' NAME ':' type '=' expr
                | 'spec' 'fn' NAME '(' ( NAME ':' type ( ',' NAME ':' type )* )? ')' '->' type
                  ( 'decreases' expr )? block
contract      ::= 'contract' '(' ( param ( ',' param )* )? ')' ( '->' result )? '{' clause* '}'
                | 'executable' '{' clause* '}'
param         ::= NAME ':' 'vartime'? number | ( 'out' | 'mut' )? NAME ':' array
result        ::= 'vartime'? ( 'bool' | number_type range? )
clause        ::= 'requires' exprs | 'ensures' exprs | 'reveal' exprs | 'decreases' expr
                | 'needs' '(' NAME ( ',' NAME )* ')' | 'stack' '(' expr ')'
number_type   ::= 'u8' | 'u16' | 'u32' | 'u64'
type          ::= number_type | 'nat' | 'bool' | '[' expr ']' type | '[' ']' type
array         ::= '[' expr ']' 'vartime'? number_type | '[' ']' 'vartime'? 'u8'
number        ::= 'u64' range? | '{' NAME ':' number '|' expr '}'
range         ::= 'in' bound? ( '..' | '..=' ) bound?
bound         ::= NUMBER | NAME | '(' expr ')'
NAME          ::= [A-Za-z_] [A-Za-z0-9_]*
NUMBER        ::= [0-9]+ | '0x' [0-9A-Fa-f]+")
]

#listing(label: "Expressions", width: 100%, size: 6.25pt)[
  #raw(block: true, "exprs         ::= expr ( ',' expr )*
expr          ::= operand ( BINARY operand )*
choice        ::= 'if' expr block 'else' ( block | choice )
block         ::= '{' ( 'let' NAME ( ':' type )? '=' expr ';'? )* expr '}'
operand       ::= ( '!' | '~' )* primary suffix*
primary       ::= NUMBER | 'true' | 'false' | NAME | choice | '(' expr ')' | 'old' '(' NAME ')'
                | NAME '(' exprs? ')' | '[' exprs ']' | '[' expr 'for' NAME 'in' expr '..' expr ']'
suffix        ::= '[' expr ']' | '[' expr? '..' expr? ']' | '.' 'len' | '.' ( 'u16' | 'u32' | 'u64' ) '(' expr ')'
                | 'with' '[' expr ':' expr ( ',' expr ':' expr )* ']'

// A suffix binds most tightly, then '!' and '~', then BINARY in this order, each group from the left:
//   * *% / %    + - +% -%    << >> >>>    &    ^    |    == != < <= > >= (which do not chain)    &&    ||
// Keywords: const contract decreases else ensures executable false fn for if in let mut needs old out
//           requires reveal spec stack true vartime with
// Functions of the language: aligned bits bytes_of disjoint le_bytes u8 u16 u32 u64 words")
]

An `executable` has only the clauses `requires stdin.len <= N` (or `<`), `ensures stdout == E`, `needs`, and `stack(N)`, where `N` is a NUMBER below $2^64$. In an array type `[N]T`, $N < 2^60$, so the array takes fewer than $2^63$ bytes even at 8 bytes per element. In `{ x: T | P }`, `P` may name only `x` and constants. An array `[N]T` of a contract has at least one element, and a `[]u8` may be empty. `aligned`, `disjoint`, and `bits` may be used only where Table 3 and Section 6 show them.

#v(-0.20em)
#block(width: 100%, breakable: false)[
#heading(level: 1, numbering: none)[References]
#set text(size: 7.7pt, fill: charcoal)
#set par(justify: false, leading: 0.46em, spacing: 0.48em, hanging-indent: 1.2em)
L. de Moura and S. Ullrich (2021). _The Lean 4 Theorem Prover and Programming Language._ CADE-28.

Google DeepMind (2025). _arm64-semantics_ (Lean 4 formal AArch64 ISA specification in `google-deepmind/code-verification`).

J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn (2020). _BLAKE3: one function, fast everywhere._
]
