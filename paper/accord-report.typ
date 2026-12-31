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
    [#text(size: 8.3pt, style: "italic", fill: slate)[Sections 1 to 4 are for a reader with a file to verify. Sections 5 to 8 give the exact rules of the language.]],
    [#text(size: 8.2pt, fill: slate)[December 2026]],
  )
]

#v(0.75em)

Somebody gives you a compiled function for x86-64 or AArch64 and tells you that it does what you need. Accord lets you find out whether that is so. You write what you need as a short text, called a contract. The file you were given carries a proof beside its machine code. Two verifiers, written apart from each other and sharing no code (though both read the same instruction tables, which say what each machine instruction does, Section 4), read the instructions and the proof out of the file, and accept it only if the proof shows that those instructions keep your contract on every input it allows. You do not read the code, and you do not rely on the sender, the compiler, the prover, or the language that produced the file. What you do rely on is listed in Section 4.

A contract says what the code must do: what it returns, which memory it may write, how much stack and which CPU features it may use, and which input values may decide which instructions it runs or which memory it touches (since anyone who times the code can learn those values; by default, no argument value may do so). Code that calls other code can be verified before the other code exists. When the other code arrives, the two are joined, and the proofs that they brought are verified once more. Nobody has to look for a new one.

= Verifying a File Against Your Requirement

A supplier has sent you `find.o`, and you need to know that the function in it returns the index at which a byte first occurs in a buffer, counting from 0, or the length of the buffer if the byte is not there. In the buffer `[7, 9, 9]` the first `9` is at index 1, and for the byte `4`, which is not there, the function must return 3. You write the requirement as a text, `find.acc`, in any editor:

#listing(label: "find.acc, as its author wrote it", strong: false, size: 7.2pt)[#mono(written("find"))]

The `spec fn` is mathematics. Its integers are exact: a `nat` is a whole number from 0 up, without a limit, and nothing wraps. Its lists are values, not places in memory. `first_from(a, b, i)` is the first index at or after `i` at which `a` holds `b`, or `a.len` if there is none. The `decreases` line names a quantity that falls at each recursive call, which is why the recursion ends.

The `contract` block is about the machine function. The function takes a buffer of bytes, passed as a pointer and a length, and a number, and it returns a 64-bit integer. The number is the byte sought. A caller always gives a number as a `u64`, which in C is `uint64_t`, and the range says which numbers he may give. The block makes two promises and gives one permission:

#block(width: 100%, above: 0.55em, below: 0.60em)[
  #set par(justify: false, leading: 0.55em, spacing: 0.34em)
  - `ensures result == first_from(a, b, 0)` is a promise about the result: it gives the returned value for every buffer and every byte (there is no `requires` clause that rules one out).
  - `stack(0)` is a limit: the function may use no stack of its own.
  - `vartime` is a permission. The trace records the addresses of instructions executed and of memory accessed (it does not cover how long one instruction takes, speculative execution, or power). Without `vartime`, no value held in an argument may decide either one; buffer lengths and addresses may. `vartime` lifts that prohibition for the arguments it marks, here the buffer bytes and the byte sought. A search that stops at the first match needs it; without the marks, no such search keeps the contract. The mark on the result is the function's promise that the returned number depends only on the marked inputs, which lets a caller branch on it (Section 6).
]

Some requirements hold in every function contract and need no clause. The function returns. It restores the registers and the stack pointer that the calling convention makes a callee preserve. It writes to no memory but its own stack, within the limit, and the buffers that the contract lets it write, and this contract lets it write none.

The file carries a copy of a contract, and you say which one it has to be by its ID. Two commands do this:

#listing(label: "From a requirement and a file to a verdict", strong: false, size: 7.2pt)[#mono("accord id find.acc\naccord verify find.o --contract " + A.find.id)]

The first command prints the contract's ID, which you give to the second. An ID stands for the text of one contract. It is a hash of the contract after it has been put into a fixed form (Section 8): names replaced by numbered ones, comments dropped, spacing fixed. If the supplier writes the same contract with names of his own, he gets the same ID. If his contract differs in anything that this fixed form keeps—such as one more `vartime`, or `stack(16)` in place of `stack(0)`—he gets another. So an ID is something that two people can exchange and compare: you can tell a supplier what to deliver by sending him your text, and see whether he has delivered it by the ID.

`accord verify` runs both verifiers on the bytes of `find.o`. Each hashes the copy of the contract in the file and compares the hash with your ID, reads the instructions, and replays the proof against them. A file is for one machine, so a supplier who serves two sends two. For one implementation of `find`, the x86-64 file holds 39 bytes of code and a proof of 693 bytes, and the AArch64 file holds 52 bytes of code and a proof of 728 bytes. Each prints the verdict `shown` (Section 2). One ID serves for both, because this contract says nothing that differs between the machines.

= What a Verdict Tells You

`accord verify` gives one of three verdicts:

#block(width: 100%, above: 0.55em, below: 0.60em)[
  #set par(justify: false, leading: 0.55em, spacing: 0.34em)
  - `shown`: both verifiers accept the file against the ID that you named, and the code calls nothing outside the file. The instructions keep the contract on every input that the contract admits.
  - `conditional`: both verifiers accept the file, and it calls code that is not in it. It keeps its contract in every program in which each of those callees keeps the contract that you named for it (Section 3).
  - `refused`: a verifier does not accept the file, and the lines under the verdict say why. The file may carry another contract, or a proof that does not hold for these instructions, or a call to a function whose contract you did not name, or bytes that belong to neither its code, its contract, nor its proof. This says nothing in favour of the file. Neither does it say that the code is wrong.
]

Accord checks proofs and does not search for them. A supplier's proof-search tool has two answers of its own, which are not verdicts of `accord verify`. `refused with a proof` proves that the code breaks the contract on admitted inputs: with one failing input, or two whose traces differ where they may not. `no proof found` means that the search ended with neither a proof nor such a counterexample. The code may still keep its contract.

Before you rely on a contract, try it on values whose answer you know:

#listing(label: "The index of the first 9 in [7, 9, 9]: prints 1", strong: false, size: 7.2pt)[#mono("accord eval find.acc --call first_from --arg '[7, 9, 9]' --arg 9 --arg 0")]

This runs your definition, not the supplier's code, and it is never a proof. It helps you see whether the contract says what you meant.

= Verifying a Caller Before Its Callee Exists

You can finish and verify code that calls a function nobody has written yet. Suppose that you are writing `contains`, which answers whether a byte is anywhere in a buffer, and that you mean to call `find` to do the search. No `find` has been delivered. You have its contract, and that is enough. The contract of `contains` is a text of its own. It begins with the same definition of `first_from`, and then says:

#listing(label: "contains.acc, after the definition of first_from · ID " + A.contains.id, strong: false, size: 7.2pt)[#mono(written("contains").split("\n\n").last())]

The contract does not mention `find`. Whether `contains` calls `find` or searches for itself is the implementer's affair, and a caller of `contains` relies on this text alone. The call is in the machine code: `contains.o` refers to the symbol `accord_` followed by the ID of the contract of `find`, and holds no code for it. You name that ID when you verify:

#listing(label: "Verifying contains with no find present", strong: false, size: 7.2pt)[#mono("accord verify contains.o --contract " + A.contains.id + " \\\n    --requires " + A.find.id)]

`--requires` names the contracts of the functions that the file calls and does not contain. The verifiers assume that each of those functions keeps its contract. Accord looks for `<ID>.acc` in the current folder, then in the file's folder, then in each folder named with `--store` in order; it takes the first file found, works out its ID from the text, and stops if that ID does not match. Without `--requires`, a file that calls out is refused. At each such call the verifiers hold the caller to the callee's contract: the arguments meet the callee's `requires` clauses; CPU features and stack suffice (`stack(32)` above leaves room for the call on both machines, Section 6); and any value passed for a `vartime` argument or `reveal` clause (Section 6) is one the caller's own contract lets its trace depend on. After the call they assume the callee's guarantees, including that a `vartime` result may enter the caller's trace. `contains` was proved and verified in this way with no `find` present. The verdict is `conditional`; the code is 38 bytes in the x86-64 file and 60 bytes in the AArch64 file, with a proof of 246 bytes in each.

When a `find` arrives, one command joins the two:

#listing(label: "Joining contains and find", strong: false, size: 7.2pt)[#raw("accord link contains.o find.o --out linked.o", block: true)]

`accord link` joins files for the same architecture, requires one definition of `accord_<ID>` for each external call, and runs both verifiers on `linked.o`, which keeps `contains`'s contract. They see to it that every call is bound and that no group of functions calls around in a circle (a function may call itself directly if it carries `decreases`, Section 6). The verdict is `shown`. The joined code is 77 bytes on x86-64 and 112 bytes on AArch64, and its proof is made of the two that were there. Any other `find` that comes with a proof of the same contract would serve, and `contains.o` would not change.

= What You Rely On

When you use a file because its verdict is `shown`, you rely on the five things in Table 1. The compiler and the prover that made the file are not among them. Each row says what you rely on that thing for, and why you may.

#booktable(
  1, [What you rely on for a #raw("shown") verdict],
  columns: (1.00in, 1.80in, 4.00in),
  breakable: false,
  ([What], [You rely on it for], [Grounds]),
  [The two verifiers], [Accepting no file whose code breaks its contract, if the processor does what the instruction tables say. Both must accept, so a fault in one is caught by the other unless both share it.], [`accord-verify-lean` is written in Lean 4, a proof assistant (de Moura & Ullrich, 2021), where it is proved that any file it accepts keeps its contract under the instruction tables, trace rule included. `accord-verify-rust` has no such proof; it was written separately, shares no verifier code, and is built with the Rust compiler. You rely on Lean's small kernel and the two verifiers' compilers (not the supplier's); both verifiers read the same instruction tables.],
  [The instruction tables], [Saying what each x86-64 and AArch64 instruction does. Both verifiers read them.], [Each row describes one form of an instruction. #F.tables.x86_rows_run_on_a_processor of #F.tables.x86_rows x86-64 rows and #F.tables.arm64_rows_run_on_a_processor of #F.tables.arm64_rows AArch64 rows were compared with real processors on random states (a test, not a proof). The remaining #(F.tables.x86_rows - F.tables.x86_rows_run_on_a_processor) x86-64 and #(F.tables.arm64_rows - F.tables.arm64_rows_run_on_a_processor) AArch64 rows (jumps, calls, system calls, code-relative addresses) were not compared with real processors. All #F.tables.arm64_rows AArch64 rows, those #(F.tables.arm64_rows - F.tables.arm64_rows_run_on_a_processor) included, are proved to agree with Google DeepMind's published model (2025); x86-64 has no such proof.],
  [Your contract], [Saying everything that you need, for the machine and the calling convention that you use.], [Nothing checks that your contract says what you meant; `accord eval` (Section 2) helps you test it. A `shown` verdict establishes only what follows from your contract and the rules for every file of its kind (Sections 1 and 6), under the other rows of this table.],
  [The hash], [Giving no other canonical text the same ID as yours.], [Somebody who could find two contracts with one hash could show you the one and keep the other. The hash is BLAKE3 (O'Connor et al., 2020), for which nobody is known to have found two such texts.],
  [What loads and joins the code], [Bringing the verified bytes into memory intact, and binding each call to the function that was verified.], [After `accord link` there is one file, which is verified whole. If you use another linker, you rely on that linker for the binding.],
)

The verifiers judge the file and do not ask how it was made. If a compiler has a fault, and the code that comes out breaks the contract, no proof that it keeps the contract will be accepted. Each verifier also accounts for every byte of the file, and refuses one that holds bytes not assigned a purpose by the file format. The source language does not matter: what counts is that the supplier delivers machine code with a proof that both verifiers accept; you neither read the code nor make the proof. A `shown` verdict says nothing about instruction duration, speculative execution, or power.

= Values and Expressions

This section fixes the value of every expression, so a contract can say exactly what a function computes. It and the three after it are reference, and the grammar at the end gives the syntax.

Three cases show the distinctions that matter. With `x: u32`, `x + 1` is the exact sum, and `x +% 1` wraps modulo $2^(32)$. With literals alone, `1 -% 2` is $2^(64) - 1$. An array is the list of its elements, whatever their width, so an `a: [2]u64` cannot be given where bytes are expected. Its 16 bytes are `le_bytes(8, a)`.

A value is a number, which is a mathematical integer and never below zero, or `true` or `false`, or a finite list of values. An operation has no value when its operands break a condition in Table 2, and a recursion that does not end has none. An expression has no value when a part of it that is needed has none. `if`, `&&`, and `||` need only the parts that decide them: `i < a.len && a[i] == 0` has a value for every `i`. A verifier accepts a promise only if its expression has a value on every input that the contract admits.

Each row of Table 2 is a group of types, with their values, the operations on them, and the conditions under which an operation has a value.

#booktable(
  2, [Types, operations, and the conditions for an operation to have a value],
  columns: (1.00in, 1.20in, 2.45in, 2.15in),
  breakable: true,
  ([Types], [Values], [Operations], [Conditions]),
  [`nat`, `u8`..`u64`], [$NN$ for `nat`, and $[0, 2^w)$ for `uW`.], [Exact `+`, `-`, `*`, `/`, `%`; exact `x << k` $= x dot 2^k$ and `x >> k` $= floor(x \/ 2^k)$; the comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`; `u8(e)`..`u64(e)` $= e mod 2^w$.], [`a - b` needs $a >= b$. `/` and `%` need a divisor above zero. In a shift, $k$ is a constant, $0 <= k <= 64$.],
  [The same, in machine arithmetic], [$[0, 2^w)$], [`+%`, `-%`, `*%`, and `~x`, which wrap at the width $w$; `&`, `|`, `^`; the rotation to the right `x >>> k`.], [`>>>` needs a `u32` with $k <= 32$ or a `u64` with $k <= 64$.],
  [`bool`], [`true`, `false`], [`!`, `&&`, `||`, `==`, `!=`.], [Numbers and truth values do not mix. Comparisons do not chain: write `a < b && b < c`.],
  [`[N]T`, `[]T`], [Lists of `N` values, or of any length], [`a.len`, `a[i]`, `a[lo..hi]`, `[e0, e1]`, `[e for v in lo..hi]`, `a with [i: v]`.], [`a[i]` and `with` need $i < a."len"$. A slice needs $"lo" <= "hi" <= a."len"$. Arrays are compared only where a clause promises one (Section 6).],
  [Any], [], [`if c { a } else { b }`, a call of a `spec fn`.], [`c` is true or false; `if` returns `a` for `true` and `b` for `false`. Both arms are numbers, or both truth values, or both arrays.],
  [Refinements], [A part of a number type], [`u64 in lo..hi`, `{ x: u64 | P }`, for parameters. A result of any width may have `in lo..hi`.], [On a parameter, a requirement on the caller; on a result, a promise of the function. A `spec fn` takes none.],
)

*Width.* A literal, a `nat`, and `.len` have no width. An exact binary operation or `if` carries the widest width of its operands, or none if neither has one; `<<` and `>>` carry that of `x`; `a[i]` carries the element width of `a`, which for a list written out is the widest among its elements; a call carries its return type's width (that of `uW(e)` and `.uW(i)` is `W`). An operation that needs a width (`+%`, `-%`, `*%`, `~`) uses the widest operand width, or 64 if there is none, so `(1 + 1) +% x` wraps at 8 bits for `x: u8` (`>>>` defaults to 32 on a bare literal). An exact result may exceed its width. Where a type is declared, for an argument, a result, a `let`, or an element of an array, the value must fit that type, as in `u8((x + y) >> 1)`. Every number fits `nat`.

*Built-in functions.* These serve programs that handle words and bytes:
#block(width: 100%, above: 0.42em, below: 0.65em)[
  #set par(justify: false, leading: 0.54em, spacing: 0.32em)
  - `le_bytes(w, a)` is the bytes of the elements of `a`, `w` bytes for each, the low byte first. `w` is 1, 2, 4, or 8, and every element must fit. `bytes_of(a)` is `le_bytes(4, a)`, and `words(b)` is its inverse, for a list of bytes. The type of `b` has to say that its length is a multiple of 4, as that of `a[0..16]` does.
  - `a.u16(i)`, `a.u32(i)`, and `a.u64(i)` are the numbers that 2, 4, and 8 bytes of the byte array `a` make, from byte `i` on, the low byte first.
]

*Definitions.* The body of a `spec fn` is any number of `let`s and then one expression. A definition may use itself if it states a measure, `decreases E`. At each recursive call, `E` is evaluated for the current arguments and for the call's; both must be natural numbers and the second must be smaller (a call that does not recurse need not evaluate `E`, as when `i >= a.len` in `first_from`).

*What `accord id` establishes.* It prints an ID only for a text that both verifiers read as a contract, and only when it has seen that every value fits the type declared for it, that wherever a definition calls itself the measure is above zero, and in the call it is smaller, and that some input meets all the `requires` together. It works this out from the conditions under which each place is reached, by linear arithmetic. Where that does not suffice it says which value or which call it could not settle, and gives no ID.

= Function Contracts: Memory, Stack, and Trace

Machine code can return the right value and still write past a buffer, run out of stack, or show data to somebody who times it. A function contract therefore speaks of all of these. A file of Accord ends with one contract, either `contract (...) [-> T] { ... }`, for a function entered by the C calling convention, or `executable { ... }`, for a whole program (Section 7).

A contract divides the obligations between two parties. The caller gives values that meet the types and the `requires` clauses, buffers that are valid and lie apart as Table 3 says, the stack that the contract names, and a CPU with the features in `needs(...)`. The function returns, restores the callee-saved registers and the stack pointer, writes only where it may, makes every `ensures` true, and keeps the trace policy.

Two contracts show the parts that `find` did not need. The left one adds an array of eight 32-bit words to another in place. The right one copies one of two 8-byte arrays, chosen by a flag, to an output.

#paired(
  "In-place update: mut and old", written("add_into"),
  "Write-only output, and no input in the trace", written("choose"),
  cols: (1fr, 12pt, 1.35fr), size: 6.8pt,
)

On the left, `mut acc` may be read and written. The promise is about what `acc` holds at the return, and speaks of what it held at entry as `old(acc)`. On the right, `out r` may only be written, and the contract must promise all of it. Neither contract says `vartime`, so no value of `c`, `x`, or `y` may show in the trace, and the code on the right cannot branch on `c`. With the clause `reveal c != 0`, the trace could depend on whether `c` is zero, and on nothing else in the data.

Each row of Table 3 is one kind of obligation, with the rules that both verifiers enforce.

#booktable(
  3, [Calling convention, memory, stack, and trace],
  columns: (1.20in, 5.60in),
  breakable: true,
  ([Obligation], [Rules]),
  [*Arguments*], [SysV AMD64 on x86-64, with at most 6 argument registers, and AAPCS64 on AArch64, with at most 8. A slice `[]u8` takes two, for the pointer and the length; an array `[N]T` takes one. A number takes one and is a `u64`, with a range or a condition if not every number may be given. The result fills its register, whatever its type. A parameter may not be named `result`.],
  [*Permission to write*], [A parameter without a mark is only read. `out x: [N]T` is only written, and `mut x: [N]T` is read and written. The function writes to no other memory but its own stack. Each `out` and `mut` array is promised whole, `ensures x == E`, or in parts that follow one another, counted in its elements: `x[0..k] == E1, x[k..N] == E2`.],
  [*Places*], [Arrays that are only read may overlap one another. An `out` or `mut` array overlaps no other argument, nor the code. No array overlaps the function's stack or runs past the end of the address space. `requires disjoint(a, b, G)` asks that no block of $G$ bytes, $G$ a power of two, holds bytes of both. `requires aligned(x, N)`, $N$ a power of two, asks for an address that is a multiple of $N$; `[N]u32` always has one that is a multiple of 4.],
  [*Conditions*], [Each further `requires` compares two sums of the numbers and lengths that the caller gives, with constant factors, as `2 * n + 1 <= a.len`; or it puts a constant above a value at a constant place in an array of fixed length, as `b[3] < 9` or, where the elements are bytes, `b.u64(8) <= N`. Each further `ensures` may be any comparison, or several joined by `&&`, `||`, `!`, and `if`, and `P || Q` is kept where either is, even if the other has no value. It speaks of what the function is given, of `result`, and of the numbers that it leaves in an array that is written, each at a constant place: `result <= h[3]`, `2 * d.u64(8) <= x`. In it, `m[1]` is what is left there, and `old(m)[1]` is what was there at entry.],
  [*CPU*, `needs(...)`], [The CPU has the features named: `avx`, `avx2`, `avx512`, `sha`, and `sse41` on x86-64, `sha2` and `sha3` on AArch64.],
  [*Stack*, `stack(S)`], [The function uses at most $S$ bytes below the stack pointer that it is entered with, its callees' stack included.],
  [*Trace*, `vartime` and `reveal`], [The trace is the sequence of the addresses of the instructions executed and of the memory accessed, prefetches included. Take two executions, on admitted inputs, that begin with the same stack pointer, return address, array addresses, and lengths, that agree on every argument marked `vartime`, and that give each `reveal E` the same value. Their traces are equal. `E` speaks of the arguments at entry. In each such pair of executions, a `vartime` result must also be equal, so a caller may let its own trace depend on it. Speculative execution, power, and instructions whose own duration depends on their operands are outside this model.],
)

*Room for a callee's stack.* The contract of `contains` says `stack(32)`, and `find`, which it calls, says `stack(0)`. With entry stack pointer $P$, a function's stack area is $[P - S, P - 1]$ (on x86-64 the incoming return address is outside it). At the call to `find`, `call` pushes 8 bytes on x86-64, so `contains` may have lowered its stack pointer by at most 24 bytes there (32 on AArch64, where `bl` uses a register); away from a call its own limit is 32. In general, let $S$ be the function's limit, $L = P - "SP"$ immediately before a transfer, $S_"callee"$ the callee's limit for these arguments, and $R$ the bytes pushed by the call (8 on x86-64, 0 on AArch64). Every stack access stays in $[P - S, P - 1]$, and at every place:
$ "Anywhere:" quad L <= S, wide "Call:" quad L + R + S_"callee" <= S, wide "Jump to a function in place of a call:" quad L = 0 and S_"callee" <= S. $
So one function may need another contract on each machine. `quad`, which computes $3(x + y) + 6$ by calling a helper with `stack(0)`, needs `stack(8)` on x86-64, for the return address, and `stack(16)` on AArch64, where it saves the register in a frame of 16 bytes. The two contracts have different IDs (Table 5). A function that calls itself must carry `decreases E`, whose value at the recursive call must be a natural number smaller than at entry. With `decreases x`, its stack limit may grow with $x$: `stack(C + D * x)`, or `stack(C + D * bits((x - s) / K))` with constants $s$ and $K > 0$, where $"bits"(n)$ is the number of binary digits of $n$, and $"bits"(0) = 0$. An example is `stack(64 + 32 * bits(n / 1024))`, for a recursion over a binary tree.

= Executable Contracts

An executable contract is about a whole program, which it describes by its input and its output. This one is for a program that is given at most 70,000 bytes and prints `1` and a new line if all of them are zero, and otherwise `0` and a new line:

#listing(label: "An executable contract", strong: false, size: 7.2pt)[#mono(written("all_zero"))]

The program is a verified static Linux ELF64 file entered at `_start`, reading a finite byte stream. It makes no system calls but `read` from standard input, `write` to standard output, and `exit_group`, and handles every short transfer: a zero-byte `read` marks end of input, a positive short `read` does not, and after a short `write` it writes the rest. If no call reports an error, it reads all of its input, writes exactly the bytes that `ensures stdout == E` gives, and exits with status 0. On error it exits with nonzero status, and the output clause does not constrain what was written. Section 6's trace rule does not apply to an `executable` contract. `requires stdin.len <= N` admits inputs of at most $N$ bytes; without it, every finite input is admitted. `stack(M)`, with $M$ a multiple of 16, is the limit for the whole program, and `needs(...)` names the CPU features that it requires. For a program you rely, besides Table 1, on the system calls to return, on a nonempty `write` to transfer a positive count or report an error, and on each call to do what it says.

= Canonical Text and the ID

The ID of a contract is a hash of its canonical text, which this section fixes byte for byte. This is the canonical text of `find.acc` from Section 1:

#listing(label: "Canonical text of find.acc · ID " + A.find.id, strong: true, size: 7.2pt)[#mono(A.find.text.trim())]

`first_from` became `f0`, and `a`, `b`, `i` became `a0`, `a1`, `a2`. The canonical form also settles how bounds and clauses are written. The text on the left becomes the text on the right:

#paired(
  "As written", written("bounded"),
  "Canonical text · ID " + A.bounded.id, A.bounded.text.trim(),
  size: 7.0pt, right_strong: true,
)

Everything that a contract requires is in its canonical text. Names, comments, spacing, and the order in which definitions were written are not. Nothing about an implementation is in it either, which is why code for x86-64 and code for AArch64 can keep one contract. The canonical form settles how a contract is written and does not ask what it means: `a + b` and `b + a` stay as they are, and give different IDs.

The canonical text is made in six steps:

#block(width: 100%, above: 0.42em, below: 0.68em)[
  #set par(justify: false, leading: 0.54em, spacing: 0.38em)
  1. *What is kept.* Keep each `const` and `spec fn` that the contract uses, directly or through another definition. Drop the others, and all comments.
  2. *Clauses and bounds.* Write `a > b` as `b < a`, and `a >= b` as `b <= a`, everywhere. In an integer type with bounds, write a missing lower bound as `0` in either range form; write `lo..=hi` with a literal `hi` as `lo..(hi + 1)`, worked out, and let any other `..=` stay; leave out an upper bound that is $2^w$; and leave out bounds that are only `0..`. So `u8 in 0..=255` becomes `u8`. Write `a[..k]` as `a[0..k]`, and `a[k..]` as `a[k..a.len]`, before step 4. In `requires`, `ensures`, and `reveal`, turn each comma-separated item into a clause of its own; in `requires` and `ensures`, split each outermost `&&` into two clauses and drop `true`. Write `disjoint(a, b, ..., G)` as one clause for each pair, `disjoint(x, y, G)`, where `x` is the parameter that comes first. Write `else { if c { a } else { b } }` as `else if c { a } else { b }`.
  3. *Order of definitions.* Give each definition a _digest_, after those that it uses: the hash, as in step 6, of a text made from the definition as steps 2 and 4 and Table 4 write it, without a line feed at its end. For a `spec fn` the text is `spec:` and then the definition, in which its own name is `F_SELF`, the name of any other `spec fn` is `F_` and that one's digest, and the name of a `const` is `C_` and its digest. The text for `first_from` begins `spec:spec fn F_SELF(a0: []u8, a1: u8, a2: nat) -> nat` and ends with `}`. For a `const` the text is `const:`, the type, `=`, and the expression, with nothing between them, as `const:u32=100`, and with names of other constants written in the same way. Definitions with identical canonical texts (and so equal digests) are written once. The constants come first, as `C0`, `C1`, and so on, and then the `spec fn`s, as `f0`, `f1`, and so on. In each group, take next, among the definitions that use no definition of the group but themselves and those already taken, the one whose digest is the least. Digests are compared as text, byte by byte, so `2` to `7` come before `a`. Two definitions that use each other are refused.
  4. *Names.* The parameters of each `spec fn` and of the contract become `a0`, `a1`, and so on, from left to right. In each body of a `spec fn`, its measure included, and in each clause, the names given by `let`, by `for`, and by `{ x: T | P }` become `v0`, `v1`, and so on, in the order in which they come to be known: a `let` after its own expression, a `for` after its bounds and before its body, an `x` after `T` and before `P`. The type of each parameter begins again with `v0`, and so does each constant.
  5. *Clauses in order.* In a `contract`: `requires`, `ensures`, `reveal`, `needs`, `decreases`, `stack`, each clause on a line of its own with one expression, and all `needs` names combined on one line (one `stack` is required, at most one `decreases`). In an `executable`: `requires`, `ensures`, `needs`, `stack`. Clauses of one kind are sorted by their bytes, as are the names in `needs`, and duplicates are written once. For an `ensures` clause `aN[lo..hi] == E` (literal `lo`, `hi`), the primary sort key is `aN`, then numeric `lo`, then the full clause bytes. Each row of Table 4 names a part of the text and gives its writing rule.
  6. *Hash.* The ID is the BLAKE3-256 hash (O'Connor et al., 2020) of these bytes, in the lower-case base-32 alphabet of RFC 4648 (`a`..`z`, `2`..`7`), without padding: 52 characters. A file with this text is named `<ID>.acc`, and the linker symbol of a function that keeps the contract is `accord_<ID>`.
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
  [Text], [Each definition and the contract is a block, laid out as above. One empty line stands between two blocks. Lines end with a line feed, the last one too, and are indented by four spaces or not at all. What a definition or contract does not have (`decreases`, a type after `let`, a result, a clause) is left out with its line. A contract without parameters begins `contract () `.],
  [Spaces], [One space stands on each side of a binary operator, of `=`, `->`, `with`, `for`, `in`, `|`, and `else`, inside `{ }` that stand in a line, before `{`, between two words, after `contract`, and after `,`, `:`, and `;`. No other space stands in a line: `!x`, `f0(a0, 1)`, `a0[2..a1]`, `[v0 + 1 for v0 in 0..4]`, `a0 with [0: 7, 1: 8]`.],
  [Types], [`u64 in 1..9`, `u64 in 5..`, `[4]u8`, `[]u8`, `{ v0: u64 | v0 < 9 }`. `vartime` stands before the type that it marks, inside the brackets of an array: `[]vartime u8`.],
  [Expressions], [Numbers are decimal. `if E { E } else { E }`, with `else if` where the other arm is an `if`. A block in a line has its `let`s before its value, each followed by `;`.],
  [Parentheses], [They stand only around an operand that would be read otherwise: an operation that binds less tightly than the one it is an operand of; on the right of an operator, one that binds as tightly; a comparison on either side of a comparison; an `if` that is an operand; an operation or an `if` before `[`, `.`, or `with`; and a `with` before `[` or `.`.],
)

`accord id` prints an ID only for a contract that passes the checks of Section 5. An author may keep a glossary beside a contract, a JSON file that maps canonical names (`C0`, `f0`, `f0.a0`, `a0`) to the ones he chose. `accord id --glossary-out` writes it, and `accord verify --show-contract --glossary` prints the contract with his names. No verifier reads it.

*In a file.* A function that keeps a contract is delivered as an ELF64 object, and a program as an ELF64 executable. Beside the code there is a section `.accord`, which holds the canonical text, and a section `.accord.proof`, which holds the proof. Other code calls the function by the linker symbol `accord_<ID>`. `accord inspect find.o` says what is in a file and verifies nothing. Each verifier also runs directly: `accord-verify-lean ID FILE` and `accord-verify-rust ID FILE`. The verifier sources (`proof-core/Object.lean`, `proof-core/Core.lean`, `proof-core/verify2-rs/src/`) fix the permitted ELF headers, sections, symbols, relocations, and proof records, and reject any byte outside them. Ode is one language whose toolchain produces such files.

#heading(level: 1, numbering: none)[Test Vectors]

Each row of Table 5 is one contract: what it is, where its text is, the length of its canonical text, and its ID (the two `quad` rows differ in stack limit and so in ID). The files are in the repository of the tools.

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
  An Accord file is a sequence of tokens separated by white space and `//` line comments; the only rule of layout is that a `[` or `(` starting a line does not continue the expression before it. Tokens take the longest match. Keywords are not names, and no definition names a language function. Single quotes mark tokens, `?` optional, `*` zero or more, and `|` alternatives. Both verifiers read this grammar from the canonical text.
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

An `executable` has only the clauses `requires stdin.len <= N` (or `<`), `ensures stdout == E`, `needs`, and `stack(N)`, where `N` is a NUMBER below $2^64$. In an array type `[N]T`, $N < 2^60$, so 8 bytes for each element are fewer than $2^63$. In `{ x: T | P }`, `P` names only `x` and constants. An array `[N]T` of a contract has at least one element, and a `[]u8` may be empty. `aligned`, `disjoint`, and `bits` stand only where Table 3 and Section 6 use them.

#v(-0.20em)
#block(width: 100%, breakable: false)[
#heading(level: 1, numbering: none)[References]
#set text(size: 7.7pt, fill: charcoal)
#set par(justify: false, leading: 0.46em, spacing: 0.48em, hanging-indent: 1.2em)
L. de Moura and S. Ullrich (2021). _The Lean 4 Theorem Prover and Programming Language._ CADE-28.

Google DeepMind (2025). _arm64-semantics_ (Lean 4 formal AArch64 ISA specification in `google-deepmind/code-verification`).

J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn (2020). _BLAKE3: one function, fast everywhere._
]
