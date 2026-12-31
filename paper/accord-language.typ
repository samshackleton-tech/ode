// Accord: the language report (the language designed from principles, December 2026).
//
// The contracts shown are the files in paper/examples/accord-language/.
// Build (from the repository root):
//   typst compile --root . paper/accord-language.typ paper/ACCORD-LANGUAGE.pdf

#let ink      = rgb("#1C1E21")
#let charcoal = rgb("#2E343D")
#let slate    = rgb("#5B6470")
#let muted    = rgb("#7D8590")
#let rulecol  = rgb("#CFC9BC")
#let accent   = rgb("#9E2A2B")
#let ivory    = rgb("#F7F5F0")
#let sand     = rgb("#EEEBE2")

#let L = json("/paper/accord-language.json")
#let written(name) = L.at(name).source.trim()
#let id(name) = L.at(name).id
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
  #text(size: 11.6pt, style: "italic", fill: slate)[A language for saying exactly what code does]
  #v(7pt)
  #line(length: 100%, stroke: 0.9pt + ink)
  #v(5pt)
  #grid(
    columns: (1fr, auto),
    [#text(size: 8.3pt, style: "italic", fill: slate)[This report describes the design of the language. The tools that read it are being written.]],
    [#text(size: 8.2pt, fill: slate)[December 2026]],
  )
]

#v(0.75em)

An Accord contract says exactly what a piece of code does, so that you can use the code without reading it. You write the contract, or you read one that somebody offers you. The code arrives as machine code with a proof attached. A verifier reads all three and tells you whether the code keeps the contract, on every input and not just on those that somebody tried. You can then rely on the contract, whoever wrote the code, in whatever language, with whatever compiler.

So the contract is the part that people have to understand, and Accord is designed for reading. Its readers are people who want to be certain what a program does before they use it, security auditors, and programmers. It describes a procedure of forty bytes and a program that uses files and the network with the same few words.

= A First Contract

This contract is for a procedure that looks for a byte in a buffer.

#listing(label: "find.acc", size: 7.6pt)[#mono(written("find"))]

Read it aloud and it says most of what it means. The procedure takes a buffer `a` of bytes, of any length, and a byte `b`. It returns a number, which the contract calls `index`. Three promises say which number:

#block(width: 100%, above: 0.55em, below: 0.60em)[
  #set par(justify: false, leading: 0.55em, spacing: 0.34em)
  - `index` is at most the length of `a`.
  - No element before `index` is `b`. Elements are counted from 0, and `0..<index` is the list of numbers from 0 up to, and without, `index`.
  - If `index` is less than the length, the element there is `b`.
]

Together they leave one answer. For `[7, 9, 9]` and `9` it is 1. For `[7, 9, 9]` and `4` it is 3, the length, which is how the procedure says that `b` is absent.

The line `may reveal a, b` is about time. A search that stops at the first match takes longer when the match is further on, so somebody who times it learns something about the buffer. This contract allows that. A contract for comparing passwords would not.

*What a contract does not permit is forbidden.* This one says nothing about writing to memory or using the stack, so the procedure does neither. You never have to wonder what a contract forgot to mention.

To find out whether a file keeps the contract, you ask for the contract's ID and then verify the file against it:

#listing(label: "From a contract and a file to a verdict", size: 7.2pt)[#mono("accord id find.acc\naccord verify find.o --contract " + id("find"))]

The ID is a hash of what the contract says (Section 7). Send the contract to a supplier, and the ID tells you whether the code that comes back was proved against the contract that you sent.

= The Questions That a Contract Answers

Each clause answers a question that you would otherwise put to the author. Table 1 lists them all. The clauses of a contract may come in any order.

#booktable(
  1, [The clauses, and the question that each one answers],
  columns: (1.75in, 2.10in, 2.95in),
  breakable: false,
  ([Question], [Clause], [Without the clause]),
  [What do I pass?], [`takes a: []u8, b: u8`], [Nothing. The order is that of the caller's arguments.],
  [What do I get back?], [`returns index: u64`], [Nothing.],
  [Does it come back?], [`never returns`], [It returns.],
  [What must I see to first?], [`requires len(buf) > 0`], [Nothing.],
  [What can it change?], [`may change acc`], [It changes nothing.],
  [What can others learn from its timing?], [`may reveal a, b` \ `may reveal everything`], [Lengths and addresses, and nothing else (Section 4).],
  [What does it need?], [`may use 64 bytes of stack` \ `may use avx2`], [No stack, and no optional feature of the processor.],
  [Can others use this at the same time?], [`others may use count`], [No. What it takes is its own until it returns.],
  [What is true when it returns?], [`ensures index <= len(a)`], [],
  [What is true at every moment?], [`always len(sent) <= 8`], [],
  [What does the contract not settle?], [`leaves open buf`], [Nothing. Every correct implementation gives the same outcome.],
)

*Before and after.* In a promise, `acc` is the value when the procedure returns, and `old acc` is the value when it was called.

*Together.* All the clauses hold together. An outcome that makes one of them false is ruled out, whatever the others say. In `find`, an `index` of 100 in a buffer of 10 bytes is ruled out by the first promise, so it does not matter that `a[100]` in the third one means nothing.

*Every moment.* A program can be stopped halfway, or run for ever, and then `ensures` says nothing about it. `always` does. Section 6 uses it for a file copy that may be killed and for a server that never ends.

*Gaps are visible.* Some contracts settle everything. Others leave a choice on purpose: what is in the rest of a buffer, say, or when a program gives up. The author then has to write `leaves open`, and `accord id` refuses a contract in which two different outcomes are possible for something that is not listed. A reader sees at a glance where to ask further questions.

= Definitions

Promises often need mathematics. A _definition_ gives a name to a value, and it is mathematics only: it never runs, and no machine code corresponds to it. This contract defines the quarter round of the ChaCha20 cipher and then asks for a procedure that computes it.

#listing(label: "quarter_round.acc", size: 7.3pt)[#mono(written("quarter_round"))]

A name followed by parentheses, such as `rotl32(x, 16)`, is always a definition applied to values. The lines after `where` name parts of the expression above them. A definition may state what it `requires` of its values.

*Numbers are exact.* A number is any integer, negative ones included, and adding never overflows. Where a processor's arithmetic wraps round, the contract says so: `(a + b) mod 2**32`. The kinds `u8` to `u64` and `i8` to `i64` say which numbers fit in a place; they do not change what `+` means. `div` and `mod` round down, so `-7 div 2` is $-4$ and `-7 mod 5` is $3$, and the divisor must be above zero.

*Equal means equal.* `a = b` is true or false. Nothing in Accord is ever assigned. Lists are equal when they have the same elements in the same order.

#booktable(
  2, [What an expression can be],
  columns: (1.35in, 5.45in),
  breakable: false,
  ([], [Forms]),
  [Numbers], [`+`, `-`, `*`, `div`, `mod`, and powers, `2**32`. On numbers from 0 up: `xor`, `bitand`, `bitor`.],
  [True or false], [`=`, `!=`, `<`, `<=`, `>`, `>=`, and chains such as `0 <= i < n`. `and`, `or`, `not`. `if P then Q`, which is true when `P` is false.],
  [Choice], [`if P then x else y`],
  [Lists], [`[7, 9, 9]`, `"text"` (its bytes), `len(a)`, `a[i]`, `a ++ b` (one after the other), and `lo..<hi` (the numbers from `lo` up to, and without, `hi`). `a[0..<4]` is the first four elements.],
  [Going through a list], [`every x in a has P`, `some x in a has P`, `sum x in a of E`, and `list x in a of E`, the list of the values of `E`. They reach as far to the right as they can.],
  [Records], [`{ ok = true, used = 2 }`, and `r.used` for a part. A dot is used for nothing else.],
)

*What could be read in two ways needs parentheses or does not exist.* There is no `^`, which is a power to some readers and an exclusive or to others. `a and b or c` is refused until parentheses say which is meant, as is `a xor b + 1`.

*Recursion.* A definition may use itself if it names a number that shrinks each time, so that one can see that it comes to an end. Here is a number of variable length, as many file formats write it:

#listing(label: "varint.acc", size: 7.2pt)[#mono(written("varint"))]

For the bytes `[172, 2]` the value is $44 + 2 dot 128 = 300$, and `used` is 2. When no number can be read, `used` is $-1$, and `leaves open value` tells the caller not to look at `value`.

*Sharing.* A definition has an ID of its own, and another contract can use it by that ID:

#listing(size: 7.2pt)[#mono("definition rotl32 = definition " + L.rotl32.id)]

The effect is the same as copying the text, and so is the ID of the contract that does it. Whoever has read and accepted a definition of SHA-256 once will recognise it, by its ID, in every contract that uses it. The tools show the text of each definition that a contract refers to, and since they compute its hash, it does not matter where they found it.

= Procedures

A procedure is a piece of machine code that is called and returns. Accord describes it at the boundary that C, Rust and most other languages can call.

#booktable(
  3, [What the caller passes, by kind],
  columns: (1.55in, 2.15in, 3.10in),
  breakable: false,
  ([Kind], [In C], [Rule]),
  [`u8` … `u64`, `i8` … `i64`], [`uint8_t` … `int64_t`], [A register may have more bits than the number. The rest may hold anything, and the code ignores them.],
  [`bool`], [`bool`], [],
  [`[8]u32`], [`uint32_t *`, to 8 of them], [The address is a multiple of the size of an element.],
  [`[]u8`], [`uint8_t *`, `size_t`], [Two arguments: the address and the number of elements.],
  [An object], [A pointer to its storage], [Section 5.],
)

What a procedure may change does not overlap anything else that it is given. The caller sees to this, and to what `requires` says. The procedure in turn restores the registers that the calling convention says it must, and touches no memory but what it is given and the stack that it may use.

#paired(
  "add_into.acc", written("add_into"),
  "choose.acc", written("choose"),
  cols: (1.10fr, 10pt, 1fr), size: 6.5pt,
)

*Timing.* The contract on the right has no `may reveal`, so the code cannot take one path when `c` is true and another when it is false. The exact rule is about the _trace_ of a run: the addresses of the instructions that it executes and of the memory that it reads and writes, in order. Take two runs that start with the same addresses and the same lengths, and in which every expression named by `may reveal` has the same value. Their traces are equal. Such an expression can be any fact about the arguments or the result: `may reveal c` permits everything about `c`, and `may reveal n mod 16` only that much. How long one instruction takes, speculative execution, and the use of power are outside this rule.

= Objects

Some procedures belong together because they share something that they remember. An object specification describes them as one. This counter gives each caller a number that nobody else gets:

#listing(label: "counter.acc", size: 7.3pt)[#mono(written("counter"))]

*State is what the object means.* The lines `state` name the values that a caller can reason about. How the bytes in storage represent them is the supplier's affair. A supplier of a checksum may say that its state is all the input so far, and store eight bytes. The proof has to connect the two, in one way for all the procedures. State that a procedure may not change stays as it is.

*Storage belongs to the caller*, who sets aside the bytes that the contract asks for and leaves them alone. `creates object` turns them into an object, and `ends object` turns an object back into plain bytes, about which the procedure can then promise, for example, that they are all zero. The address of the object is the first argument of each procedure.

*Used by others.* While `next` runs, other threads may be calling it too, and the contract says so: `others may use count`. Each call then takes effect at one instant between its start and its end. `old count` is the count just before that instant, and `count` just after it. Two callers can therefore never get the same ticket until the count has gone all the way round. Such a procedure cannot require anything of `count`, because another thread could change it before the call takes effect.

*Timing* is a promise about the whole life of an object. Take two series of calls of the same procedures in the same order, with the same addresses and lengths, in which every expression that `may reveal` names has the same value at each call. The traces are equal.

= Programs and the World Outside

A program is described by what it does to the objects that it is given. Files, network connections and clocks are objects, each with a contract of its own. This one describes a stream of bytes that comes from outside:

#listing(label: "reader.acc · ID " + id("reader"), size: 7.0pt)[#mono(written("reader"))]

With such contracts for its input and output, a program that copies one to the other looks like this:

#listing(label: "copy.acc", size: 7.0pt)[#mono(written("copy"))]

*A program can touch only what it takes.* This one takes two streams. It cannot open a file or use the network, because it was given neither. For many programs, that is the most useful thing that a contract says.

*Whatever happens, the output is right so far.* The promises marked `always` hold at every moment. If the program is killed, or the disk is full, what it has written is a beginning of what it read. If it returns 0, it has copied everything.

*The outside may do as it likes, within its contract.* Which bytes arrive, how many at a time, and who connects first are not for the program to decide. The contracts of the objects say what can happen, and the program keeps its promises in every case. A program returns, unless its contract says otherwise, provided that each call that it makes to the outside returns.

*What you rely on.* A supplier proves that a program keeps its contract if the objects keep theirs. For `reader.acc` that is the operating system's part, and you rely on it for that. The contract states exactly what you are relying on it to do.

== A server that never ends

#listing(label: "tickets.acc", size: 7.0pt)[#mono(written("tickets"))]

A server's promises are all about every moment. Clients connect in an order that nobody controls, and in every case no two of them receive the same ticket. The contract does not promise that everybody gets one: a server that sends nothing keeps it too. `leaves open net` is there to make you ask.

== A large program and a small promise

A contract need not describe everything. This one says nothing about how a text editor edits, and a great deal about what it does with your documents:

#listing(label: "editor.acc", size: 7.0pt)[#mono(written("editor"))]

Whatever else it does, the editor connects to one host only and sends it one fixed question, so no document can leave by the network. The contract is short although the program may be huge. It also shows its limits. The editor may damage your documents, since `documents` is left open. And it could still pass something on by when and how often it asks.

= The ID of a Contract

The ID is the BLAKE3 hash of the _canonical text_ of a contract, written as 52 characters. Two contracts have the same ID when they differ only in things that have no meaning:

#block(width: 100%, above: 0.55em, below: 0.60em)[
  #set par(justify: false, leading: 0.55em, spacing: 0.34em)
  - comments, spacing, and the names of parameters, results and definitions;
  - the order of clauses, definitions, `where` lines, state, and the procedures of an object;
  - whether two promises are two clauses or one with `and`;
  - whether a definition is copied or referred to by its ID.
]

The names of an object's procedures and state do count, because other contracts use them, always after a dot: `input.received`. Different formulas give different IDs even if they mean the same: `a + b` is not `b + a`.

This is the canonical text of `find`. Its hash is the ID in Section 1.

#listing(label: "Canonical text of find.acc · ID " + id("find"), strong: true, size: 7.2pt)[#mono(L.find.canonical.trim())]

It is made as follows.

#block(width: 100%, above: 0.42em, below: 0.68em)[
  #set par(justify: false, leading: 0.54em, spacing: 0.38em)
  1. *Words.* The text is a sequence of words, one space between two of them, and every line ends with a line feed. The first line is `accord 1`, and the second is `procedure`, `object` or `program`. Numbers are decimal. A text such as `"1\n"` is the list of its bytes.
  2. *Names.* Parameters become `p0`, `p1`, … in order, and the result `r`. The variable of `every`, `some`, `sum` or `list` becomes `v0`, or `v1` inside another one, and so on. A state is written with a dot before it, `. count`. A definition is written as its ID, and as `self` inside itself.
  3. *Parentheses* stand around every operation with an operator, `if`, `not`, a minus sign, `every`, `some`, `sum` and `list`, and nowhere else but after a definition or `len`. An `if` without `else` gets `else true`. A chain `a <= b < c` is `a <= b and b < c`.
  4. *Clauses.* Each item of a list in a clause becomes a clause, except in `takes`. A promise or a requirement that is an `and` becomes two. The clauses then come in the order of Table 1, but with `requires` after `creates object` and `ends object`, which follow `never returns`; clauses of one sort are sorted by their bytes, and repeated ones are written once.
  5. *Where.* A name given by `where` becomes the hash of its expression. After the clauses come lines `where` _hash_ `=` _expression_, sorted.
  6. *Definitions.* The ID of a definition is the hash of a text of its own: `accord 1`, then `definition` with the kinds of its parameters in parentheses, then `=` and its expression, then its `where`, `requires` and `decreases` lines. A named kind has one line, `definition` and the kind.
  7. *Objects.* After `object` come the states, sorted, then `storage`, and then each procedure, in the order of their names: `procedure` and its name, and its clauses. The parts of a record are sorted by name.
]

= Limits

*What Accord cannot say yet.* "Everybody gets an answer in the end" depends on the outside world doing its part, and has no clause yet. General rules for where information may flow, beyond the timing rule and promises such as the editor's, are not designed. This version does not say whether an object may be moved or copied by copying its bytes, so a caller leaves it where it is.

*What a contract cannot do.* It cannot tell whether you asked for the right thing. "Looks good" has no formula. And a contract that can be written is not always one that somebody can prove: a verifier says _shown_, or it does not, and a large program with a large contract may take more work to prove than to write.

#v(-0.15em)
#heading(level: 1, numbering: none)[Grammar]

#block(width: 100%, above: 0pt, below: 0.35em)[
  #set par(justify: false)
  A contract is printable ASCII text in one file. White space separates words and has no other meaning, and `//` begins a comment that goes on to the end of its line. Single quotes mark words of the language, `?` means optional, `*` any number of times, and `|` a choice. A list `x, …` has one or more items with commas between them.
]

#listing(width: 100%, size: 6.5pt)[
  #raw(block: true, "file        ::= 'accord' '1' definition* ( procedure | program | object )
procedure   ::= 'procedure' 'spec' clause*
program     ::= 'program' 'spec' clause*
object      ::= 'object' 'spec' ( 'state' NAME ':' kind )* 'storage' expr 'bytes' 'aligned' expr ( 'procedure' NAME clause* )*
definition  ::= 'definition' NAME '=' ( 'spec' ID | 'definition' ID | kind )
              | 'definition' NAME ( '(' ( NAME ':' kind, … )? ')' )? '=' expr where? ( 'requires' expr, … )? ( 'decreases' expr )?
where       ::= 'where' ( NAME '=' expr )+
clause      ::= 'takes' NAME ':' kind, … | 'returns' NAME ':' kind | 'never' 'returns' | 'creates' 'object' | 'ends' 'object'
              | 'requires' expr, … | 'ensures' expr, … | 'always' expr, … | 'leaves' 'open' place, … | where
              | 'may' 'change' place, … | 'may' 'reveal' ( 'everything' | expr, … ) | 'others' 'may' 'use' place, …
              | 'may' 'use' ( expr 'bytes' 'of' 'stack' | 'any' 'stack' | NAME ), …
place       ::= NAME ( '.' NAME )*
kind        ::= 'u8' | 'u16' | 'u32' | 'u64' | 'i8' | 'i16' | 'i32' | 'i64' | 'bool' | 'int' | NAME
              | '[' expr? ']' kind | '{' NAME ':' kind, … '}'
expr        ::= 'if' expr 'then' expr ( 'else' expr )? | ( 'every' | 'some' ) NAME 'in' bits 'has' expr
              | ( 'sum' | 'list' ) NAME 'in' bits 'of' expr
               | test ( ( 'and' test )* | ( 'or' test )* )
test        ::= 'not' test | bits ( ( '=' | '!=' | '<' | '<=' | '>' | '>=' ) bits )*
bits        ::= range | operand ( 'xor' operand )+ | operand ( 'bitand' operand )+ | operand ( 'bitor' operand )+
range       ::= sum ( '..<' sum )?
sum         ::= product ( ( '+' | '-' | '++' ) product )*
product     ::= operand ( ( '*' operand )* | 'div' operand | 'mod' operand )
operand     ::= '-' operand | 'old' NAME suffix* | atom suffix*
suffix      ::= '[' expr ']' | '.' NAME | '**' operand
atom        ::= NUMBER | TEXT | 'true' | 'false' | 'storage' | NAME ( '(' ( expr, … )? ')' )? | '(' expr ')'
              | '[' ( expr, … )? ']' | '{' NAME '=' expr, … '}'
NAME        ::= [A-Za-z_] [A-Za-z0-9_]*        NUMBER ::= [0-9]+        ID ::= [a-z2-7], 52 times")
]
