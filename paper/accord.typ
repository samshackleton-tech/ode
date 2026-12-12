// From the repository root: typst compile paper/accord.typ paper/ACCORD.pdf
#set document(title: "Accord: Design Principles", date: none)
#let ink = rgb("#19252a")
#let accent = rgb("#086455")
#let muted = rgb("#455660")
#let rule = rgb("#abbcb9")
#let label(body) = text(font: "Helvetica Neue", size: 8pt, weight: "bold", tracking: 1pt, fill: accent, body)
#set page(paper: "us-letter", margin: (x: 0.99in, top: 0.87in, bottom: 0.9in),
  footer: context [
    #line(length: 100%, stroke: 0.45pt + rule)
    #v(1pt)
    #label[ACCORD] #h(8pt) #text(size: 9pt, fill: muted)[Design principles]
    #h(1fr) #text(size: 10pt, fill: muted)[#counter(page).display()]
  ])
#set text(font: "Palatino", size: 11.5pt, fill: ink, lang: "en", hyphenate: false)
#set par(justify: false, leading: 0.57em, spacing: 0.80em)
#show raw: set text(font: "Menlo", size: 0.88em)
#let principle(n, title, body) = block(width: 100%, above: 13pt, below: 6pt, breakable: false)[
  #grid(columns: (23pt, 1fr),
    text(size: 15pt, fill: accent, weight: "bold", str(n)),
    [#text(size: 15pt, weight: "bold", title)#v(4pt)#body])
]
#let example(body) = block(width: 100%, above: 11pt, below: 9pt,
  inset: (left: 22pt, right: 12pt, y: 7pt), stroke: (left: 1.3pt + accent), body)

#text(size: 34pt, weight: "bold")[Accord] #h(12pt) #label[DESIGN PRINCIPLES]
#v(4pt)
#text(size: 15pt, style: "italic")[What may one program rely on another to do?]

Alice and Bob are building different parts of a program. Bob needs a service from Alice. Can he finish his part before she writes hers? Can Carol check the result without knowing what languages either of them used?

Accord is a design for a contract language. Its purpose is to let Bob say exactly what he needs from Alice, and Carol say exactly what she needs from Bob.

#principle(1, [The contract is the unit of substitution.])[
  If Bob justifies a conclusion from the contract alone, it must still hold when he replaces Alice’s implementation with any other that meets the whole contract under the same conditions.

  Choose an implementation before starting a session. To replace it in midstream, prove that the new one can interpret the old state or that a transfer preserves its meaning. A contract identifier names a promise, not a session.
]

#principle(2, [Specify the operations together.])[
  Bob wants to start a checksum, feed it bytes and ask for the result at any point. Three signatures would tell him how to call the operations. He also needs to know how one call affects the next.
]

#example[
  *Checksum.* Bob has exclusive use of the session. Its mathematical value starts at zero. Feeding a byte replaces the value by its bitwise exclusive OR (XOR) with that byte. Asking returns the value and leaves the state alone.
]

#block(inset: (left: 23pt))[
  A contract describes a collection of operations and the mathematical relationships among them. It says what the caller must provide and what the supplier must guarantee. A single operation is the simplest case.
]

#principle(3, [Let the caller finish first.])[
  Bob must be able to write, compile and prove his program before Alice delivers anything. His proof is conditional on the service meeting its contract.

  Suppose the service doubles any nonnegative integer below $2^63$, returning the exact sum in a 64-bit word. For #box[$0 <= x < 2^62$], Bob can return #box[$4x$] by calling it twice. The first answer is at most #box[$2^63 - 2$], so the second call is legal.

  To compile those calls, Bob must also know how to pass the argument, where to find the answer and how much stack to reserve. A maximum stack allowance lets Alice choose any implementation that fits.
]

#pagebreak()
#label[THE AGREEMENT AND THE EVIDENCE]
#v(6pt)
#text(size: 15pt, style: "italic")[What crosses the boundary?]

A caller needs a promise. A verifier also needs evidence. Consider two ways to meet the checksum contract. Each row describes a complete implementation.

#block(width: 100%, above: 10pt, below: 10pt)[
  #set text(size: 10.4pt)
  #table(columns: (1.1fr, 1fr, 1.6fr, 2fr),
    stroke: (x: none, y: 0.5pt + rule), inset: (x: 5pt, y: 6pt),
    table.header([*Encoding*], [*Start*], [*Feed a byte*], [*Answer*]),
    [Direct], [Store 0], [XOR it into storage], [Return the stored byte],
    [Complement], [Store 255], [XOR it into storage], [Return the inverted byte],
  )
]

Start with the first row and ask for the answer using the second. The second inverts the stored zero and returns 255. With no input, the contract promises zero. A supplier may combine pieces from different sources, but must prove that they work together.

#principle(4, [Keep only what the recipient requires.])[
  Within Alice’s team, preserve useful information. At each boundary, specify what the recipient needs to call the service, check the evidence or load the code. The recipient’s tools must remove everything else or refuse the delivery.

  Bob can reason about the checksum value without knowing its encoding. Alice can use the encoding in her proof. Seeing it in the evidence gives Bob no right to depend on it.
]

#principle(5, [Make the agreement independent of the tools.])[
  Keep the mathematical facts that types express. For example, adding one to 255 gives 256 in exact arithmetic and zero modulo 256. Bob needs to know which result to expect. He can use his own language and types to express it.

  State the machine obligations too: layout, permissions, resource limits and what may affect the trace of instructions and memory addresses. A lookup that reorders a table still needs write permission, even if it preserves every mathematical answer.
]

#principle(6, [Apply the same rule at every boundary.])[
  To Carol, Bob is a supplier. She chooses the contract she needs. Bob sends the machine code and its proof together. Carol’s verifier checks the actual instructions and call targets against her contract. Wherever Bob used a promise from Alice, the evidence must establish that promise for the code selected. The same rule applies to Alice’s suppliers in turn.

  Make the remaining assumptions explicit. For instance, the loader must place the code so that each call reaches the entry the verifier checked.

  Carol must be able to establish why verification is sound without relying on either supplier’s compiler or prover.
]
