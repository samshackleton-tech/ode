# Can one program meet both local contracts?

Base `242c5ad`. In the [two-entry layout](results-two-entries.md), the two packing names can have the same address. The model still looks up a callee by name. Does one **and the same `Program` value** meet both contracts, or have we only proved a claim about each name separately?

## Claim

Keep the existing `Ode.Program`, `RunsPlain`, `Meets`, `Linked` and `verify_all_sound`. Work in a fixed model world. Prove that when the base address and complete decoded code are equal, changing just the current program’s own name preserves `RunsPlain` and `Meets`. Keep call targets, the world’s name lookup, permissions, continuation and each contract’s own precondition and postcondition. Do not infer that the two contracts are interchangeable at a call.

Construct a model world from the decoded functions and their actual object positions. Place `.text` at 4096 and each function at that origin plus its symbol offset. Require a one-to-one match of names, a positive extent for each function, fitting instructions and either disjoint ranges or an exact coincidence with equal decoded code. Compare whole instructions, not a count or a digest. Prove `Linked`. Using acceptance of that job, derive both `Meets` conclusions for a single packing program whenever the packing names coincide in that world. Distinguish this stronger placement test from `Linked` alone.

## Tests

1. Use the eight objects, statements and certificates [pinned in the numerical study](prereg-five-words.md). Repeat the ordinary complete audits and reconstruction with proof discovery barred. Compare names, offsets, sizes and decoded call roles. Require the five- and six-word packer interfaces and the 40-byte export. Check placement and `verdictAll` for the same job. Predict eight valid placements, four shared packing ranges, and the one-program result on those four only. The placement must distinguish layouts even when the decoded statements match.
2. On separate model inputs only, omit or repeat a name, shorten a range by a byte, overlap only part of two ranges, and give two coincident entries of equal length different decoded code. Require rejection by the placement test. Ask whether name-based lookup, code equality to each function’s own definition and address fit alone can still hold. Also try a common small aligned translation: a valid model placement need not be the recorded placement. Keep the actual object and its proof fixed. Do not report these controls as new object audits.
3. Try losing base agreement or code agreement in isolated versions of the argument. Require failure for the intended reason. Check the axioms and reproduce the earlier numerical tests. Record any qualification needed by the proof or any disagreement.

No new rule for Bob, reader change, language feature, hardware or timing study. The theorem concerns the model after decoding. Matching a symbol table is not a proof of a physical linker. This comparison does not yet ask which entries meet the five-word caller’s precondition.
