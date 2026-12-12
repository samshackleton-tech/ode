# Check the mathematical interface before erasing its types

Status: reviewed proposal. No change to acceptance or to a task identity has been adopted. The [reproduction](../EXPERIMENTS/results-swap-carrier.md) is at `189f6c5`.

## Problem

Bob asks whether the actual instructions implement a particular contract. Comparing the contract digest tells him which text he has. Checking the proof tells him something about the decoded statement. The distinction matters if two *different* texts yield the same definition in that statement.

```ode
spec fn pick(kt: nat, a: nat, b: &[u8; 32]) -> nat {
    if kt == 1 { b } else { a }
}
```

The last parameter is a reference to bytes. One arm returns it as a number. A postcondition can even call this definition with a number in that position. The current tools accept both errors in the experiment. Changing only `b` to `nat` changes the contract ID. On each ISA the machine instructions, statement and proof are identical after accounting for the different export symbol. The two independent verifiers check the same input. Neither can recover information the front end discarded.

This contradicts the report's claim of static specification typing. It is not a counterexample to the eleven theorems about the decoded program. The same mismatch occurs in `cswap_w` in the X25519 task specification. Do not start another live cohort against that reference until the issue is resolved.

## Alternatives

**A. Repair only this task and diagnose calls during source compilation.** Correct `cswap_w` and all active pins. A cOder sees a source error before proof search. This leaves Bob vulnerable to the same error in an independently supplied `.ocl`, an embedded contract or a helper in the proof. His conclusion could not include that those interfaces agree. Would a narrower documented guarantee be defensible?

**B. One static relation on the existing expression tree, at both boundaries.** Require agreement in the kind of mathematical value at a parameter, at its uses and at the declared result. Run the same relation on linked source specifications for a diagnostic and on the actual contract with its reachable definitions before translating it to statement terms. Include the contracts supplied for helpers. Keep the certificate and instruction semantics intact. A successful type pass is not a proof of the computation.

- Collect the declared signatures first, then check the expressions. Scope identifiers lexically, including `let` and comprehension variables. Check both arms of a conditional, even when a particular caller always chooses one arm. Check argument count and each argument against its corresponding formal, independently of whether the body uses that formal. Include the contract expressions that invoke definitions. Do not infer the type of an argument by looking at the value the chosen arm produced.
- Distinguish at least numbers, truth values and sequences. The motivating error is a reference or sequence passed as a number or the reverse. A read of an element yields a value, not the containing sequence. Respect the existing translation for word operations, arrays, structures and slices. Do not invent conversions or alter bounds to make a test pass. Determine which combinations are already defined by the language and surface any real conflict as a separate decision. A first increment that enforces only number versus sequence must say exactly that; it must not advertise a complete static pass.
- For imports, resolve the local binding before checking the referenced signature. Validate the export independently. A helper block can refer to export definitions but must never complete, shadow or change an export declaration. Check the combined environment after the existing name separation. A helper fragment alone is not necessarily a closed program. Validate compiler-generated helper definitions by the same rules, with causal tests for mistakes in lowering. No special cases for particular names or digests.
- Reject a mismatch before issuing a verdict on a machine proof. Identify the definition, expected and received kinds, formal or result, and source location where available. Do not reduce every type error to a generic canonicalization failure. Check `pack`, `check`, `audit`, external contracts, cached and supplied proofs, and the independent proof-reader path. Name the exact boundary: standalone statement verifiers do not read the source language.
- Bob already relies on the contract reader and translation for the conclusion about the source text. A shared type pass also becomes part of that reliance set for interface compatibility. Measure its size and cost separately. Do not add a claim to the statement without checking it, or assume that the two verifiers independently establish this property.

**C. Carry the types through the statement and prove a typed translation.** Preserve declarations and typing judgments in the formal model and implement the checks independently. This could offer Bob a stronger conclusion than B, provided the relation to the contract text is itself established. It changes a verifier interface and potentially the proof model. It needs a separate design, proof of the new property, parity tests and a measured increase in scope. Just copying annotations into a statement would solve nothing.

These choices are about static compatibility, not a proof that every specification function terminates on every admissible argument. Termination, definedness, refinements, width checks, machine effects and trace policy remain separate obligations. Correct any overly broad description of what current tooling establishes. No weakening of the existing theorems or acceptance rules.

## Identity and migration

There is no in-place reinterpretation of an ID. In the experiment the specification module changed from `zpkfeb45b2kfspo4mjqv2p7uu5aojcmzkfvg7agey7bagrvh4utq` to `ngplw3vdmnd3easb7cfnj2phi6cfm7lhxcdujfd5pd4xjqxz4rbq`. The contract changed from `o4n5hagpni5crat3xjqy4lnz5y3dkcafrxsvnwkjgth2bd7f2i6q` to `bprjuvl3lxzuqtvenldipgttwryihhwyq7njebabag36ppinmspq`. Any migration requires an explicit decision. If approved:

1. Fix only the third formal in `tasks/x25519_spec.ode`. Change the reference import, the task's prompt header and expected ID, and the native harness's symbol together. Recompute both IDs independently. Inventory active clients, tests, cached results and examples. Rebuild from source; do not patch object or proof names in lieu of verification.
2. Keep earlier registrations and results tied to their original inputs. Mark the series boundary. Preserve the original regression basket as evidence. Replace affected positive controls only in a separately named basket, and turn malformed inputs into explicit negative controls on both ISAs. Do not count rejection of a formerly accepted type error as a failed arithmetic proof. Re-run the recovered program against the revised module too; do not presume it will pass.
3. Require all six task reference builds with the proof cache off, both verifiers, matching-hardware native tests and object-code comparisons. Keep prior pins for every contract whose text did not change. Check crossed IDs in both directions. A proof about the new ID cannot authorize the old one.

## Questions for review

What is the smallest principled solution that catches both errors without importing a second language into the kernel? Try to defeat B with aliases, an unused wrong formal, unreachable branches, an imported definition, a helper header, a generated sequence and a direct `.ocl` input. Identify any accepted idiom whose semantics the draft accidentally changes. Where should the relation live, what should it reject, and exactly which claims should wait for C? Which other checks or mechanisms would it let us delete?

## Dual-Wirth Review

At `4d13a09`, GPT-6.2 Sol and Claude Sonnet 5.5 each reviewed the draft in two separate contexts. The delta reviews included the recent experiment diff. The fresh reviews used the proposal, code excerpts and manuals without that diff. All four rejected A as a solution, recommended a narrower B and deferred C.

**One rule, not two opinions.** The mathematical definition must return the kind of value it declares. Its callers must supply the kinds it asks for. Check that rule while translating the resolved declarations, before losing their types. Use the same rule for early diagnostics, but never let a successful source build authorize a contract supplied to Bob. An independent parser for checking, a second table of operator meanings, a claim of successful typing in the proof and a special case for this task would all add work without solving the problem.

**Where the reviewers differed.** Sonnet proposed a small scalar versus sequence distinction, following record fields where needed. One review suggested trying a separate Boolean category across the corpus. Sol stressed that a runtime encoding is not a rule for source conversions: `true` becoming `1` does not authorize every number as a predicate. Nor does a successful corpus sweep decide that question. Start with the narrower distinction. Track element and field kinds, so that reading an element is distinct from passing the container. Keep the existing rules for `old`, fixed arrays passed as slices, Boolean results, word operations, and wide arrays translated to bytes. Do not infer new conversions, change the word-mode heuristic or claim to establish widths, lengths, refinements, definedness or termination. Stop on a form the relation cannot account for. Investigate each conflict separately before proposing a language rule.

**Check the actual path.** Reading the code settled two questions the excerpts left open:

- `ode_canon._parse_ocl_ast` uses `parse_ode2` directly. It does not go through `ode2_ocl.parse_ocl_file`. Canonicalization decides identity and can drop definitions. It is not the place to establish this property. Check linked source before merging definitions; check the actual bound export again, as a closed unit, before checking helpers.
- `statement.statement` reads `ode.Spec`, but `statement.definitions` parses the text again with `ode.Parser.file`. `ode.with_proof` also uses `Parser.file` on the helper fragment alone to collect names. A fragment can legitimately refer to an export definition. Collect names without requiring a closed fragment, preserve separation, and check the extension with the export definitions available for reading. Emit the statement from the same resolved declarations, including constants, helper contracts and generated definitions. Eliminate the second parse for definitions rather than adding an option to turn validation off.

**Tests that distinguish the claims.** Give `pick` correct callers and one bad result arm. Separately, have it ignore a formal and pass a wrong argument. Test both directions, a constant guard, wrong arity, imported aliases, lexical scope, a helper using an export, a helper attempting to complete one, and a deliberate mistake in a generated sequence. Check the specific diagnostic and that no proof search or machine verification supplied the rejection. Exercise embedded and external contracts, supplied and cached proofs, both targets and each verifier selection. Direct replay of the original erased statement and proof should still succeed in both standalone tools. They cannot check a declaration they never received.

Require byte comparisons on the positive controls, including `all_zero`, element reads versus slices, records, `old`, rotations, byte packing and comprehensions. Compare canonical text, IDs, statements and machine code; replay the same proofs. Keep the migration tests above separate from the experiment about sharing the swap definition. Reject crossed IDs at the identity comparison, not merely because one version has a type error.

**Cost and decision.** The recommendation adds no grammar production, statement field, certificate item or verifier rule. Count the extra code Bob relies on in the shared reader, including any compiler routines that enter that path, and measure reader cost separately. Neither the size nor that cost has been measured yet. The requested decisions are whether to implement this limited check and whether to replace the active X25519 reference and pins together. Until then the corrected copies remain experiments.
