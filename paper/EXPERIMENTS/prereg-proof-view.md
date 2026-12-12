# Can a cOder inspect a particular deduction?

Base `d7c1c25`. This is an offline tool experiment, not a change to the language or to Bob's verifier. No live cOder trial. The [four-case proof](results-proof-choice.md) suggests two questions: where is the argument doing work, and what exactly justifies one of its deductions?

## Fixed inputs

Freeze the object and proof together, not the path to source. On x86-64 and AArch64 use `adjust`, `either`, `changed` from `proof_choice.py`; the three [reference solutions](tasks/); and the [same recovered X25519 program](replay-pilot-c335-ode2-x25519-unlock.md) on both targets. That gives fourteen bundles including calls, joins, loops, proof cases, arithmetic, and real machine branches. The sorted manifest of names, contract IDs, code and proof sizes, row, step and conclusion counts, and SHA-256 object and proof digests has SHA-256 `976582e2aadfb17bbe28bc21b5ee41a70b09bb493078b6d2bfa2dfe0fd449623`.

## Test

1. Inspect the supplied object and certificate. No proof generation. Require both verifiers to accept the original evidence. Refuse a corrupt derivation or a mismatched expected contract rather than inventing a plausible explanation. Keep the distinction between a supplied expectation and reading the embedded contract.
2. Count items and arithmetic steps by function, find proof case splits, and locate a large deduction by its physical line in the original certificate, including any helper header. Match independent counts across all fourteen. Do not describe these structural counts as time, verification effort, or the number of attempts the prover made.
3. Replay the prefix leading to a chosen item. Show the decoded instruction location if the replay supplies one. Distinguish a prefix request from the choice actually made in the finished proof. In particular the first split in `changed` precedes opening the definition; the recorded certificate cannot reveal the producer's earlier comparison attempt.
4. Explain the arithmetic group containing the selected line, including local row numbers, premise or step, coefficients, declared divisor and rounding, and final contradiction. Test negative floor division. Explain at least one arithmetic group per object, including a dead branch in `either`, an entry bound, and a return case in `changed`. If a location or premise origin cannot be established, say so instead of guessing. Record any gaps.
5. A first view need not infer source identifiers, reconstruct a complete proof tree, explain a failed search or show the original discovery cost. Those are separate design questions. Keep the inspection code outside the verifier, prover rules and contract identity.

## Independent review of the base

Before extending the tools, run the two fresh bug audits of `196f394..d7c1c25` registered in the commit message. Resolve concrete defects or identify the semantic decision they require. These are review calls, not measurements of cOder productivity.
