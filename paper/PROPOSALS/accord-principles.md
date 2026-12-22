# Where to draw the boundary of an agreement

Status: design principles for investigation. [Accord](../ACCORD.pdf) is the two-page statement for readers. This note records what would distinguish competing designs. No change to syntax, execution, accepted files or content identifiers is proposed here.

Suppose a supplier offers three operations: initialize a checksum, feed a byte and query it. Starting from zero, the query must give the bitwise XOR of the input so far. We want to give a caller enough information to finish a client while giving the supplier freedom to choose an encoding. Neither a proof technique nor the name of a producer is a promise to the caller.

## What to compare

**A. Specify each operation separately.** This works when the required facts at every call boundary can be stated separately, for instance with a common specified byte encoding. But if each operation can choose its own interpretation of opaque storage, three proofs can be correct individually and give the wrong checksum together. Specifying one particular encoding merely to make the proofs connect rules out other useful implementations.

**B. Put a shared abstract state or relation in the contract.** The caller can reason from an intermediate abstract value without carrying an input history. One interpretation must work for all the operations. The supplier proves that it does. This is a candidate where the state, authority over it or a relationship with another object must be passed between components. The client is not entitled to inspect the representation. A type name alone cannot establish the laws.

**C. State the observable agreement; let the proof supply a relation.** For the [checksum client](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/XorClient.lean), requiring the right answer on every finite history is equivalent to requiring one such relation. Reachable pairs give the caller an inductive invariant without choosing an encoding. This uses a deterministic mathematical model, a query with no effects and an exclusive session. It does not show that histories suffice for every service, that lists are cheaper than relations, or that a source-language type system can be deleted. A byte-level client still needs machine obligations. Never silently turn a result about legal histories into an obligation over every possible storage value.

A simpler presentation for the checksum is a mathematical byte that starts at zero, changes by XOR on each input and is returned by a query. This states C locally. The byte is a value for reasoning; it need not be the byte in memory. Publishing the latter as a standard encoding would be A. The history equation is a test of the local account, not a request for a second way to write the same agreement.

The discipline is to make an agreement the unit of substitution, require evidence for the whole agreement and introduce a concept only when a client or verifier needs it. Test B independently on a service that transfers live state. Distinguish the mathematical statement, machine obligations and evidence for the delivered implementation. That distinction by itself does not require three languages or three identifiers.

## Decisions left for real examples

- What is the smallest way to state that two call sites use the same session? A contract ID identifies a promise, not an instance. A call to initialize one implementation does not authorize continuing with a different one.
- Which facts belong to a standard machine profile, and which must be chosen per agreement? The caller needs enough information before code exists, including permitted effects and limits on resources. A common profile must itself have a precise meaning.
- Which information does each recipient require? The caller proving a program, the verifier checking the evidence and the loader placing bytes need different things. Enforce the boundary at receipt. Ordinary code and proofs can reveal incidental details; these principles do not establish confidentiality or prescribe a canonical encoding of proofs.

## Tests and scope

Use the [frozen caller](../EXPERIMENTS/results-contract-first.md), [two substitutions](../EXPERIMENTS/results-delivery.md), and [checksum controls](../EXPERIMENTS/results-xor.md). Preserve the separate failures of a wrong binding, a missing proof, a correct set of pieces with no joint argument, an incompatible transfer of live state and a second writer. The machine theorem has the same definitions and data on both sides. The checksum theorem is not a machine theorem. Neither is a general substitution theorem for a future language.

An eventual design must allow two parties using different languages to choose the same mathematical promise and machine obligations. Check the actual delivered instructions against an independent expectation. A verdict for an empty entry domain supplies no useful service. Require a meaningful legal client, not just a successful verifier response.

These principles add no productions or pages to the Ode language report (Meter 1) and no lines to `Core.lean` or work to the verification algorithm (Meter 2). Count the two pages of principles separately. For each proposed Accord feature, compare the length of the agreement, the work of the client and supplier, and the extra rules and implementation on the recipient’s side. Do not infer the cost of a type system from a single example.

## Dual-Wirth Review

Two reviewers, GPT-6.2 Sol and Claude Sonnet 5.5, each read the proposal twice in separate contexts. One reading included the recent changes; the other started from the proposal, excerpts and manuals. All four favored no production language or verifier extension on this evidence.

**The substantive disagreement was about the byte.** Both Sol readings favored one observable law, with a mathematical transition as a compact presentation. The Sonnet reading with the changes favored the history law with one common relation in its evidence. The fresh Sonnet reading asked why a checksum needs any opacity: pass its value as an ordinary byte and the compatibility question disappears. That is a useful comparison, but it would remove the freedom this test sets out to examine. Keep it as a control. No client of the abstract service should have to maintain a log at run time. Nor need a proof use the particular witness constructed in `history_iff`.

**What the theorems do not say.** The checksum proof does not show that the present machine language expresses its relation. A single byte of designated storage does not prove that a machine has no other persistent state. The decoded cut requires equality of the entire ordered list of named contracts, including any helpers, with the same definitions and read-only data. It cannot yet abstract from a change to a supplier’s helper set. `substitute` begins with a complete old verdict; `deliver` begins with a conditional client verdict and proves the results for a linked world. Neither makes matching interface names sufficient for substitution. The ordinary object audit permits one nonlocal export. No new bundle identity, dispatch protocol or rule for linking a session follows from this note.

**Checks prompted by the readings.** A stack cap belongs to the caller’s assumptions. Raising a cap changes the promise; using less than the agreed cap does not. With an explicit 16-byte cap on both targets, the existing `quad` example gave the same ID and both verifiers accepted it. An eight-byte cap failed on AArch64. Both engines refused an extra proof name, a duplicate function, an absent processor feature and a result depending on a disallowed argument. Both accepted the recursive Quickstart example and stopped when its machine decrease declaration was removed. Two comments that excluded all self-calls needed correction, not a change to the rule. These are parity tests, not a general equivalence proof.

**Next test.** Connect a fresh, exclusive checksum session to real instructions. Freeze the client and machine obligations first. Establish a legal initial entry and prove that each call leaves the next legal, including a query followed by another update. Compare different encodings with the same caller; inspect physical permissions, the binding of the operations to one session and the scope of the trace claim. A supplier may use a private invariant in this argument. If an obligation cannot be discharged with the present tools, identify it exactly before proposing a construct. Test migration separately.
