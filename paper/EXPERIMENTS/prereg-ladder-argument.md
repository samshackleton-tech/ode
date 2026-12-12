# Can a cOder direct a single inductive step?

Base `cf3c4da`. Offline investigation of the saved AArch64 `runladder` from C335, prompted by the [search view](results-search-view.md). No model trial. No change to the ordinary prover, either verifier, instruction bytes, input contract or loop invariant. No new evidence rule. The fourteen frozen controls and the live scores stand.

## Frozen inputs and scope

Use the independently generated AArch64 submission, not the x86-64 source that already works on both targets. Its source and object BLAKE3 digests are `dmguq6ruta5ai44javessd4m533n5l3uvyb275ynziofp6tv7fpq` and `esvlnxdzjit7wjomkapec3gq35tlgufymlqc2rs2dhqjr6fvhqlq`. The SHA-256 digests of the statement and proof head ending at the declarations of `h16` are `0b1099a47ffd643d11a3801f73c37c67efc52315ad1cac7b31aaaca0b9fd4679` and `c0babd7e16ecb0d900e63b27923beb7ac58db33c897da07aacf6dda1339927e4`. Use the saved entry prefix up to the first loop-back obligation, recording the exact boundary. Do not count replaying a successful prefix as verifying the function.

**Separate type issue discovered during preparation.** In `tasks/x25519_spec.ode` the last parameter of `cswap_w` is declared `&[u8; 32]` but the callers pass numbers and the result is declared `nat`. The type occurs in the embedded contract, whereas the decoded definition has formals and a conditional expression. This is a blocker for claims about static typing of that reference. Keep it fixed here. Test and report the impact separately before any migration of a contract or experiment control.

## Hypothesis

The invariant states that the initial answer equals the answer from the current state. To prove it again, unfold the recursive definition **once on the old state**, not on the new one. Relate that one step to the values just computed. Do not compute the rest of the ladder. For phase zero, use the existing result of the bit helper rather than evaluating division in the specification. Test whether the same decision works for more than one output word.

## Controls and outcomes

- Reproduce ordinary search with the earlier 256-request isolated budget, no cache. Use only existing certificate items for directed attempts. For the first phase, compare at the same starting point with the same budget, including any probes made by a repeatable producer. Also count any further exploratory attempts separately. Do not compare wall times.
- Inspect call relationships at the actual request. No guessed register mapping or new premises. Make the opposite choice and omit a necessary link. Compare which obligations the resulting prefixes reach. If the proposed choice fails, record the first real obstacle and why it matters. Distinguish an input error, a search limit, a missing argument, and a missing rule.
- Record progress by clause, back-edge, and phase, not by the mere length of a proof. A move to a different branch or clause is a local result only. For a complete helper require both verifiers on the statement through that helper with all its dependencies. For a complete program require both on the supplied object, proof and expected contract.
- If the method helps, try expressing the same decision without call indices in an author-side experiment. Keep this separate from the hand investigation. There is no approval here of production syntax, a new rule, or changes to the reference.
