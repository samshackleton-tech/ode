# Can a shorter argument keep its mathematical description?

Base `0eaab81`. The [input-extent comparison](results-reduction-span.md) lost the connection to `fold` when `pack_limbs` took the first five words of a six-word local sequence. Test a change to that one conversion in **disposable copies** of Lean and Rust. Keep the shipped tools, the original comparison and all its failures intact.

## Candidate

An argument key lists four-byte word identifiers. Let `n` be four times the list length. Consider a recorded sequence of `k` elements of width `e` bytes. Match a nonempty argument only when `n ≤ k × e`, `n` is a multiple of `e`, and the identifiers for the first `n` bytes match the complete key in order. Use the first match, as in the existing traversal. Describe the argument as **`n / e` elements**, with the original element definition and its arguments. Do not change the recorded producer, the frame, its bounds, the caller’s permissions, offsets, machine rules, proof format or any other conversion.

This is a hypothesis about the symbolic representation. Mere containment is not enough. Prove validity and equality to the denotation of the key in the actual Lean soundness argument, including what happens to the length. Rebuild the soundness proofs with the original eleven statements and only standard axioms. Aim for no growth in `Core.lean`. Count the change in the soundness argument and the second verifier separately.

## Discriminating tests

1. Use the exact sixteen saved object and certificate pairs from the extent comparison, **including the failures**. No new proof discovery on these jobs. Require complete binary audits by both implementations in each environment, the expected ID, ABI and coverage. Predict that both cases with the 40-byte helper now pass on both targets and in both orders. The 48/48 controls must still pass. The caller granting 40 bytes to the 48-byte helper must still fail at the same call. Inspect the intermediate sequence length and the next request. Record any additional limitation, not just the number of successes.
2. Exercise the conversion directly in both languages: full and shorter matches, missing or exchanged identifiers, a noninitial part, a request past the end, a partial element, an empty argument and competing matches. Include element widths 1, 2, 4 and 8. Test that a sixth element cannot be obtained through a five-element description. Challenge the tests and the proof with isolated omissions of the necessary conditions.
3. Replay the [fourteen frozen pairs](results-proof-view.md) and all twelve [accepted reduction cases](results-sixth-word.md) on both versions, cache off. Check actual verdicts and artifact identity. Run the Rust unit tests, theorem tests and regression suite. Try to construct a separate small job whose older proof needs arithmetic for a pair of halves. If a new symbolic name suppresses that request, an old certificate may fail. Test the same certificate in both environments before any separate discovery. A green basket alone does not establish compatibility.

No production installation, caller migration, timing or hardware run on the strength of an experimental verifier. A change to the accepted proofs needs a separate design decision even if the new proof of soundness succeeds.
