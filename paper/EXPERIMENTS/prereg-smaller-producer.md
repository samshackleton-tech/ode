# How much search does a guided return proof need?

Base `a169e6e`. Suppose a cOder selects the [return-case policy](results-case-start.md) for a function: when a comparison stalls at a return, divide on its own difference at the start of the current proof case. Does a producer following that direction still need to search among alternative proof strategies?

This is a first deletion experiment. **Keep the arithmetic solver.** Test the control of proof construction, not the cost or necessity of its individual algebraic methods.

## Fixed inputs

Use all nine [small programs](prereg-comparison-placement.md), including the two failures, on both targets. Reconstruct them using `comparison_placement.freeze`. The eighteen sets of source, object and statement files must match SHA-256 `04db56c4564fc62fc194f20b8619acfbc55932212cfa7cbf9b0cf7a5e3ac92f9` of the sorted paths relative to the input directory, each followed by one space, the lower-case SHA-256 of the file and LF. Check the expected contract IDs before discovery. Do not consult earlier evidence to construct a proof.

Run `pack --verifier both --show-search --json` in fresh processes with the proof cache off. Only disposable copies of the producer and adviser may differ. Use the same compiler, contract binding, statement, initial loop machinery, request interface, deterministic limits, arithmetic routines, trimming and both ordinary final verifiers. Count all attempts, including the regular quick and full passes on failure.

## Three producers

* **P0, ordinary.** Use the installed automatic strategy. Predict four successes in eighteen jobs.
* **P1, small and guided.** Replace the central decision loop in the disposable [position producer](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/case_start.py). Ask the same questions but follow a single course. Supply local arithmetic for entailment and equality of arguments. At a branch try to refute the path, otherwise keep it. On a disequality use `live`. For a single specification choice, carry the unique candidate or open the single definition. Use the full producer’s local comparison tests in the same order. If they do not settle the question, apply the selected return-case policy immediately, with its position, column and depth checks. A required rewind to the start of that case is allowed. Do not guess a different position, try a rival opening or retry an earlier choice. Stop on missing guidance, ambiguity or a question outside this set. Report these limits even if all the positive controls pass.
* **P2, full and guided.** Use `case_start.located()` and its measured adviser. It tries without a division first and can then retry with divisions. Keep its other searches. Predict the previous fourteen successes.

Use the identical adviser and the same division rule for P1 and P2: for a comparison of difference `d`, use `d` unless the local arithmetic has already established `d ≥ 0`, in which case use `−d`. For `below`, use `d`. No per-example names, columns, offsets, case lists, previous partial proofs or operand counts may enter the strategy. The author selects this rule for the entire basket, not just for the examples it solves.

## Attribution and predictions

1. Predict that P1 matches P2 on successes and complete certificates. Expect both to stop on `before_return` and `parity` without a division. Compare the actual last questions. Predict strictly fewer discovery requests and lower charged arithmetic work for P1 than P2 on the whole set.
2. Separate the effect of starting earlier from the effect of deleting alternatives. **Early** is P2 with only the initial attempt from an empty proof allowed to divide immediately. Keep all its other decisions. Predict the same successes. Expect some savings to survive for P1 even against Early. If the counts tie, do not credit a work saving to the deletion.
3. Withhold the position from P1 by using the ordinary adviser. Predict loss of all fourteen proofs, including those P0 proves with its own search. On each P1 success also omit the first division from the finished proof and require both ordinary verifiers to reject the altered evidence in the intended function. Check submitted positions against the actual return trees. Preserve all contrary outcomes.
4. Report discovery and trimming separately, charged arithmetic and fact work, additional adviser leaf evaluations, proof sizes, divisions, and the size of the decision loop and whole producer. Keep rejected attempts in the totals. Repeat on a fresh build. No timings, installation, language proposal, verifier change or live cOder trial. These examples were selected to study comparisons. Do not infer that a smaller producer suffices for all of Ode.
