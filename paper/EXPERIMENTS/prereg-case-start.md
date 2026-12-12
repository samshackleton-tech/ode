# Ask where the current return case began

Base `03d4a5b`. The [placement comparison](results-comparison-placement.md) found a good division and an expensive way to locate it. Can we remove the search for a position altogether? This is a separate registered experiment. The previous two variants missed their cost threshold. Those results stand.

## One candidate

Use disposable copies of `odeprove` and `prove.py`. Leave `Core.lean`, both verifiers, the proof grammar, the compiler, the registered sources, the contracts and all search limits alone. The commit also registers a fresh review of the placement comparison.

* The adviser may report the proof item index at the beginning of the current **return case**, the number of symbolic columns present there and the remaining depth for divisions. For a return being processed in parts, remember the start of the return, not the start of the last obligation. Clear it on completion. For a return that already contains divisions, reuse the `caseSpans` walk and `symReturnBody` to identify the leaf that poses the question. Check that the failure agrees with the actual replay. Count the extra leaf evaluations in this diagnostic separately. Do not report a return location for a loop invariant.
* In the previous combined comparison procedure, replace the scan with this single position. Convert an item boundary to a line boundary, respecting complete arithmetic groups. Decline to offer a division if the location is absent, depth is exhausted or any column of the candidate row lies outside the available range. Do not initiate a second search for divisions on the strength of such a question. Do not try another position. Keep the previous local arithmetic, second attempt, successful proposal replay and trimming policy so that avoiding the scan can be measured separately.

## Controls and predictions

Compare with Original and Cursor in the [registered placement trial](prereg-comparison-placement.md), using the same tools except for the changes above. Verify the fixed inputs by digest. Run all 18 small inputs and the eight larger controls, cache off, both ordinary verifiers against the expected ID. Compare objects, proofs, verdicts, decisions, stopped proposals, requests, arithmetic charges and changed function histories. Repeat the same Sol X25519 stress case separately. No live cOder trial or timing comparison.

Predict the same 14 small successes as Cursor with identical evidence. Predict no division attempts on `before_return` or `parity`: the former has no return location, the latter needs columns that do not exist yet. Predict no change on `red`. For the larger controls, require all eight previous successes and the same object bytes, with at most 1% more total requests or arithmetic units than Original. Predict fewer requests, no stopped division probes and identical evidence. Report differences even when the count improves. A smaller request count does not offset arbitrary extra computation in the adviser: report what the new observation costs and what code it adds or removes.

Check entry at item zero, a return after an arithmetic group, a later sibling after a completed case, and the depth limit. Withhold or damage the location and require a causal loss of the relevant decision. Verify that erasing the diagnostic from sampled replies leaves the ordinary replies, not just their first lines. Require both verifiers to reject missing necessary evidence. Do not install the candidate as part of the experiment.
