# Which byte did the counter ask about?

Base `61188c9`. The [deliveries](results-count-delivery.md) establish the right number of units for every word length. A quotient, though, does not identify a byte. Does every execution of these instructions really present the index in [Bob's plan](results-count-client.md) to the supplier?

## Questions

1. Let `M = 2^64`, `d` be 64 or 1,024 and `n < M`. Keep the index operation `floor(i/d)` on `i < M − 1` and the final increment. Determine the exact set of indices that would give the required answer at each length. Could a different choice use a smaller input range? Seek the least possible exclusive upper bound and a choice that achieves it. Compare it with the [first failure of rounding by addition](results-count-wrap.md). This part concerns numerical plans, not new implementations.
2. Use the actual caller instruction prefixes. For every word length, identify the first call, its destination and the argument in the supplier's entry register **after** the machine transfers control. Seek a proof for every execution from the [same entry family](HelperDelivery.lean), including the free choices of the plain machine. Use the existing `fetch`, `execP`, `afterCallP` and `EndsP`. Distinguish reaching an instruction, entering the supplier and returning to the caller. Do not add a trace event, change the semantics or make the register an output of the contract.
3. Connect the argument theorem to all eight compositions. Seek the exact image of the first argument over complete executions, including existence for every index claimed reachable and exclusion of the spare word. Compare with a different numerical choice giving the same count. A fact about these particular instructions need not hold for every replacement satisfying the entry contract.

## Evidence and controls

Keep the twelve [caller files](count_client.py), sixteen [supplier files](count_index.py) and sixteen [assembled files](count_delivery.py) fixed at their published digests. Reconstruct the decoded jobs from the actual pairs and check complete functions and placements. If the proof uses a concrete description of any instructions, compare it to the decoded ones. Identify which comparisons run outside the kernel. Keep proof discovery off. No new proofs for the files, no new supplier or caller, no execution of altered programs on hardware, no timing measurement or live model trial. Work in mathematics and Lean without a new verification rule or language feature.

Try changes to operands, offsets, the input at zero, the claimed argument, the transfer and the bound. Require stops for the intended reasons. If a control preserves the result, distinguish a numerical coincidence from identity of a program or equality of arguments. Report any part that remains a test rather than a theorem.
