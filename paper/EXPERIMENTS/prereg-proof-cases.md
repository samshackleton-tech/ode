# Which case supplied this premise?

Base `1139aca`. In the [first proof view](results-proof-view.md), line 35 of `changed` says `v0 <= 0` and attributes it to the prefix context. Can the cOder see the split that supplies that inequality, including the correct side of a nested split? Can she distinguish a case assumption from facts that were already present at entry or arose in a machine instruction?

## Fixed test

Use the fourteen [frozen pairs](prereg-proof-view.md). A direct count gives 46 `t split` tags across eight certificates. Both verifiers must still accept the original bytes. No changes to their proof rules, the emitted code or the contract. The view may replay the ordinary rules using the advice tools. It must not supply evidence for the verdict. This is an offline tool test, not a live cOder trial.

1. Report the split, the two parts of its proof, and the return address as a byte offset in the function. Obtain boundaries from replay, not from searching for comparison tags, matching variable names or dividing the remaining lines in half. Keep physical certificate line numbers across helper blocks. Check all 46 splits, including the repeated conditions in the Zstandard reference; count gaps explicitly.
2. In `changed`, expect four cases, not three sequential decisions. Link the same second input to the appropriate split in each half, never to its sibling. Cross-check the reported active conditions against arithmetic facts from independent prefix requests. Distinguish assumptions from conclusions. In `either`, do not let a proof split at one return leak into the other return.
3. Try a proof with no further items on one or both sides, and vary the size of just one side of a valid proof. Test a false boundary as a mutation. Show what happens when a condition is repeated or already follows from the context. Do not claim that both sides are reachable.
4. For the masked sum, distinguish the facts supplied by the two splits from the facts about quotient and remainder. Only label an instruction or entry fact when a replay observation supports it. Where the view cannot attribute a premise, keep the weaker explanation. Check the ordinary view on files without splits as well.
5. Report what happens to the prover, the verifier kernel and the two independent answers. A source name, a proof-search trace and an argument that a certain case split was necessary are outside this test.

The commit registers two fresh reviews of the preceding tool changes. No language or proof-format decision is part of this experiment.
