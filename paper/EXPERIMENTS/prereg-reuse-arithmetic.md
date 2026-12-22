# Can the question supply the arguments of a proof?

Base `1be400e`. We already know from the [reduction component](results-reduction-component.md) that comparing two finished export proofs reveals a renaming of 72 columns. **Do not use that renaming.** Can the cOder carry the same arithmetic deductions from either program to the other without searching again or seeing the receiving proof? This tests [sharing a derivation](../PROPOSALS/contract-evidence.md), not importing a theorem.

## Inputs and separation

Use the recorded component, contract `j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q`, two ordinary verifiers and no proof cache. The following SHA-256 values identify the earlier complete proofs. Check each as evidence for its own object before learning from it.

| Source of deductions | Certificate SHA-256 |
|---|---|
| x86-64 | `88db359d36b7efb9502abd38f9d5893bdf3986b60c5baf7ff4bb07e4aecee8e1` |
| AArch64 | `14e215d2b35acebe8628266e119de4a01fabd85b07b9464da0c17d4883e0f0d8` |

Test each direction. Also make one new program: exchange the two adjacent calls of `pack_limbs` in `red` and change nothing else. Check the same expected ID before search. Compile on each target, obtain helper proofs and record ordinary search as in the [component study](prereg-reduction-component.md). Keep any compilation or helper failure as a result. For each new object use only the original proof from the **other** architecture as donor.

Give the recipient only its object, decoded statement, combined contracts and header through the export declaration (including its own two helper proofs), plus deductions from the donor. Give it no receiving export proof, partial proof, search history or column map. Keep the two directions independent. Reuse the [carry recipe](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/carry_link.py) to decide what values to expose and link. Do not copy opening or held-value positions. In a transfer, forbid calls to the arithmetic solver, even to choose a comparison. Use the donor's comparison choice on a matching question. The rule for verifying that choice is still the ordinary one. Count preparation, donor replay, transfer and controls separately.

## Tests

1. **Literal copying.** Try the other export body with the recipient's own header. Predict that the verifiers reject it. Never feed this result to the producer.
2. **Bind at the question.** Replay the donor one item at a time. At each arithmetic request use the request kind, constant and multiset of signed nonzero coefficients of its first goal as the key. Try naming each parameter by its coefficient. Require distinct coefficients and every column of the proof group to have a name. Keep the constants, multiples, steps and divisors. Merge exact duplicates; stop on conflicting deductions. A receiver looks up its question, substitutes its current columns and requires every starting row to be a local fact or the negated goal. Do not use fact positions, occurrence numbers, register assignments, target offsets or backtracking.
3. **Only if the direct rule falls short**, try a separate treatment that also uses the premises. Start with unique coefficient matches in the goal. Extend them only through a premise touching an already paired column, with exactly one matching local row, consistent constants and coefficients and unique new pairings. Eliminate used columns from the goal and premises. Stop on ambiguity or no progress. Cap at 65,536 row comparisons per group. Report the direct result separately. No solving, alternative-proof retries or hand-supplied positions.
4. Repeat with reversed fact and deduction order. Challenge the producer with an absent deduction, an ambiguous binding and a changed premise. Challenge both verifiers separately with a wrong substitution and a damaged step. Require rejection for the intended reason. Count actual distinct deductions, uses, requests, proof bytes and changes to the recipient's object. Limit each donor replay or recipient attempt to 256 incremental requests including the first. Preserve every stop. Only after the transfer compare with earlier full certificates.

Prediction: binding by the question alone suffices for all 17 groups in both original directions, with fewer distinct deductions than uses. The reordered calls should test the distinction between the mathematical pieces and their application in a machine proof. Count the approach as useful on this example only if it also works on at least one reordered target. Require both ordinary verifiers on the complete supplied evidence against each fixed object, ABI and expected ID. This is an offline study, not a timing, a live cohort or a production change. The commit also registers two fresh bug reviews of the component work.
