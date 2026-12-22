# Can a cOder choose proof cases by name alone?

Base `0bfc58e`. In [four proof cases, no machine branch](results-proof-choice.md), the producer for `changed` needed the experimenter to tell it the arity of the comparison. It found the inputs in a linear row. Could the cOder instead supply just `a b`, in that order, and leave the rest to a short procedure? If the input bounds and the comparison already tell us enough, can we dispense with even those two names?

This is an offline experiment in proof construction. Names are arguments to a laboratory tool. They are not new Ode syntax, contract clauses, evidence or permission to branch on a value. The commit also registers fresh bug reviews of the preceding experiment.

## Inputs and procedure

Use the exact [three earlier sources](prereg-proof-choice.md), expected IDs and ordinary controls in [proof_choice.py](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/proof_choice.py) on x86-64 and AArch64. Freeze the object and decoded statement for each comparison. Require byte equality with the earlier objects. Disable the proof cache. Do not read a reference proof or a successful continuation to direct discovery. Use at most 100 incremental requests per directed attempt, including the last reply. Count any separate mapping and inspection passes separately.

Use the actual canonical glossary to find the **entry** name. Get its symbolic value from the entry environment of the decoded function, not a table of register numbers in the experiment. Limit the trial to number arguments explicitly bounded below 2. Require a unique binding. In particular, a formal of a mathematical definition is not an input to the machine function just because their names match.

Keep the existing return proof rule, ordinary locally justified arithmetic and the earlier three examples' simple return driver. Try these policies with the same driver:

1. No case divisions. Predict that `changed` still stops at the equality comparison.
2. An ordered list of names: `a b` for `changed`, `c` for `adjust`, `c d` for `either`. When a return comparison cannot be decided, take the first named bit in its difference that is not already fixed in this case. Divide **only** on that bit, zero versus positive, and follow the next question. Do not try another order if the attempt stops. Reverse the supplied lists as separate trials. Predict complete proofs, three divisions for `changed` in either order, one for `adjust`, one per return for `either` rather than dividing on both bits at both sites.
3. Infer the list: all eligible entry bits in declaration order. Predict the same choices as the forward list. A tie is evidence against requiring a new construct on these examples.

Check every complete file with both ordinary verifiers on the actual object against the expected ID. Replay the completed proof to confirm the locations and rows of the divisions. Compare evidence bytes, instructions, request counts and decisions. Repeat the ordinary automatic control with normal budgets. These counts are not timings.

## Controls

* Rename the two machine arguments of `changed` to `left` and `right` throughout the implementation and its postcondition, leaving `different(a, b)` alone. Also interchange the spellings `a` and `b` in the machine part only, preserving positional meaning. Predict identical objects and statements. The corresponding renamed list should reproduce the same proof. With the interchanged spellings, the literal list `a b` should instead reproduce the reversed proof.
* Stop on an absent name, a repeated name, a name belonging only to a mathematical definition, or a number without the bit bound. Omit either bit of `changed`: expect the procedure to report the comparison it cannot settle. An incomplete proof is not a counterexample.
* Use the earlier evidence mutations, including deletion of a case and substitution of a wrong column. Require both verifiers to reject them. In particular, the name lookup itself establishes no machine fact. No production code change, live cOder trial or new proof rule.
