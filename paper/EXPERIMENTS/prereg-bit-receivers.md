# Two calls to the receiver: can a different proof help?

Base `98e21b2`. The [delivery study](results-bit-delivery.md) left six cases where the old proof failed and both model returns were right. Each came from changing the target of the first call. Treat the result as **another program**, offered by a new producer, Dave. He wants to supply the same outward service: echo one bit. He makes no claim to have followed Bob’s original plan.

## What stays fixed

Use the saved objects and proofs of the delivery study. Keep the originals and all the previous controls. Reproduce the changes of one relocation index in private copies and compare the resulting objects with the earlier controls. Neither compile the caller again nor seek another proof for Bob’s original programs. Make no change to a contract, symbol, instruction, call target or placement in a redirected object once selected. Neither the recipient nor the producer will run automatic proof search in this study.

The six cases come from three pairs on each architecture: 00, 02 and 22. The first digit identifies the sender and the second the receiver. Both calls now go to the receiver. We know the results on the two test inputs. We do not yet know if the programs satisfy the whole contract or whether there is a proof in the existing file format.

## Predictions

1. **A smaller promise.** A caller could ask for the identity on 0 and 1, with zero stack space below the callee’s entry pointer and the argument kept out of the trace. Prove in Lean that a verified receiver 0 or 2 supplies this service, including the call and trace obligations. Try the other receivers and account for any failure on a legal entry. State the conditions needed for the converse. This is a mathematical implication about services, not a new contract identity or a rule for matching different hashes.
2. **A common argument.** Try to give the new caller one proof per architecture under just this smaller promise. Close it with the preceding implication. The unused sender should contribute no premise about its result. The common argument may establish correctness even if it is not an ordinary complete file proof.
3. **Full evidence.** Keep the delivered object and both original supplier proof sections and contracts. Change only the caller’s deductions for Dave’s new binding. Try to write the arithmetic argument directly, using the same plan on both targets. Inspect actual verification questions if needed. Count the proof steps, splits and bytes. Check every successful certificate with both ordinary verifiers and an independent expectation of the echo contract. Compare with the smaller promise and cross the caller sections between the new programs. Report any limits rather than relaxing an obligation.
4. **The scope of a yes.** For each successful case establish the service and the existence of evidence in exactly the linked world of the control. Separately prove that no change to a proof can restore the original two distinct calls. Retain the other 30 changes of binding with contrary returns as negative controls. Distinguish failing a supplied proof, failing the outward contract and failing to follow a given call plan.

Use the ordinary audit installation for receipt. Keep proof caching off. Check file identity, both processor models, isolated changes to assumptions and evidence, and agreement across hosts. No execution of control objects on hardware, timing claim, production change, new syntax or live model trial.
