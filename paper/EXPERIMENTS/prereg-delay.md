# Can a delivery become a supplier?

Base `4d6f486`. Bob has a pair of [BLAKE3 chunk counters](results-count-delivery.md) for each processor. Each counter is itself a composition. A new caller wants to know how many more bytes would permit [exact restoration of a running hash](results-blake-handover.md). Can its author prove the caller from just the counter's outward promise, then supply evidence that Carol can verify on the resulting three-function object?

The counters already exist. This is a test of the inputs to compilation, proof and verification, not a claim that the author has never seen them.

## Two independently chosen promises

Import just this C operation on a full word. The number of chunks is at least one. The addition denotes a mathematical sum, not a wrapping instruction. Its identifier is `kevlcaqifccouqank7jshn44jgfddrdmaozpvpgem6rvlp7nhlhq`.

```ocl
contract (a0: u64) -> u64 {
    ensures result == (if a0 == 0 { 1 } else { a0 + 1023 >> 10 })
    stack(16)
}
```

Export the following C operation, identifier `rangl57qigd4xmifw25yjdx5z4ocao7x3vji2yb7r4dphtx2iujq`. It reports a distance, even when waiting that long would exceed the input limit. No memory arguments or extra definitions. Both operations keep the argument out of the instruction and address trace.

```ocl
contract (a0: u64) -> u64 {
    ensures result == (if a0 == 0 { 0 } else { if (a0 - 1) % 1024 < 64 { 0 } else { 1024 - (a0 - 1) % 1024 } })
    stack(32)
}
```

The result at zero is zero. At every other length the remainder gives the position of the last byte in its chunk, counting from zero. Use System V AMD64 and AAPCS64. The stack promise covers the entire chain below the new entry stack pointer.

## Caller

1. Prove that the expectation is [BlakeMove.delay](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeMove.lean) and connect it to [BlakeRestore.criterion](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/BlakeRestore.lean). At length `n` call the counter once. For its reply `q`, compute `base = (q − 1) × 1024`, `r = n − base`, `left = 1025 − r`. Choose zero if `r ≤ 64`, otherwise `left`. Prove word bounds on all the intermediates. Determine whether the exact count is necessary for this numerical plan if only the final answer and the validity of these arithmetic operations matter.
2. Use ordinary Ode 2.0 and the [laboratory signature mapping](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/contract_first.py). Give the builder only the new source, these two promises, the target and ordinary tools. No supplier objects, proofs, bodies, helper declarations, private helper names or assumed register values beyond the calling convention. Record any guidance needed. Require the ordinary full audit to stop on the missing body. Prove the conditional service on the decoded caller. Freeze both targets' source, contract, object, statement and caller evidence. Publish and report that result before bringing in a binary supplier.

## Delivery

1. Use the saved [counter deliveries](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/count_delivery.py) as units. The published digest of the [manifest](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/bit_client.py) of sixteen object and proof files is `1f462de10e42453dda0f61e5f377dfff844b71f5a3e04b661f5d24b73daadb52`. Use only the chunk pairs in the positive assemblies. Neither reconstruct a supplier from its components nor generate another proof for it. No further proof search for the caller. No proof discovery at receipt.
2. Check all code and padding, both call relocations, symbol scope, the selected contracts and the original raw proof sections. Recheck placements and complete functions. Require both ordinary verifiers on the actual assemblies against the selected delay identifier. Derive the service and the trace guarantee from the separate evidence. In addition, seek a theorem about the verifier's **decision** when additional helper promises are in scope. Distinguish a change of meaning at a call from a duplicate definition. Cover tail calls, the result pass and self-calls if making a general claim.
3. Check a legal start and the mathematical result on the full word domain. For each fixed delivery compare ordered traces across inputs. Exercise positive cases on matching processors, including the first and last two chunks, the sides of powers of two, the last achievable handover and the largest length. Try wrong identities, missing proof sections, changed internal and external call destinations, wrong stack caps and off-by-one arithmetic. A refusal alone does not establish a wrong answer. Keep all altered programs off hardware.

No change to grammar, production imports, instruction lowering, model, proof rules, verifier acceptance or BLAKE3-Servil. This is a laboratory experiment with proof caching off. No live model trial, timing result or claim that the hash itself has been proved at machine level.
