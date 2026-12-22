# Can a client transfer a live session using only the agreement?

Base `5981abd`. The [mathematical transfer](results-transfer.md) needs one answer, not the log or the layout. The [machine study](results-session-delivery.md) proved correct use of one selection of operations from the start. Can the two results meet without adding a representation premise to the machine client?

## The client first

Keep the [frozen session](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionClient.lean), the two cells, exclusive access and the same machine obligations. Permit a finite plan to switch services any number of times, including before input, twice in succession, back to an earlier service or to itself. Allow later input and choice of service to depend on earlier answers. No other writer intervenes.

On a switch, query the old live cell. Start the new service on the first cell, then feed it the **actual byte returned** by that query. This makes the second cell live. The external caller must preserve that byte across the start call and supply it as a zero-extended argument. Count this extra holding requirement. Do not assume the result register keeps its value. Do not silently substitute the mathematical checksum for the register result in the feed.

Predict that `Agreement` for each service suffices for the functional proof. Try splitting the plan at each switch; the outgoing segment ends with a query, and the next starts with a feed. Use actual successive return states. The client proof may not use `Joint`, `Implements`, supplier equations, representation witnesses or the knowledge that storage encodes a byte by a bijection. Require one machine profile and one common world for the deployment. Retain the existing per-operation trace conditions. Distinguish these from a claim about client decisions or the trace of an adaptive plan.

Publish this theorem and a native test driver with their digests before assembling the new images. The suppliers already exist. The driver is a test of dispatch and on-processor behavior, not a proof of C compilation or loading.

## Bind existing code, not new code

Use just the twelve pinned object/proof pairs from `2889d7c`, with the independently chosen contracts from `3ed619c`. No proof search, source rebuild or replacement certificate. Require fresh ordinary audits by both verifiers and use the actual decoded functions in the common world. Give both services the same feed entry. There are two implementations of feed with the same name; select one per world rather than binding that name twice.

In order, place start A, start B, feed, query A and query B in five 128-byte slots relative to model origin 4,096. Test both orders of the services with both feed choices on x86-64 and AArch64. Account for every selected instruction and call entry. A proof for either former three-entry world alone is not the requested proof.

Test lost or wrong payload, wrong live cell, wrong binding, failure to share a world and missing evidence. Require causal failures or explicit counterexamples. Inspect axiom reports. From the frozen native driver, test the two directions, every pair of input bytes, both live-cell positions, adjacent and adaptive moves, repeated queries, canaries and preservation of the source. Record the added calls per switch. Use matching processors, the proof cache off and no timing claims.

This is an offline experiment. No new verifier rule, ABI, deployment format, syntax or contract identifier. If the client cannot finish from those premises, report the first obstacle rather than assuming a stronger service.
