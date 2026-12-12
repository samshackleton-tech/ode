# Can a machine verdict support the next call?

Base `59541fe`. The [checksum proof](results-xor.md) treats an update as a mathematical function. The [substitution proof](results-delivery.md) treats a supplier as a decoded program. Close the gap for a fresh, exclusive session without extending either verifier. This is an offline study, not a syntax or format proposal.

## Agreement before implementation

The mathematical checksum starts at zero. Feeding a byte changes it by bitwise XOR with the input. A query returns the current value and leaves the session alone. Allow any finite sequence of feeds and queries, including queries before input, adjacent queries and a later input chosen from an earlier answer. Use just one selection of the three operations for the session. No other writer acts on its storage between calls.

Use the standard C ABI on x86-64 and AArch64, with argument registers carrying full addresses or zero-extended byte values. The client reserves two distinct one-byte cells. One is live and one is the destination of the next update. Roles alternate after each update. This explicitly costs two bytes for one logical byte. It avoids assuming that the query may write or that a write-only output may read its former contents. It makes no request for an in-place operation.

The following table states the permissions and what the client must learn from the three calls. No call needs stack below its entry pointer. The return address slot on x86-64 is separate. Input bytes and state contents are kept out of the instruction and address trace of each individual operation.

| Operation | Machine arguments, in order | Effect |
|---|---|---|
| Start | Address of first cell, write | Establish zero |
| Feed | Address of next cell, write; address of live cell, read; byte | Establish the successor in the next cell |
| Query | Address of live cell, read | Return the checksum in the integer result register |

The test placements in the model use cells at 1,024 and 1,025, stack top 2,048 before any return slot, a return address of 3,072 and program bases at or above 4,096. Keep actual memory across calls. Model the environment setting up argument registers and control on entry. State any further restrictions. Prove that legal initial states exist and that the postconditions suffice for continued use.

## Order of work

1. Before writing these supplier bodies, publish a conditional Lean client, a native test driver and their digests. The client theorem should quantify over all finite call plans and suppliers. It must retain the execution permissions and postconditions, with an obligation about one common interpretation of storage. Neither the theorem nor the driver may select a concrete encoding.
2. Build direct and complemented suppliers in Ode. Use the existing single-export object format per operation and the ordinary C ABI, never a second implementation of the verifier. Check each pair against an independently chosen concrete contract, target, ABI and coverage with both verifiers. Separate the private implementation equations from the common mathematical agreement. Do not claim the machine contracts or their hashes are the same when they describe different byte equations.
3. Prove how the actual decoded verdicts establish the conditional premises. Check the complete contract shape and binding to each program. Include a good mixed implementation with joint evidence, a bad mixture of individually correct operations, a second writer, wrong binding and missing evidence. Seek an actual counterexample when possible. Record the first missing obligation if any part fails. Do not change the agreement or weaken a verifier to get a pass.
4. Test the verified operations from the frozen driver on both processors. Check prefixes, both cell placements, repeated queries, adaptive input, canaries and the byte the update may only read. Use the short histories as controls, not as a substitute for the arbitrary-length theorem. No trace equality between different implementations is required.

The native driver is a test, not a theorem about C compilation, physical loading or call dispatch. The machine proof must concern the modeled entries, bytes and legal transitions, not a fresh implementation of the ideal checksum. Count any extra evidence the recipient needs beyond the ordinary object audits. Keep the proof cache off.
