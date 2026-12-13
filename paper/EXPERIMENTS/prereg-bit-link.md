# Two suppliers, one bit and a caller written first

Base `2362919`. Put the [sixteen combinations](results-partners.md) into actual calls. The mathematical test permits a relation at each position. The machine tools describe a scalar result by an exact expression. Choose four particular functions at each position before writing any implementations. Ask whether Bob can finish the caller proofs for all compatible choices, and whether Carol can later verify the exact code, binding and evidence without contacting any producer.

## Commissions

The caller accepts `0 ≤ x < 2`. It passes `x` to a sender, passes the answer `m` to a receiver, and returns the receiver’s answer. It must return `x`. Reserve a 16-byte stack frame. The sender accepts `0 ≤ x < 2`; the receiver accepts `0 ≤ m < 4`. Each may use zero stack bytes below its own entry pointer. Use `u64` arguments with those refinements and full `u64` results, C calling conventions on x86-64 and AArch64, no effects on buffers, no mathematical definitions, no read-only pieces, and keep the input out of the instruction and address trace.

Read `m` as two bits, the original bit followed by a tag. In each row the set gives the input bits on which the sender sets the tag, or the original bits for which the receiver understands a set tag. The receiver must always understand a clear tag. The two expression columns are **independent** choices. Right shifts divide nonnegative integers by powers of two, rounding down.

| Choice | Set | Sender result | Receiver result |
|---|---|---|---|
| 0 | Empty | `x + x` | `((m + 1) >> 1) % 2` |
| 1 | {0} | `x + 1` | `((3 * m) >> 2) % 2` |
| 2 | {1} | `3 * x` | `(m + 3) >> 2` |
| 3 | {0, 1} | `x + x + 1` | `m >> 1` |

For the sender’s set `S` and receiver’s set `T`, predict that the composition is correct exactly when `S ⊆ T`: nine pairs work and seven do not. Each failing pair should give the wrong answer precisely on `S` minus `T`. Check this against the decoded mathematical contracts, not just the spellings above. The functions are particular selections from the prior agreements. They do not introduce an identity for a set of alternatives.

## Freeze before supply

1. Prepare all nine canonical contract texts and identifiers, the caller source with two explicit imports, and the open objects and decoded jobs for all sixteen choices on both targets. Use the laboratory import mapping of the [contract-first study](results-contract-first.md), extended to two names. No supplier source, object, stand-in body, compiler observation, proof or inferred register behavior. Expect one caller instruction sequence per architecture. Account for every difference in the files, including import names.
2. For each mathematically compatible case try to prove the caller under just its two chosen commissions. Use the existing conditional verdict and soundness theorems. A proof split on the original bit at return is permitted; it must not insert an instruction. Count which decisions can be shared. For incompatible cases require a mathematical witness and try crossing a good caller proof into the wrong pair. An ordinary complete audit must not accept an open caller.
3. Publish the caller results and freeze the evidence **before** writing either set of suppliers. Do not replace a missing proof with a test. If a tool cannot represent or establish a needed fact, identify it before drawing conclusions.

## Delivery

Build each supplier separately from its own commission, without the caller files. Check the actual objects and original proofs with both ordinary verifiers and independent IDs. Bind both calls in each delivery. Check the symbols, offsets, padding, relocations, contracts and proof records. Keep the caller’s original instructions and proof sections. For each positive pair seek a semantic proof from the separate verdicts and the frozen caller, with legal entries for both inputs, the return, and a common trace at the chosen placement. Separately check the complete object and proof with the isolated audit tools. No new proof search for the caller or at receipt.

For each negative pair seek a contrary return in the machine model from a legal input. Refusal of the offered proof alone does not establish a wrong result. Test missing and altered evidence, wrong expectations and changed bindings. Run only positive compositions on matching processors and cover the whole two-element input domain. Keep model execution, native tests, file interpretation and physical loading distinct.

Keep proof caching off. No new syntax, verifier rule, production import path, machine semantics, timing claim or live model trial.
