# One client, two ways to store zero

Start a checksum and ask for its value. No bytes have arrived. The answer must be zero.

Start with the routine that stores zero and ask with the routine that reads the complement. The answer is 255. **Both routines meet the exact contracts commissioned for them.** What fails is the agreement between them. Giving the pair a correct update routine cannot repair the first answer.

We proved this for the decoded programs, not by observing a failure of proof search. We also proved the positive result: the same [frozen client](results-session-client.md) works with either complete implementation, for every finite plan of updates and queries. A plan can choose its next input from the last answer. No change to the machine verifiers was necessary. The joint proof is additional evidence, outside the ordinary object audit.

## Which combinations work?

[The registration](prereg-machine-session.md) calls for two one-byte cells. An update reads the live cell and writes the next state into the other cell. Then the cells trade roles. A query has no permission to write. The client reserves two physical bytes for one logical byte.

The model puts those cells at 1,024 and 1,025. The environment supplies register values that fit in 64 bits, a byte argument extended with zeros, a stack top of 2,048 and a return address of 3,072. The x86-64 return slot occupies addresses 2,040 through 2,047. We prepare the slot on both targets to use the same starting memory; Arm returns via its link register and has no permission to read the slot. No operation needs stack below its entry pointer.

Here are the choices of start and query. Each cell gives the result with **either** of the two update programs, on both architectures.

| Start writes | Query returns the byte | Query returns its complement |
|---|---|---|
| 0 | All plans correct | First answer 255 |
| 255 | First answer 255 | All plans correct |

The two updates compute `old ^ b` and `b ^ old`. They have different instructions and the same contract. Complementing the stored checksum commutes with XOR by the next input. Thus we can use either update with either matching pair of endpoints. This is a particular proof about the assembled collection, not a rule for freely exchanging pieces of different collections.

## What the proof connects

1. Commit `3ed619c` froze the [client theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionClient.lean), five concrete contract IDs and both native test drivers before any of these machine suppliers were written. The caller theorem mentions no encoding. Its `Joint` premise uses the same relation at every call.
2. [The experiment](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_delivery.py) builds a separate single-export object and proof for each operation. The recipient reconstructs statements from the pairs, not the supplier source. It checks the ID, symbol, target, ABI, instruction coverage, size, absence of relocations and exact offsets. The two ordinary verifiers must each return `shown` for every leaf against its own contract.
3. [The joint proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/SessionDelivery.lean) reads each statement and its actual proof with `Reader`. `from_jobs` requires the whole decoded contract for each role, distinct names and successful machine verdicts. It places those very instructions at 4,096, 4,352 and 4,608 in one model world. It establishes `Linked` for each leaf in that world and applies `verify_all_sound` and `verify_all_trace` there. It does not assume that independent name lookups refer to compatible storage.
4. `Verified.call` proves the entry is legal and keeps the original permissions, `RunsPlain` and postcondition. Every return restores control and stack, preserves every byte outside the destination and leaves the next entry possible. `started` and `updated` recover the byte in actual final memory. `queried` recovers the result in register zero. The return slot on x86-64 lies outside both cells. The environment sets up the argument registers and transfers control on each call.
5. `complete` applies the frozen client using the [history law](results-xor-client.md). Fixed operation, placement, cell roles, data bases and prior trace give equal instruction and address traces even when the input and stored bytes differ. This is per call. Two clients may choose different later calls. Two different implementations need not have the same trace.

`classify` covers all the choices in the table. For opposite endpoints `incompatible` derives a contradiction from the promised first answer at a legal entry. `wrong` also proves that both calls run and the query returns 255. With matching endpoints `interference` changes just the live byte between the calls to the other encoding of zero. The next entry is still legal and the answer is again 255. An exclusive session rules out this second writer. The object audits cannot enforce exclusivity between calls.

## What the recipient needed

The numbers below sum the three individual functions for each valid choice. Code excludes padding between entries in the test image. Objects include contracts. Each proof is a 61-byte `for` header with no further deductions.

| Start, update, query | x86-64 instructions / code bytes | AArch64 instructions / code bytes | Object bytes per target | Proof bytes per target |
|---|---:|---:|---:|---:|
| Clear, old first, read | 9 / 26 | 9 / 36 | 2,312 | 183 |
| Clear, input first, read | 10 / 29 | 9 / 36 | 2,312 | 183 |
| Set, old first, invert | 10 / 32 | 11 / 44 | 2,336 | 183 |
| Set, input first, invert | 11 / 35 | 11 / 44 | 2,336 | 183 |

The 183 bytes do **not** prove a session by themselves. The recipient must also choose the agreement, identify the three roles and check an argument connecting their contracts to that agreement. Here the client is 172 lines of Lean. At `2889d7c` the common supplier proof and replay took another 454 lines (21,451 bytes), shared across all choices and both targets. They use `XorClient` and the existing reader and soundness proofs. `WordMeaning` supplies a decision procedure for contract equality and a proof that a return state exists. All 19 axiom reports for the new file use only standard axioms. No additional proof record per triple was needed with this particular argument installed.

The abstract agreement has no new file format or hash in this study. The machine-level IDs of start and query **differ** between encodings. The party checking the evidence sees the concrete equations. A client of the agreement may rely on the mathematical result, not on those equations. No general method for deriving such an argument from arbitrary contracts follows.

## Controls and hardware

- On each host, 12 positive and 42 negative isolated CLI trials gave the expected results. There were 12 omitted proofs, 12 wrong IDs, 12 empty proofs and six wrong implementations with the right contract and original proof. Neither compiler nor prover was in the CLI installation. The wider lab harness requires the repository and Lean.
- We also changed 12 inputs to the Lean replay on each target. All 24 stopped. Both raw verifiers still accepted 18 of the changed individual jobs, including a smaller input domain, a larger output region and a weaker trace promise. These were changes to decoded inputs, not successful object audits. The first tally for a swapped start inspected the feed instead. We compared files and repeated the raw checks on the actual changed role in every case.
- Ten theorem edits broke the intended proofs. Allowing the input byte to show in the trace, for example, left a demand that the two arbitrary input bytes be equal. Crossing architectures stopped all 12 recipient tests despite identical contract IDs. Changing one byte at each of the three entry offsets stopped the x86-64 test before dispatch.
- Linux x86-64 and Apple M6 builds agreed byte for byte on all 49 output files. Before execution the Python harness repeats the dual audits and the joint replay on fresh copies, checks the digests and compares every instruction byte at its test offset. Only the four valid assemblies per architecture ran. The two frozen drivers completed 528,392 sessions, 1,069,056 feeds and 1,333,264 queries in total. They checked repeated answers, prefixes, adaptive inputs, both cell roles, the source byte and surrounding canaries.

The hardware results are tests, not a theorem about the C compiler, loader or processor. The Lean theorem starts from decoded functions. Applying it to the files also relies on the readers, the ISA tables and the binding of bytes to those functions. The replay checks that binding in this experiment; it is not a formal proof of the front end. Replacing a whole service before starting says nothing about transferring a live session.

## Reproduction

Build the ordinary verifiers, producer tools and [client and driver](results-session-client.md#frozen-inputs) first. Record the SHA-256 of `DRIVER/trial` before building the suppliers. From the repository root:

```sh
export ODE_PROOF_CACHE=0
(cd proof-core && lake env lean -R ../paper/EXPERIMENTS \
    -o .lake/build/lib/lean/WordMeaning.olean ../paper/EXPERIMENTS/WordMeaning.lean)
python3 paper/EXPERIMENTS/session_delivery.py build OUT
python3 paper/EXPERIMENTS/session_delivery.py native OUT ARCH DRIVER SHA256
```

Use a fresh `OUT`, `x86_64` on Linux or `arm64` on Apple silicon, and the digest you recorded. The script pins the original pairs to reproduce this test. The substitution theorem does not pin implementations.
