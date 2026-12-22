# One trace per program, not per proof

The two AArch64 reducers have the same contract and can use the **same certificate**. Their sequences of instruction addresses are identical, even though some instructions differ. They touch each memory address the same number of times. Yet their traces differ.

Here is the first difference. We have just entered `pack_limbs` for the first time. A pair `(address, 0)` records an instruction fetch. A positive second number is the size of a memory access in bytes.

```text
Event    Pack the folded value first    Pack the original first
  73               (8192, 0)                 (8192, 0)
  74               (1936, 8)                  (512, 8)
  75               (8196, 0)                 (8196, 0)
  76               (1944, 8)                  (520, 8)
```

One program reads the temporary buffer on the stack. The other reads the caller’s input. A histogram would miss the difference. **For each program separately**, at the [fixed addresses](results-reduction-entry.md), every permitted input gives the same complete ordered trace. This includes inputs that give different answers.

## How one execution speaks for the rest

[The Lean argument](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ReductionMeaning.lean) separates three claims.

1. **A run exists.** `Reduction.returns` takes a `RunsPlain` derivation and constructs evidence of an `EndsP` execution. At a call, a return from the helper supplies a state for the continuation. The proof needs no instruction limit. Combined with the entry construction, this gives at least one call for every allowed pair of numbers and at least one return from every such entry.
2. **All runs agree on the trace.** `Reduction.uniform` applies `verify_all_trace` to the same decoded job and program as the numerical theorem. The code, input and output addresses, stack pointer, return address, data addresses and initial trace are fixed. The input bytes, scratch registers and flags need not match. The contract’s `trace nothing` policy makes this sufficient for entry agreement. Every plain run to return gives the common trace, meets the original postcondition and stores the remainder modulo `2^255 − 19` in the 32 output bytes.
3. **We can give the trace.** `Reduction.sample` follows the model’s own instruction and call rules. Its success value carries the final state and a proof that this execution reaches it. `Reduction.witness` says that a successful sample on two zero inputs gives the trace for the entire domain. The observer’s choice of zero for the machine’s free choices does not restrict the theorem to runs making those choices.

The first two proofs do not need the observer to succeed. In the third, the sample supplies the event list. The reason it works for all inputs is the second proof, which needs acceptance of the complete job, the entry test and the trace policy.

## What the model recorded

The counts apply to each order, both [input domains](results-sixth-word.md) and each accepted helper promise. There are two calls to the packing helper. The static instruction count includes its body once; the fetch count includes it twice. Each memory event here covers eight bytes.

| Target | Instructions | Fetches | Memory events | Total events | Positions changed by exchanging the calls |
|---|---:|---:|---:|---:|---:|
| x86-64 | 113 | 141 | 59 | 200 | 27 |
| AArch64 | 120 | 153 | 50 | 203 | 24 |

On each target the memory addresses differed at 24 positions. On x86-64 three fetch addresses differed too. Counting from one, event 72 fetched the first packing call at 12360 in the original order and 12359 in the exchanged order. The first different memory access was event 75, at 1904 and 512 respectively. On each target, changing the helper promise or export domain while keeping the instructions fixed left the whole trace intact.

One further observation, made after the comparison: each trace contains 13 accesses to the input. None touches its sixth word. That observation does not entitle a caller to supply a 40-byte buffer. Both contracts still ask for 48 bytes.

## Controls and scope

* Both ordinary verifiers checked all twelve accepted object and certificate pairs. We compared the event lists themselves. The model ran on `(0, 0)`, `(1, 0)`, zero again, the modulus with sixth word zero, and the largest pair in each domain. The final three samples chose `2^64 − 1` for each free choice. The answers were 0, 1, 0, 0 and 18, matching independent integer arithmetic.
* With an allowance of 512 fetches the observer succeeded. On zero it succeeded again with exactly the measured count, but not with one fewer. Making returns cost no fetch broke the accounting on both architectures. Exchanging just two memory events in one sample preserved their counts but failed the comparison.
* We let the trace depend on the input bytes in twelve **statement copies only**. Both verifiers still accepted the proofs, the input domains were the same and the samples still matched. But the weaker contract no longer gives this argument. `Reduction.agreement_requires_input` shows that its agreement premise requires equal limbs. Inputs representing zero and one cannot satisfy that premise together.

Run the [same build](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/sixth_word.py) as in the [sixth-word study](results-sixth-word.md). `events.json` contains the four ordered sequences. The [registration](prereg-reduction-trace.md) concerns the plain machine model only. Bob still relies on the readers, tool execution and output transcription for the application to particular files. This is neither a timing result nor a claim about everything a physical processor might reveal. No production model or verifier changed.
