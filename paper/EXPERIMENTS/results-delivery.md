# Two suppliers, one caller proof

Can Bob finish a client before its supplier exists? Can Carol later verify the composition without either producer’s source, compiler or prover? **Yes for these two scalar contracts, on both architectures.** The import and assembly steps are experimental. The final audit uses the ordinary command and both ordinary verifiers.

## What each party saw

1. [The commissions](prereg-contract-first.md) fixed the mathematical results, domains and stack bounds. Bob’s [caller](results-contract-first.md) uses two real calls via the C ABI. Commit `2ecf8d0` published its reproduction and six file digests before work on either supplier began.
2. Separate builds implemented the first commission as `x + x` and `x << 1`. Each received its own source and the same doubling contract, not Bob’s source or proof. Both found the requested ID independently. The sum needs two arithmetic deductions. The shift needs only its `for` header.
3. [The assembler](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/compose_pair.py) received two object/proof pairs, the expected IDs and the target. It had no statement, source or search record from either author. It bound the supplier locally, put its contract in the helper block, and copied both proof sections byte for byte. It audited the result. [These file digests](prereg-delivery-checks.md) match the first trials, before the delivery fixes in `c7b60a8`.
4. Carol received just the final pair and independent expectations. Each CLI invocation used a fresh isolated Python interpreter. The installation contained the [audit inventory](../make_facts.py): 15 Python files, two instruction tables and two verifier binaries. It contained neither `odec` nor `prove.py`, `odeprove`, the lowering passes or the assembly driver. The remaining Python files include shared parsing, type and decoding code. This is process and file separation, not an operating-system confinement claim.

## Why substitution works

Cut an ordered list of functions into two lists, `P` followed by `C`. The verifier can check `P`, retain only the list of names and contracts it established, then check `C` given that list. [Substitution.cut](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/Substitution.lean) proves that these two verdicts succeed **if and only if** the verdict for the concatenated list succeeds. It also works after any prior list of premises.

`substitute` replaces all of `P` with a separately proved list giving exactly the same named contracts in the same order. Neither the instructions nor the proof items of the suppliers have to agree. Both sides must use the same mathematical definitions and read-only data. Those lists are empty here. This is equality of interfaces, not a test of mathematical equivalence or permission to mix operations from two abstract implementations.

`deliver` uses the separate verdicts, equality of the interface and exact agreement of the decoded functions in the delivery. Given `Linked`, it derives the whole verdict, `Meets` for each program, and equality of traces for two runs of that program under `traceAgree`. It does not equate the traces of different implementations. The four theorems use only the three standard axioms.

For each target, the replay evaluates the caller condition once, before reading either supplier. It then checks each supplier and compares every field of both decoded functions in its delivery, including instructions, bindings, contracts, proof items and features. To report closure it must furnish the whole verdict by the theorem. Separately, Carol always verifies the complete pair afresh. No producer’s claim substitutes for her verification.

## What changed in the objects

These are byte counts except for the instruction column. Code includes alignment padding. The proof count includes the helper block.

| Target | Supplier | Supplier code | Supplier proof | Instructions | Code | Object | Proof |
|---|---|---:|---:|---:|---:|---:|---:|
| x86-64 | Sum | 7 | 210 | 12 | 39 | 1,024 | 1,176 |
| x86-64 | Shift | 7 | 61 | 12 | 39 | 1,024 | 1,027 |
| AArch64 | Sum | 8 | 154 | 13 | 56 | 1,040 | 1,490 |
| AArch64 | Shift | 8 | 61 | 13 | 56 | 1,040 | 1,397 |

The caller stays at section offset zero. Its 31 or 44 bytes, including relocation placeholders, match the freeze. One NOP of one or four bytes brings the supplier to offset 32 or 48. The model uses these offsets relative to 4,096. The supplier moves from a separate export to local symbol 1. The caller becomes global symbol 2. Both relocations change their symbol index from 2 to 1, retaining their offsets, types, addends and target name. The caller’s embedded contract stays in the object. `sections.json` records every input and output section as name, file offset, size, alignment, link and info. There is no read-only data section.

## What the controls distinguish

Of 60 CLI trials per host, all eight positive pairs were `shown`. Eight omissions stopped at argument parsing and eight ID or helper mismatches stopped in the front end. Both engines stopped the other 36 at the expected function. These included damaged or missing sections, swapping supplier proofs, changing the helper promise, returning `x` under the doubling contract, and redirecting either call back to the caller without changing any instruction byte. The wrong implementation gives 1 rather than 2 at input 1; refusal of a certificate alone would not establish that.

In other trials, each of 24 changes to the decoded inputs stopped the reuse test: change the caller’s stack bound, a row, the supplier code or proof, an instruction offset or the definition list. Deriving equality automatically for recursive instruction expressions failed; the fixture decides it by mutual structural recursion on expressions and their argument lists. Six separate theorem edits broke the intended proofs.

On Linux x86-64 and Apple M6 the two builds agreed on all 33 output files. The native test first checks the pinned pair and repeats the dual audit. It then exercises 184 distinct arguments around powers of two, including 0 and `2^62 − 1`. Both suppliers passed every case on both processors: 736 calls to the exported routine. Those are tests of the linked or loaded code, not a proof about the linker, loader or hardware.

## Reproduction

Build `odeverify`, `odeprove`, `odespec`, `SoundTop` and the Rust release verifier. From the root, use fresh directories and the [delivery driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/delivery.py):

```sh
export ODE_PROOF_CACHE=0
python3 paper/EXPERIMENTS/contract_first.py callers
python3 paper/EXPERIMENTS/delivery.py build callers pairs
```

On Linux x86-64 run `python3 paper/EXPERIMENTS/delivery.py native pairs x86_64`. On an Apple silicon Mac run `python3 paper/EXPERIMENTS/delivery.py native pairs arm64`. A native run requires the matching processor; it never counts a skip as a pass.
