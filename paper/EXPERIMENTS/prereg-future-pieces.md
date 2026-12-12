# Can the supplier bring a table the caller never saw?

Base `ef1054f`. The [helper experiment](results-helper-boundary.md) let the supplier choose its own functions and mathematical definitions. The [composition theorem](results-selected.md) still takes the **same list of read-only pieces** on both sides. Bob proved his caller with an empty list. If Dave supplies a constant in memory, can Carol use the proof Bob already finished?

Test two very different assertions. Predict **yes** to the first and **no** to the second.

1. Bob can prove his calls for every later choice of pieces, subject to the ordinary conditions for loading the program, separating its bytes from writes and supplying the imported entry.
2. Carol can use a supplier that reads its own table as though the delivered program had no such data, with exactly the old permissions and entry conditions.

## Before writing the supplier

Keep the six [caller files](results-contract-first.md) pinned at `2ecf8d0`. No new proof search for the caller. Try to prove in Lean that changing the pieces cannot change `verdictFrom` for a list of clients in which no function selects a piece. The only apparent observation of the list in the verifier is `Ctx.data`. Aim for arbitrary clients and evidence, not a test at a few table lengths. If a proof needs a restriction, report it. Do not alter the verifier to obtain the theorem.

Use the result with `Selected.close` in one program world. Keep the existing postcondition and both trace obligations. Establish when a legal entry **exists** for the scalar caller, with stack top 2,048, return address 3,072 and code starting at 4,096. Predict that exact loading requires the alignments and bounds of `Loaded`, valid byte values and agreement wherever pieces overlap. Test conflicting and agreeing overlaps. Distinguish the model’s separation from the physical arrangement of code and data. Preserve the exact input domain `0 ≤ x < 2^62`, existence of executions, the result `4 × x` and one ordered trace per fixed placement. A vacuous guarantee earns no credit.

Publish the caller-side result before making the table supplier.

## At delivery

Use the original doubling commission and two calls. Test `x + k × x` with `k = 1` from an immediate on x86-64 and AArch64. For x86-64 also build a small foreign object fixture with the existing instruction-table encoder. Use `lea_data` and a scalar load of the first of two 64-bit words. The second word is 2. No external assembly file or new Ode source form. The AArch64 table has no corresponding file-address row. Do not report a data load there.

* Audit each supplier and each composition with both ordinary verifiers, cache off. Bind actual decoded code, proofs, declarations, relocation targets and data bytes. Check Bob’s proof sections byte for byte. Distinguish the separate semantic proof from the complete object verdict.
* Move the table from 8,192 to 12,288. Expect the answer to stay fixed and exactly two table accesses in the caller trace to move. Change only the second word. Predict identical code, proof steps and behavior, but a different loading obligation. Check the address used, not just the presence of a data section.
* Change the selected word to zero and, separately, select the second word by changing the relocation. Expect the composed results 1 and 9 respectively on input 1. Seek legal executions in the machine model; a failed proof does not imply a wrong result. Test what happens when Carol keeps the code but drops the data requirement entirely. Check read permission separately from the arithmetic answer.
* Run only positive deliveries on matching processors, including 0 and `2^62 − 1`. Keep the earlier shift as a control. Report refusals and any discrepancy between engines. No speed claim, linker theorem, new syntax, verification rule, or live model trial.
