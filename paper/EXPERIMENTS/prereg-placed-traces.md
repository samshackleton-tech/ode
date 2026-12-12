# Does a certificate determine the trace?

Base `fd50a7b`. We have [eight complete jobs](prereg-five-words.md) and [sixteen observations](results-next-byte.md) on input one. Two questions remain. Can the trace of one returning execution stand for every input at fixed addresses? And do identical decoded statements and proof records have identical traces?

## One placement at a time

Keep the actual [positions of the code](results-one-program.md). Use input address 512, each permitted output address in the entry construction, and its stack and return convention. Keep data addresses fixed and start with an empty trace. Do not require identical input bytes, other memory, scratch registers, flags or choices made by the machine.

Try to prove in Lean that for each job and each such placement there is a returning execution and a single ordered trace for all permitted entries there. Use the existing `verify_all_trace` and the numerical and domain results. Connect the trace of a successful observation on input one to that universal claim. A limit used by the observer must not be a premise for termination. Check the axioms. Keep both ordinary verifiers, the pinned jobs, exact extents, coverage and earlier controls. No discovery of replacement proofs.

* Repeat the sixteen observations at output addresses 1024 and 552. Require the earlier lists exactly. Their SHA-256 is `c57b29b181517fe69d86b0db229ccb677563266a367df1678cc7faab7b0992a6` for Python `json.dumps` of the directory keys in the order of the job manifest, each value the two lists in that output order, followed by LF. Use the existing 512-fetch allowance. Also observe zero, the modulus and the largest input, varying the machine choices. Check the numerical answers separately.
* Allow the input to show in the trace in a copy of each decoded statement. Predict that both verifiers accept the original records, the domain construction remains valid, but the trace argument loses a premise. Prove what agreement then requires of the inputs. Challenge the address, policy and sample connections in isolated copies. Keep these tests separate from object verdicts.

## Change only the code layout

For each order on each architecture compare separate versus shared packing bodies. Keep input and output addresses fixed. Check identity of the complete certificate and decoded statement. Predict equal ordered memory events but **different instruction addresses**. The fold and first pack retain their positions. The second pack and export move together. From the instruction counts and actual offsets, predict 78 changed fetch positions by 128 bytes on x86-64, 79 by 144 bytes on AArch64. Require every event to agree after accounting for exactly these moves. Check that the comparison notices a change in order even when event counts still agree.

This compares applications of the existing model. No physical timing claim, new rule, language change or live trial.
