# From five words to a remainder

Base `92bfd69`. The [two-entry study](results-two-entries.md) proved a 40-byte contract. The [numerical argument](results-reduction-bytes.md) used a 48-byte input. Can **one proof**, with the exact extent as a parameter, connect both interfaces to the same number in final memory?

## Fixed inputs

Use all eight two-entry jobs: both packing orders, both layouts and both targets. The expected ID is `7lesukzigwpzbdqbpkswykwa2a2sapv5twyz7ldkny4p57ohmlsa`. Pin the jobs together by the SHA-256 digest `ef12fd3b2a71426a1b824a500b6c9571b9953f05411c212790a328d3589c6683`. Sort by directory name, for example `original-separate/arm64`. Each line is that name, the object’s BLAKE3 in lower-case base 32 and the lower-case hexadecimal SHA-256 digests of `red.proof`, `red.statement` and `red.raw`, in that order. Separate fields by one space and end every line with LF. Reconstruct the last two files from the object and certificate and compare them exactly.

Repeat complete audits with both ordinary verifiers, expected C ABI, coverage, stack and trace checks, no cache or proof discovery. Two layouts can give identical decoded statements; count jobs and distinct statements separately.

## Formal test

Keep the assumptions of `verify_all_sound`, including `Linked`, `Loaded`, clearance and the actual precondition. Retain the original permissions and postcondition. Prove that, for the selected export, the 32-byte load at the original output address on return equals

```text
(y0 + B (y1 + B (y2 + B (y3 + B y4)))) % (2^255 - 19),    B = 2^51.
```

Take each `yi` from the entry memory by an eight-byte little-endian load at offset `8*i` from the original input address. Check the resolved definitions and all five field bounds. Establish that each specification read fits the **actual** argument. No access to or assumption about a sixth word in the short proof. The width test must compare the contract to the requested width, not just check that it gives enough space.

* Predict applicability at 40 and failure at 48 on every new job. Test a helper and an absent name. On copies of the decoded statement vary definition order, a limb offset, a field bound, the serializer, the output clause and the input extent. Only reordering should preserve the whole application among those changes. These are tests of the implication’s premises, not object verdicts.
* Keep the earlier 48-byte controls, including the failing 56-byte substitution. Test the converse width mismatch. Replay the earlier numerical and trace studies. Challenge the proof with isolated changes that lose the last byte or transpose two reads. Check the axioms. Do not change production theorems, the model or the verifier.

## Hardware test

Only after the formal comparison and fresh audits of the pinned builds, run all eight objects on matching hardware. Use the [128 integers](prereg-reduction-component.md) once per object, an actual five-word input array and the four-word integer remainder oracle. Check the whole input and both words flanking the output. Predict agreement throughout. Check that the earlier six-word tests still cover all their cases. Report any failure rather than changing the evidence.

This study does not construct entries or place the two names at one address in the model. A physical test is neither a proof of a link nor a timing measurement. No change to the enrolled task.
