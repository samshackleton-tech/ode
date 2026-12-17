# Where does a proof row end?

A sender writes `k 0 0`. At revision `b368c20b`, one verifier saw a constant followed by one coefficient. The other dropped the coefficient before checking the row. The arithmetic agreed, but the readers could disagree about which proof step came next.

**Decision: reject that spelling.** Write `k 0` for the constant zero. The [proof record rules](../../proof-core/README.md#proof-records) cover both a fact before a call and the condition of a return split.

## Two different stops

Here is a complete proof for a function that just returns, with no result to compute. The row partitions the integers into two cases. Each must meet the same return obligations.

```text
for f
t split
k 0
```

In another control, `f` jumps to a previously proved function. Before the jump, `k` gives the verifier a fact **to prove** before it may use it. A constant zero needs no proof of arithmetic.

```text
for copy
for f
k 0
```

Use a one-byte data section for `f`. At entry the row may address 17 variables on x86-64 or 33 on AArch64: one per general register, then the data address. Replace the last line of each example only. The table reports the pair (Lean, Rust) **before the change**, with the same outcomes on both targets. “Yes” means the reader returned `shown`. “No” means it did not, without a crash. The ellipses stand for zero coefficients.

| Last line | At a return split | Before a tail call |
| --- | --- | --- |
| `k 0` | yes, yes | yes, yes |
| `k 0 0 1` | yes, yes | yes, yes |
| `k 0 1 0` | yes, yes | yes, yes |
| `k 0 0` | yes, yes | **no, yes** |
| `k 0 … 1` ending at the data address | yes, yes | yes, yes |
| `k 0 … 1` ending one place later | no, no | no, no |
| `k 0 … 0` with one coefficient too many | **no, yes** | **no, yes** |

**These were differences in acceptance, not evidence for a false mathematical conclusion.** At `symReturnSplit` and `symKnow`, Lean tests the length of the list it read. Rust's `max_var` counts through the last **nonzero** entry of its sparse row. Remembering the length alone would fix the last row of the table, but not `k 0 0` before a call. Lean's `plain` recognizes a constant by an empty coefficient list. With one zero coefficient, it looks for a matching inequality instead. Lacking one, it asks for arithmetic evidence; Rust proceeds as if it had read `k 0`. Exact membership in an arithmetic refutation also compares coefficient lists, not just their mathematical meaning.

At the same revision, both readers accepted `k 0xA`, but only Rust accepted `k 0XA`. In the `twice` fixture of [test_records.py](../../proof-core/test_records.py), changing a multiplier or the divisor in `s 0 2 1 1 1` to hexadecimal also passed only in Rust. Conversely, Lean accepted `0_2` for the multiplier 2 and Rust did not. Both differences occurred in the [executable tests](../../lang/test_b3stdin_exec.py) as well. Share the step reader between the library and executable paths in each implementation.

## Choices

**1. One width rule for full proof rows.** Require `k` to follow the width convention of `r` and executable proof rows. A constant has no coefficients. Otherwise keep every coefficient up to and including the last nonzero one. Reject a final zero coefficient by **value** before any conversion to sparse form. `k 0` and `k 0 0 1` remain valid. `k 0 0` and `k 0 1 0` are errors, including at a split. Check the variable scope at the actual use as before. Do not remove leading or internal zeros, which name positions. Share the rule within each reader. Do not change the coefficient lists used internally by the verifier's arithmetic.

**2. Preserve all spellings accepted by the Lean program.** Rust must remember the original width, distinguish an empty row from a row of zeros when establishing a fact, and preserve exact membership when that fact is cited. A fact whose last written coefficient is zero could be seen by a comparison up to zeros but not by an exact premise lookup. This adds bookkeeping, including for the facts in a split, to support a spelling the writer does not use.

**3. Strip trailing zeros in both readers.** Doing so before checking scope would admit the last row of the table. Doing so after the scope check requires carrying the width. Both variants can change whether an arithmetic item is required. Neither may turn an absent premise into an available one merely by rewriting supplied evidence. Do not make the audit repair the sender's proof.

For any choice, give row integers the spelling already used by `readInt`: decimal or lowercase `0x` followed by hexadecimal digits of either case, optionally preceded by `-`. Keep the integer width arbitrary. Use decimal digits only for all five fields of an `s` record. Positivity of the multipliers and divisor and validity of the local row numbers remain obligations of arithmetic. Check the ordinary and executable readers together. Review the other users of Rust's `parse_int` before removing its `0X` alternative; preserve every integer the statement writer produces. This is not a proposal to change source literals or contract serialization.

## Compatibility and tests

Choice 1 is the smallest candidate, but **it narrows acceptance**. Some hand-written or third-party proofs accepted by both readers would have to be reissued by their authors. A recipient should never translate such a file to obtain a verdict. There are no tracked `.proof` files here. In 99 proof-carrying objects for the reader examples, there were 53,041 `r` rows and 70 `k` rows, all 70 at splits in 12 objects. None ended in a zero coefficient. All 41,573 steps used decimal fields. This inventory covers neither outside authors nor ordinary `k` facts at calls, so test those directly. The [premise decision](arithmetic-premises.md) covered `r`, not `k`.

Test the table above in each verifier and the diagnostic and incremental paths. Include a positive row at the last variable, a zero and a nonzero coefficient beyond it, a missing child, a false fact, a constant with no coefficients, leading zeros, signed zero and hex zero. Test a valid arithmetic block and its mutations in a library and in the executable reader. Include LF, CRLF, end of input, an interrupted derivation and a step after a complete item. Check that the author writes the same rows for normal proofs and that the same delivered objects still replay. Distinguish a parse refusal from a failed mathematical obligation.

There is no new certificate operation, source production, contract field or verifier transition in choice 1. It changes input validation and its documentation. Count code in the readers separately from `Core.lean`. Keep every theorem statement and the arithmetic, case and trace semantics. Check the dependency lists and run the protected soundness tests. No speed conclusion follows from this change.

## Dual-Wirth Review

**Decision: use choice 1.** Two reviews with the changes from `bbe1523d` to `b368c20b` and two with the proposal, code and manuals alone all favor one width rule. Both pairs included Sonnet 5.5 and GPT-6.2 Sol. They agree that a second width field would preserve the list representation in one verifier at the expense of the other. Dropping padding on receipt would make some formerly invalid proofs valid. There is no need for either.

A width is not an integer spelling. `-0` and `0x0` are both zero. Either can give the constant or fill an interior position. Neither can end a nonempty list of coefficients. This rule applies to the supplied row, not to intermediate rows produced by addition or division. An operand of `s` is a decimal natural. An index too large to address a row may fail at conversion in Rust and at lookup in Lean. Neither may use a truncated index.

The reviews differ on whether to restrict `0X` at the row boundary or at the shared integer reader. The Rust reader also handles statement expressions, instruction operands and jump targets. The statement and decoder writers emit decimal or `0x` with digits of either case, as Lean reads them. Use that grammar rather than an additional dialect for proofs. Test the signed and natural fields of executable records separately: an offset is signed, a program counter is not. The executable and library readers must apply the same line rules before splitting sections. Keep the producer: its comparison rows drop zero terms when constructed and its writer already stops at the last nonzero coefficient.

A proof row must have one owner. Test an ordinary `k` that needs its own derivation, a split where **each** arm needs evidence, and a counted batch that fails before a corrected batch succeeds. Distinguish these tests from the inventory of existing objects. The width argument concerns the supplied rows, not every fact generated internally or every input accepted by either implementation. There is no change to `Core.lean`, `Arithmetic.lean`, the soundness theorems, contract IDs or executable code under review.
