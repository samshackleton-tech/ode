# One record rule at every proof boundary

Base `95c7cc1`. Implement option A of the [reviewed record proposal](../PROPOSALS/proof-records.md). Its examples already exhibit differences between readers. This registration fixes the controls for the repair, not a new vote on the format.

## Scope

Writers emit UTF-8 with LF and ASCII spaces. In raw statements and proof records, accept LF or CRLF. A final record may end at EOF. Only a CR immediately before LF belongs to a terminator. Keep blank records and repeated, leading and trailing ASCII spaces. Reject other control characters and whitespace inside a record, including in expressions and names. Specifically, after removing the terminator, exclude `U+0000`–`001F`, `007F`–`00A0`, `1680`, `2000`–`200A`, `2028`, `2029`, `202F`, `205F` and `3000`. Keep letters beyond ASCII.

A proof bundle has a source-language helper header and a raw proof suffix. Preserve helper syntax and the physical location of the raw lines. The audit must deliver the original suffix to both independent readers, not an edited spelling that happens to give the same result. In particular, neither converting lone CR to a line break nor adding LF after a final CR may rescue a record. No change to canonical contracts, their hashes, instruction tables, the logical rules or theorem statements.

## Controls

1. Reproduce the original differences from the files at this base before editing the readers. Include digits, keywords, expression parentheses, tabs and Unicode whitespace. Keep a positive case with a name beyond ASCII and a negative case with valid spelling but bad arithmetic.
2. Test standalone verifiers, location and outline replay, the proof head and the counted stream. A batch of `N` physical records requires all `N`. Check partial arithmetic and an early EOF after an otherwise complete proof. Keep the experimental adviser’s empty request distinct from a line of spaces. Controls and payloads are different parts of the protocol.
3. Test raw leaves and bundles, including a zero-step proof. Capture the actual files at verifier invocation for success and rejection. Check cache hits, supplied evidence, viewer line numbers and original digest. Preserve the boundary between source and proof. Check byte counts against the original input even if the file is replaced during audit.
4. Reverse the relevant changes separately. Require the intended behavior to change, not a build or dependency failure. Repeat ordinary dual audits on the [frozen cases](../PROPOSALS/arithmetic-premises.md) on both targets. Require the full suite with proof cache off, the Rust tests and the Lean theorem and axiom checks. Count reader changes separately from the kernel. Reader parity on these tests is not a proof of the readers.

No live cOder trial. Register any paid review separately before submitting it.
