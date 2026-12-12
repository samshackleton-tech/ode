# Which evidence reaches the consumer?

Follow-up to [the contract-first test](prereg-contract-first.md). Base `2ecf8d0` published the [caller and its six digests](results-contract-first.md) before either supplier existed. Keep that order and those files. This note separates observations already made from checks still to come.

## Observations so far

Separate builds of `x + x` and `x << 1` on each target used the first commission and ordinary C ABI. All four supplier pairs and all four tentative compositions passed both verifiers. The two caller sections in each architecture's candidate proofs match the frozen caller proof. For reproduction, the SHA-256 of the sorted compact JSON map from `MODE/ARCH/FILE` to lowercase SHA-256 is `eef8ef5854eec4538190f11c83a473fd91e9b95f3118209c96eab8f9a72d2cae`. Use both `sum` and `shift`, both `x86_64` and `arm64`, and `x.o`, `x.proof`, `quad.o`, `quad.proof` for each.

The shift needs a `for` header but no additional steps. Removing its header exposed a difference: Lean still accepted the leaf and the composition, while Rust refused them. Rust also accepted a statement with no functions. Omitting the whole proof path made the auditor search for a proof on both leaf implementations. A candidate repair removes that search, enforces one section per function and separates audit imports from producer imports. This is a repair to delivery and record coverage, not a change to the logic. A separate question about record separators is outside this test.

## Remaining tests

- Run the ordinary CLI on just the files counted in the audit inventory, the tables and the two verifier executables. Keep the producer sources, discovery tools, private advice and build directories out of this installation. Supply only pairs and independent expectations. Test complete, partial, wrong and absent evidence, a wrong implementation with the right identity, and a wrong identity. Distinguish a usage error, front-end refusal and failure in each engine.
- Check isolation by removing individual dependencies and by reverting each delivery guard in separate copies. Confirm that the original files, not new producer output, pass. Keep the original object rotation test on both valid certificate forms. A missing proof path must stop before parsing the object.
- Derive the complete verdict from the two separate verdicts and agreement of the name, contract and decoded inputs. Check actual relocation targets, body ranges, symbol binding, padding and order. Require exact replay of both bodies of evidence. Run on the matching processors including zero and `2^62 − 1`. Keep the mathematical claim, the ELF checks and the processor samples distinct.
- Read the rendered report, Quickstart and changed guide passages in fresh contexts before publication. The registration commit records the dry run, draft digests, jobs and limits. No cOder trial or benchmark.
