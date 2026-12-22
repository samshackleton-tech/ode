# One question too many

At a limit of 27 requests the ordinary prover could do all the arithmetic for `adjust` but could not ask whether the proof was complete. It had spent one request asking a question it had just answered. Passing the answer to the next step made the same proof fit.

Here is how the repetition arose. The prover tries a case division at a particular point. The adviser says what would remain to show. The prover chooses that division and starts solving the remaining problem by asking **what would remain to show**. The session can often repeat the answer locally, but the prover charges both requests against its budget.

In [the correction](../../proof-core/prove.py), a successful probe passes its proof prefix and reply together to `_solve_from` or the next iteration of its loop. There is no lookup by last instruction, proof tag or goal. There is no new cache. A request actually made still costs a request. Neither verifier changed.

## Where the budget runs out

The [registered test](prereg-reply-reuse.md) used the ordinary prover, not the experimental case policy from the [smaller producer study](results-smaller-producer.md). These results held separately on x86-64 and AArch64. The numbers are requests per pass up to the first complete proof, before trimming.

| Function | Before | After | Limits tried | Limits at which the verdict changed to `shown` |
|---|---:|---:|---|---|
| `adjust` | 28 | 27 | 26, 27, 28 | 27 |
| `either` | 62 | 60 | 59, 60, 61, 62 | 60, 61 |

At one fewer than the new minimum, both quick and full passes still stopped at the limit. At 59 for `either`, the selected question advanced from `need spec` to `need entail`. At the new minimum the quick pass finished, with no requests left to trim. At 61 and 62 for `either` it spent one and two requests respectively trying to trim. Every success gave the same certificate as at ordinary limits. Across the 14 builds at these limits, the number of successes rose from 4 to 10; the number of full passes fell from 10 to 4.

At ordinary limits, all 18 objects matched the originals. The same four proofs passed both verifiers, and the other fourteen attempts stopped at exactly the same selected questions. Six repetitions disappeared, but the adviser still sent 290 replies. The session had answered all six repeats itself.

## Which work disappeared?

For the [eight larger programs](results-each-probes.md), the table separates the requests the prover made from the replies it read from the adviser. The reply count includes the initial reply in each session.

| Work across eight builds | Before | After |
|---|---:|---:|
| Discovery requests | 71,033 | 70,529 |
| Trimming requests | 1,244 | 1,244 |
| Adviser replies read | 71,238 | 71,192 |
| Fact-inspection units | 12,665,984 | 12,614,444 |
| Arithmetic units | 308,525,176 | 308,525,176 |

Of 504 requests saved, 384 followed the evaluation of an inner definition, 58 followed a proof that calls agreed, 42 followed a case division and 20 followed a wrapping operation. Only 46 had actually read another reply. All 46 got `shown`: the session keeps a batch that can continue, not a batch that finished. These counts do not measure elapsed time.

There were 756 adjacent repetitions within sessions before the change, 252 after. Of those left, 134 occurred in trimming, 78 in trying another depth, 22 in returning to a deferred choice and 18 in trying a definition after a different strategy had tried it. The change concerns *direct continuations*, not every visit to the same prefix.

I compared complete prefixes and reply bytes within each session, then matched the two runs by function, attempt and request. No arithmetic ran between the members of a removed pair. The work after the second reply now follows the first. After that adjustment, the remaining prefix and reply digests, reads, charges and reported events matched in order. The correction affected 114 of 403 sessions in 92 of 258 functions. All eight objects and all 9,262,888 certificate bytes matched. Both verifiers gave `shown` against the expected identities, including the historical X25519 contracts. This is a test of evidence preservation, not a correction to those contracts.

## A complete proof missed at ordinary limits

A separate finding during this work was not part of the budget prediction. A helper writes four bytes with this postcondition:

```ode
ensures out == [i for i in 0..4]
```

The caller asks for the same bytes a different way:

```ode
ensures out == [if i == 0 { 0 } else { i } for i in 0..4]
```

For a symbolic index the comparison stalls. Trying `t each` checks the four concrete indices. The adviser answered `shown` followed by a newline. The prover compared that entire reply with the five letters `shown`, tried again in the full pass, and reported `no proof found`.

Passing along accepted replies alone did **not** fix this. The pointwise and division probes now use the parsed reply kind. For these four bytes the pointwise probe finishes the proof. The only decision after the two function headers is `t each`. Both verifiers accepted the new certificate on the **original** object on each ISA; both rejected it with the tag removed. The 18 small and eight large histories matched those from reply reuse alone.

## Controls and limits

[Tests of the search view](../../lang/test_search_view.py) and [the two structured outputs](../../lang/test_ode2.py) exercise each handoff. The focused examples include both ways to reach a wrap, a supplied bound and a call equality that first needs arithmetic. Restoring the old handoffs separately brought back the repeats or the budget failures. Restoring just the raw comparison lost the four-byte proof again.

Running without the search report also exposed a CLI fault. On proof failure, `pack --json` printed prose unless `--show-search` was present. It now returns the same verdict, selected question and diagnostic either way. Only `--show-search` adds the search history. The tests distinguish `no proof found` from `refused with a proof`.

One limit is separate from search. With a mutable array of four `u32` words, the contract decoder classifies plain `u64` parameters as counters. The statement builder then rejects a linear `requires a < 5` on such a parameter before discovery. The `u32` scalar control reaches the supplied-bound probe. Both observations stand; changing the interpretation of an existing contract is outside this correction.

The cache-off suite passed 240 tests and 4,035 subtests on Linux. Its three skips passed separately with Poppler or an AArch64 processor. The processor run exposed a stale sample count in the test, corrected separately in `f4a3c58`.

All fourteen frozen object and certificate pairs passed both verifiers. The reference preflight ran without its cache. The three reference objects for each target also passed full dual audits and ran on matching hardware: 26/26 X25519, 50/50 Zstandard frame and 56/56 Huffman on each. No model trial was run.
