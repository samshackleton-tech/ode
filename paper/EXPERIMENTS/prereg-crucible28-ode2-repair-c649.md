# Crucible 28: can a cOder repair the same program with better feedback?

## Question and design

Crucible 27 produced seven strict passes, just like Crucible 26. But the
programs differed. This time, give two fresh sessions of the same model
**one edit each to the same failing source**. Only the final tool report in
the initial prompt differs. No session sees the other response, the intended
repair, an arm label, the original conversation or a later round.

The suite fixes eight cases from the two archives. These are selected
examples, not a random sample of programs. Each row names the local proof
site to follow even if line numbers move. The suite JSON records the exact
source round, target, function, original instruction offset and file digests.

| Case | Task and target | Site to follow |
| --- | --- | --- |
| words | X25519, ARM64 | `ladder`: first residual equality at loop entry, including decoded input words |
| weights | Huffman, x86-64 | `tree`: return after computing the span, where a weight call is requested |
| plus | X25519, x86-64 | `ladder`: fixed local inputs at the call to `plus` |
| decode | X25519, ARM64 | `decode`: the local input of `plus` |
| scan | Huffman, ARM64 | `sorted`: the inner symbol search and its `zhl_kth_sym` invariant |
| table | Huffman, ARM64 | `symbol_table`: the outer output-prefix step after the nested scans |
| copy | Frame decoder, x86-64 | `write_payload`: the output-prefix step and header facts |
| payload | Frame decoder, ARM64 | `payload`: the output-prefix step on the invalid-header path |

These form four two-case families: held calls, fixed inputs, symbol lookup
and output prefixes. Include both C26 held-call cases even though C27 did
not elicit that diagnostic. The two frame examples also test whether a
small presentation change matters when most of the information was already
available. There is no assumption that the selected proof step is a bug in
the program. A limit on search is not a mathematical conclusion.

## Treatment

Replay the archived file once on `4e649bc`, with the proof cache off.
Require the reported function and PC to match the saved stop. Render two
primary reports from that **same** state. `old` uses the C26 formatter
(`e59193e`), omitting later replay-only fields. `new` uses the C27 post-run
formatter (`4e649bc`), including its distinction between a search stop and
the question displayed. Use the corresponding limit note, omit secondary
function summaries in both, and replace the temporary source path with the
same basename. Do not edit candidate code or add case-specific advice.
The contrast tests these reports as a whole, not any one sentence.

Use the same contract, task prompt, Quickstart, specification, instruction
table, model, target, effort, response cap, experience opportunity, grading
build and native cases within a pair. Score with proof caching off so a
first repair cannot supply proof fragments to the second. Submit once per
arm. A session with an experience index can ask for files before its single
submission. Reads, generated code, provider routing, actual start order and
latency may differ after assignment; report rather than control for those
post-assignment differences.

## Allocation and comparison

Three models per case give 24 pairs, 48 sessions. In suite order, for
zero-based case `i` and model `j`, supply notes inline if `i+j` is even;
otherwise give a loadable index to both sessions. Submit the pair together,
old first if `floor(i/2)+j` is even, new first otherwise. This balances
order and note delivery within each model. Concurrent service is not a
guarantee of simultaneous execution. No hedges, model substitutions or
second submissions. Report transport failures separately; do not replace
missing responses. The $35 suite allowance is a spending control, not a
criterion for success.

Before revealing which report a response received, review its source diff
and next outcome under a neutral identifier. Keep initial reports and arm
labels out of that view. Record one of the following judgments per response:

- **Advanced:** a targeted edit preserves the duty and the next proof passes
  that obligation, supported by full success, completion of the helper or
  clear evidence of reaching a later step. Require more than a new message
  or a higher line number. A helper boundary can change if the same duty is
  still identifiable and discharged.
- **Repeated:** the original obstacle remains, including a comment-only edit.
- **Blocked:** an earlier failure, a search stop or ambiguous evidence keeps
  us from establishing progress. A speculative secondary probe is not proof.
- **Replaced:** the site disappeared in a rewrite, or the duty was weakened
  or removed. Report separately even if the full solution passes.
- **Missing:** no candidate, including a transport or generation failure.

Count new-only progress and old-only progress, ties with progress and ties
without. Report missing pairs and the effect of counting them as no progress.
Describe examples in both directions. Report full strict passes separately:
the binary must pass both verifiers against the chosen contract and run the
native cases correctly. Also report effort, edit size, cost, API wait, tool
work and note loading. Compare within pairs, not against the pass rates of
fresh-program suites. Eight starting programs limit generalization. The
purpose is to understand which messages help and which mislead; no threshold
or aggregate score determines the conclusion.
