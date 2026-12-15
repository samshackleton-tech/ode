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

## Frozen inputs

[The suite](suites/crucible28-ode2-repair-c649.json) identifies the archived inputs by origin and full BLAKE3-256 digest. The reports and source remain in the experiment archive. All eight replays reached their registered functions and instruction offsets. The 24 pairs have matching initial messages apart from the report. Each feedback version has 12 inline and 12 index sessions. The response limit is 32,768 tokens, temperature 0.2, medium effort for Astra and Sol and low for Haiku. Up to 12 workers run concurrently. The reference controls use the parent tasks on both architectures, not the eight candidate helpers.

The following BLAKE3-256 digests pin the run. The submission digest covers the ordered list of keys `[case, model, target, feedback, experience]`. The messages digest covers the ordered list of `[key, initial messages, loadable files or null]`. Both use compact JSON, sorted keys, ASCII escapes and no final newline.

- `submission`: `b0ff59862a49c62547c05619eb51ae6b99bf0817711e21cc0a5cdebf0ad56047`
- `messages`: `9e09d1eff2e137100c4650e39b5ddb212b8ce8f3fb1dffac20ae6ed653be499d`
- `paper/EXPERIMENTS/suites/crucible28-ode2-repair-c649.json`: `e439b2b5f2585e4f250664b6230b01861d96d23921fbee6710301c7e8fcd1c1f`
- `docs/QUICKSTART.md`: `854b6e355b8af742741d98ed6b4363ec08c285f20d436556f2a1216ad11d7b1b`
- `paper/EXPERIMENTS/run_suite.py`: `9903f1569f314bbff7185d515edd7e3f8d4204efb4ec5f44e103e8d36220ddb5`
- `proof-core/.lake/build/bin/odeverify`: `949bfa280f2466c9c85904aff85edde63571b154fef1e23cf320453dffe1fcc8`
- `proof-core/.lake/build/bin/odeprove`: `d10632df4fd4a7aa23c9f34a8da8dccea3b4db33d79925309c991af603221106`
- `proof-core/verify2-rs/target/release/ode-verify2`: `37a9ca1008258eafa518c092f57ce4117328d844fe8bdf9d880ae63d1013e47c`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `dc9eed9e169ebb99f9985177bc2ff57809c34267c95905834cf316a97b6f7cc3`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `32550faca250bfcbf43bc06d16c3589fb068628e660a9e30c88457c57fbd77a0`
- `paper/EXPERIMENTS/experience/v5-ode2/claude-haiku-5.5.json`: `fe1004542423ddaf490c2ce83f4003537910a7f2b03f5381a04e2e9401d1c9b6`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `241f2576477a436e9f40f4bd2f64734ccd61146191b68e5384eee68773732662`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c`: `ac4d19ea49736cfc52d98488eed27a2f135d36fb8407bf3e8ce91bde7e1c4c86`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `cbd452079d0e94593ddc62615d3ff4a740e48999516a6f80c4c7c20346a7e527`
- `paper/EXPERIMENTS/tasks/x25519_native.c`: `150b19b888d6e457054cc3437fc003d6d2a8f553c0d4286478d324a2283094b7`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `589607d385ea0651146c3c794bb5fa0ff169a6861867d0f1c2897902f19897fe`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `0bde7c3fac0d5fd9a81bd73d50d317baa57602223730220745a251e5d6755b9b`
