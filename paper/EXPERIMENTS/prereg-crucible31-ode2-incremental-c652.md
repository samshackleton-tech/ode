# Crucible 31: what does an early proof buy?

A cOder may learn about a mistake long before a library is ready to submit. The work of finding that proof might also shorten the final build. We want to know which of these possibilities helps deliver a working library sooner. The outcome is elapsed time to the first complete delivery, not the number of submissions or successful local checks.

## Three ways of working

All sessions start with an empty, persistent, numbered Ode file. The cOder can write, append, replace lines, view the file, inspect assembly, probe examples, submit a complete program or stop. The same compiler, prover, diagnostic rules, command syntax and verification requirements apply throughout. Each session has its own initially empty producer cache. No work passes from one session to another.

Only two capabilities vary. The columns below describe access, not what the cOder must do.

| Workflow | Ask `PROVE name` | Reuse within each operation | Reuse between `PROVE` and `SUBMIT` |
| --- | --- | --- | --- |
| A: `editor` | No | Yes, between submissions | No |
| B: `split` | Yes | Yes, separate caches for checks and submissions | No |
| C: `shared` | Yes | Yes | Yes, in either direction |

All three can inspect and probe helpers. A cannot issue a local proof action, even by attaching it to a valid edit. A still receives ordinary diagnostics on whole submissions. B and C see identical instructions and available files. `PROVE` checks the private function and its dependencies, not a C export. Both verifiers must accept a helper proof to report `shown`. The same private convention applies to inspection and probes. An exact repeat of the most recent definite stop may recall its diagnostic, labeled as such, not a new verdict. This is distinct from reuse of producer proof work. Neither confers delivery credit.

**Primary comparison:** C against A, the value of the whole incremental proof facility given the editor. **Secondary comparisons:** B against A, the value of access to local checks without carrying work across operations; C against B, the value of that transfer. B includes the time spent on local checks and whatever changes the cOder chooses in response. It does not isolate a sentence of feedback. Neither this study nor the earlier one measures the effect of editing alone by holding all other features fixed.

## Assignments and controls

The [preset](suites/crucible31-ode2-incremental-c652.json) and [scheduler](workshop.py) specify 144 sessions in 48 matched triplets. Each triplet holds task, model, target, note access and wave fixed. Both waves contain each of six tasks on ARM64 and x86-64 with both Astra and Sol, at medium effort. The two models used `PROVE` in the earlier study. This design does not assess how to teach a different model the protocol.

Three contracts return from Crucible 30: X25519, bounded Zstandard Raw/RLE frame decode and bounded Zstandard Huffman compressed literals. The other three are new complete tasks for this suite. The supplied specification is the customer contract's mathematical vocabulary, not an example implementation. For each fresh task, the table states the exact bounds and error behavior. Read the task file for the full entry header and ID.

| New task | Input | Output on success | Error |
| --- | --- | --- | --- |
| [Base64](tasks/base64_decode.json) | At most 256 bytes; strict standard alphabet, padding and pad bits | Up to 192 bytes, return bytes written | 193 |
| [PNG chunk](tasks/png_chunk.json) | At most 256 bytes; read one chunk with type, length and CRC-32 checks | Type and data, return bytes consumed including framing | 0 |
| [UTF-8 to UTF-16LE](tasks/utf8_to_utf16.json) | At most 128 bytes; Unicode scalar values only | Up to 256 bytes, return 16-bit unit count | 129 |

All three require zero padding on success and full zero output on error. No reference source, oracle, prior candidate or other session's files are supplied. Everyone gets the same note policy: the target-filtered index of the model's earlier material with optional `LOAD`. Remove `utf8_valid` from both the index and loadable files for **all six** tasks. Choosing to read is not an assignment. Do not adjust scores for reads, edits, timing of the first entry or use of helpers.

Each wave has four model/target blocks. Within each block assign all six permutations of A/B/C to the six tasks, once each. Sort the permutations by SHA-256 of newline-separated seed, `seats`, wave, full model name, target and the three workflow names, then pair with tasks in preset order. Independently order the triplets by the corresponding hash of seed, `queue`, wave, model, target and task ID. The seed in the preset was drawn once before outcomes. A seat is a position in the submission queue, not a claim about which processor runs first. Admit all three together using a barrier. Twelve seats, 24 local tool slots. Drain all of wave one before starting wave two. Use a fresh session for the repetition. No hedge, optimization round or prior-study score in this comparison.

## Clock, grading and accounting

Give each session 720 seconds measured with a monotonic clock, starting after admission and before prompt preparation. Include model time, replies, retries, notes, file operations, local work, tool queues, compilation, proof production, both audits, native relay and test execution. Exclude common preparation and waiting for a seat. No limit on the number of submissions, actions or note requests. Allow 32,768 tokens per reply. Do not admit new calls after the deadline. Charge and archive a late reply without starting another action. Let admitted tools finish; never interrupt a proof. Report late passes separately.

A delivery requires the exact task contract ID, the requested target and C calling convention, complete code coverage, the embedded proof accepted by Lean and Rust, and a successful native test on the target hardware, all by the deadline. Only `SUBMIT` can deliver. First reproduce all twelve reference builds with these gates, including real native execution. Check the registered inputs before generation. The aggregate $500 guard stops new spending admissions, not outstanding calls. It is not a per-session budget; any intervention disrupts the experiment. Retain the records and report it, not a clean comparison. No retry of a failed session for credit, no task changes after launch and no removal of incomplete attempts.

For each assignment use the actual first timely delivery in integer nanoseconds, otherwise 720 seconds, including an early `STOP`, provider failure or no submission. Report the arithmetic mean over all 48 assignments in each workflow. Subtract the new wait from the control wait: positive seconds favor the new workflow. Show delivery counts at 120, 300, 600 and 720 seconds and the complete curves, paired outcomes, costs including misses, and model versus tool times. Report every assignment. Also show a sensitivity comparison keeping only whole triplets free of API errors, native transport failures and spending stops. This is not a replacement score.

## Uncertainty and transfer

The [analysis](incremental.py) recomputes the score and requires the complete balanced design. For the primary contrast, condition on B's seat in each triplet. For each model, target, wave and B seat there are exactly two tasks with opposite A/C seat orders. Exchanging A and C in **both** of these triplets preserves balance. For each such pair of tasks, sum their two wait differences. Compute the fraction of all 2^24 sign assignments whose absolute total is at least the observed absolute total, including ties. This is a two-sided randomization comparison under the sharp hypothesis that the two workflows have identical outcomes for every assigned position, assuming the seeded allocation acts as a random permutation and one session's treatment does not change another's outcome. Shared service load can violate the latter assumption. Verify timing and queue behavior. Use the analogous calculations for B versus A and C versus B as exploratory descriptions only.

Report estimates by wave, model, target and task, for returning versus new tasks, and omitting each task in turn. This is a fixed basket of six tasks, not 48 independent programming problems. Neither a single tail fraction nor an arbitrary numerical threshold decides adoption. A gain on shared successes is evidence about delivery speed, not necessarily about completing harder tasks. Report disagreements between speed, coverage and cost.

## What happened inside the sessions?

Use the saved action sequence and source snapshots to study time to first local `shown`, first accepted draft containing the entry declaration, first submission, and time thereafter. Count local stops before that first entry, recurrence and recovery by function name, changes of decomposition, and time spent in the final minute. A name can acquire a new implementation. Record primary producer work separately from secondary probes. Attribute reuse only to recorded successful writes of the same cache key in the same session and cache, in producer order. Report hits without a recorded writer separately. The complete object must still pass both audits.

After scoring, replay the same saved tool histories under separate and shared cache policies, starting each replay cold. Preserve operation order, sources and proof settings. Compare producer work, tool times and verdicts; investigate differences, including evidence and delivery bytes. Do not send a new model request, regrade a session or treat an offline saving as a prediction of live behavior. Keep actual library throughput distinct from authoring speed.

## Frozen inputs

The BLAKE3-256 digests below cover the launch controls. `workshop_inputs` covers the ordered list of task ID, model, target, arm, trial settings and digest of the initial messages and available files, using compact sorted JSON as in `run_suite.workshop_inputs`. Code and controls belong to the registered git revision. The launcher requires every listed study input before it can start generation.

- `workshop_inputs`: `69532387e2dcd83679fd7d24685a75570e256770444471e9ad88de7c5df1148a`
- `paper/EXPERIMENTS/suites/crucible31-ode2-incremental-c652.json`: `3dd978f87fc640cdf0dd09b1935d006e1ad8e3518932d839177ad86625aae036`
- `docs/QUICKSTART.md`: `c88114f210ff5f0cac688f5482801f50490388b6f9ab7f196d895c78d0fcb67d`
- `core/x86.tab`: `4db6fbc7c74ac40971e7f1212484972ef1e4088e1425affa6b97c5600ca46323`
- `arm64/arm64.tab`: `08cb3ee65341f1f1478ac55259f0648716380771011fea77fb4094c8af1bf5f7`
- `paper/EXPERIMENTS/run_suite.py`: `822b51fd208c1251ca0c6bf07b85d9b567ac11cdc49ba9256829b235116337a3`
- `paper/EXPERIMENTS/workshop.py`: `ae212171ac7de2b850974208ecca12d95e9fcf3686d4c69d55cfbce265bd708e`
- `proof-core/prove.py`: `fa728b65d0921ea2e84a61cd9a35193a3840a51b5d0b84d70bae27c3e779783b`
- `proof-core/proof_cache.py`: `1168cf0584834764559feef8ecf4f675d88d0620010a42876d47b08167cb1d29`
- `proof-core/.lake/build/bin/odeverify`: `949bfa280f2466c9c85904aff85edde63571b154fef1e23cf320453dffe1fcc8`
- `proof-core/.lake/build/bin/odeprove`: `f246c76246e4780b90b7b957328854f758f9053b764334200e4044c4ec999488`
- `proof-core/verify2-rs/target/release/ode-verify2`: `37a9ca1008258eafa518c092f57ce4117328d844fe8bdf9d880ae63d1013e47c`
- `proof-core/verify2-rs/Cargo.lock`: `a5bc8d3914e471135f2789436f487b0056c88b18e73ba41891c3a55b99a17e8f`
- `proof-core/verify2-rs/src/arith.rs`: `6c3dbf9b2f74012a7efbea33bde3273a34ec82b251b4b41baa17eae5b8f0a76a`
- `proof-core/verify2-rs/src/calls.rs`: `c8aa0b6ebc7b22effb1c44df736d7d1b43cab0805f76e5396d2a3f49327ea5de`
- `proof-core/verify2-rs/src/exec.rs`: `f2c36c7e7453b7bfe03e43b4cf43ce608547298a231a462b3bd5dfb71cd2a147`
- `proof-core/verify2-rs/src/exec_read.rs`: `7175497a5e92038b5fc17307ba911486843ed825bf71c31712948b239e6265dc`
- `proof-core/verify2-rs/src/expr.rs`: `de5e42878bd2820d79c0fb1046028ba20d3a946f573a6d8fd4f911a7f91c5601`
- `proof-core/verify2-rs/src/main.rs`: `91d8dfa5aa2206618a9c87ba7d46e071b76523198d6469c7045aaaa48b16a354`
- `proof-core/verify2-rs/src/parser.rs`: `c06e5631ff5176972d2a37dd34a65b9e1736a0e3e81a307b0309ddc0ec81e5a8`
- `proof-core/verify2-rs/src/state.rs`: `8d1c95cb2136ef51bf6de87cc30c635a82bc6ec099a1b4f713c994cd8f28c6f4`
- `proof-core/verify2-rs/src/step.rs`: `d37c3a27bc573637094a21c2eaffcdab8efe51763c9807658b0ebc5bbd2655e1`
- `proof-core/verify2-rs/src/table.rs`: `5f7f80c0a56872305a4602be639417e1a7d95866b2f1ce3581ab3ca65fcb873d`
- `proof-core/verify2-rs/src/verify.rs`: `3327da24aeea191c1d25dcbb5e8249febfa3c419f1032c11d299ca6d2112590b`
- `proof-core/verify2-rs/src/word.rs`: `bf0107c544e119738b4abbfce8b1395fc51a892e266a9c61dce8694ba125147b`
- `std/bytes.ode`: `290feafbc40bf78dfb2188b123ce8bb1ee247a60b34939d1ad0af24fbf3cbf3b`
- `std/int.ode`: `301fbc2ab68cd8417d527798102c4604d4775f8b35f89e2659cc1465e8244fd0`
- `std/vec.ode`: `4132b2de7406eb14c79072cb32efba5f6680eb94cd24ec2add1589c04126a260`
- `std/xxh64.ode`: `119617f139769a7efdd9f5d80a4a5a4fe3cd345ace5881a131bd2296b26d2e70`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `dc9eed9e169ebb99f9985177bc2ff57809c34267c95905834cf316a97b6f7cc3`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `32550faca250bfcbf43bc06d16c3589fb068628e660a9e30c88457c57fbd77a0`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals.json`: `0e960b941ac20ed32fb70dabd79480f5021363827c5a10d3be651f65406b193a`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_spec.ode`: `241f2576477a436e9f40f4bd2f64734ccd61146191b68e5384eee68773732662`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_reference.ode`: `c625fa638f0f561743006e6b9580c3316bf35da5803a534e69517670b86e0dfc`
- `paper/EXPERIMENTS/tasks/zstd_huffman_literals_native.c`: `ac4d19ea49736cfc52d98488eed27a2f135d36fb8407bf3e8ce91bde7e1c4c86`
- `paper/EXPERIMENTS/tasks/zstd_bits.ode`: `08056953c26e3c7c45df6e0f2ef00d38374c437662ad718d3dbc6fac2070984d`
- `paper/EXPERIMENTS/tasks/zstd_fse.ode`: `61107a077142c6bbee4de9289a184d66aca28c420270c2662ef0b8937011f71a`
- `paper/EXPERIMENTS/tasks/zstd_huff_lib_spec.ode`: `3a2ecad6fa55ee8c78630e54cc9b6fb4b7fa8c50e8eff155e9e5ab85b9264369`
- `paper/EXPERIMENTS/tasks/zstd_huff_lib.ode`: `1c71d9f7db35489238db034f28e07bad447fc649c73a41c45528958e9efa2b2f`
- `paper/EXPERIMENTS/tasks/x25519.json`: `a0bed3df97e5f5a709663748e2dc4947affa8203d304efcccd1c688dc6a0a806`
- `paper/EXPERIMENTS/tasks/x25519_spec.ode`: `cbd452079d0e94593ddc62615d3ff4a740e48999516a6f80c4c7c20346a7e527`
- `paper/EXPERIMENTS/tasks/x25519_reference.ode`: `d948f9098cf4c37092f098e0521bc818a5e297dd83a958dbd366c60b9991357a`
- `paper/EXPERIMENTS/tasks/x25519_native.c`: `150b19b888d6e457054cc3437fc003d6d2a8f553c0d4286478d324a2283094b7`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode.json`: `32cbf836c917613387a6309f9734d4a32abe7d8a4a259c4b84badd63971d5718`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_spec.ode`: `589607d385ea0651146c3c794bb5fa0ff169a6861867d0f1c2897902f19897fe`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_reference.ode`: `a104b53198595f08e9ab5b131bf778a97a411246874ccf643c42b2162a2e5f12`
- `paper/EXPERIMENTS/tasks/zstd_frame_decode_native.c`: `0bde7c3fac0d5fd9a81bd73d50d317baa57602223730220745a251e5d6755b9b`
- `paper/EXPERIMENTS/tasks/zstd_xxh64_spec.ode`: `800a3b26f4a31527d160cbd1fe2c85c7160d58ec2fa6e46a517f0de2e9c62af4`
- `paper/EXPERIMENTS/tasks/base64_decode.json`: `f5f66056c2f2b5a5b49c2724365cb3801899447c6095c6d5a353e139c4d77a0e`
- `paper/EXPERIMENTS/tasks/base64_decode_spec.ode`: `2558f9021af9dc399b4b02a7c5058e9b76ec6513ff0cc09006e2794e3787663e`
- `paper/EXPERIMENTS/tasks/base64_decode_reference.ode`: `5aef47ec15943f748defe6884bd023733f06d04fe725c3975f42cc570d72f67a`
- `paper/EXPERIMENTS/tasks/base64_decode_native.c`: `da11f167578602beae6088481f5544e685858f85c1092b18e9a4354819ba769e`
- `paper/EXPERIMENTS/tasks/codec_test.h`: `a2c20d37909a5181e0004f72e543764b75f91ee8fb860b246577340c457e8ead`
- `paper/EXPERIMENTS/tasks/png_chunk.json`: `f6b65348226ce66efc793150af9307b1c7a6d4de474bd61dcbee4402dc257314`
- `paper/EXPERIMENTS/tasks/png_chunk_spec.ode`: `237366363e0888caa5830c4a395b13a7e7f0f6b8885bdec69c96ec6a122836e4`
- `paper/EXPERIMENTS/tasks/png_chunk_reference.ode`: `9f0d604e5ee46f8184e2368877551406f82a079cabe1aed57f1f2add99f5268c`
- `paper/EXPERIMENTS/tasks/png_chunk_native.c`: `8284500c851a46717e80e26e2a7de5bb75c3cb376e735b0fef45ccc62656e57b`
- `paper/EXPERIMENTS/tasks/utf8_to_utf16.json`: `926d42dd802605fa2b22c6be626fe150b3ce5ab37da1f5c7f1506099566d54ce`
- `paper/EXPERIMENTS/tasks/utf8_to_utf16_spec.ode`: `fc56e155a67bab7945eae166cb649ee1123d2964b01780c3618b3c0391c638b0`
- `paper/EXPERIMENTS/tasks/utf8_to_utf16_reference.ode`: `bd3a1f1ee417bb468ec790de1c99e561637fa4669a2c11372579858bb536253e`
- `paper/EXPERIMENTS/tasks/utf8_to_utf16_native.c`: `70a1ea1afa9e81bdf7754bf8e54c7282647ec1b78695e27a6f35fdc068a609c3`
