# Crucible 32: can the author test a design before building it?

Suppose a decoder needs a function to check a record. Is the promised result strong enough to justify the next read? Does the caller have room on the stack? The author might prefer to find out before writing the function. Or it might be faster to write the function first.

**Hypothesis:** If we give a smart cOder a cheap way to test a design before implementing it, the cOder will find better designs in less time. The primary test is time to working software, not use of the new tool. A design that passes earlier can still cost its customers more to execute. We will report those outcomes separately.

## What varies

Each cOder begins with one empty numbered file, the customer’s header and ID, the mathematics, Quickstart, target instruction table and a target-specific index of its own earlier practice material. `LOAD` requests notes. `WRITE`, `APPEND` and `EDIT` change the file. `SHOW`, `ASM` and `PROBE` display the file, generated code or concrete examples. `PROVE` checks a selected helper **or entry** with its dependencies. `SUBMIT` alone asks to deliver the library. `STOP` ends the session. Each cOder may choose the order of work.

The [two workflows](workshop.py) share all of that, including the repaired producer cache. Each session starts with a separate empty cache. A saved fragment is a candidate. Reuse requires replay and matching annotations. A repeated definite stop can recall the previous diagnostic, explicitly marked as no new check.

- **`current`:** Check functions with actual implementations.
- **`headers`:** Also allow an explicit `HEADER` edit for a function with a standard C interface, `ensures` and a numeric `stack` cap. The editor adds one vacant body row. Both [draft readers](draft.py) must replay the caller under the actual required contracts for the author to receive a conditional report. Name the missing bodies, their IDs, stack demands and call sites. A typo or failed body creates no premise. A concrete probe needs implementations. An attempted submission with vacant rows names them and stays a local action. Filling or removing them restores the ordinary submission path.

The extra instructions and example explaining `HEADER` are part of the intervention. Neither workflow supplies a decomposition, runs more proof search on behalf of the author, forces a local proof, or imports work from another session. A conditional result is **not** `shown` for a library. The installed verifier has no option to accept a header in place of code.

## Assignment

The [preset](suites/crucible32-ode2-contract-first-c653.json) specifies six tasks, two models (Astra and Sol), two targets (x86-64 and ARM64), two waves and two workflows: 48 matched pairs, 96 fresh sessions. A pair holds task, model, target and wave fixed. No prior candidate, test oracle, reference solution or other session’s history goes into a prompt. The task’s own imports, including the supplied Huffman library, are available on both sides. Both workflows use the same optional note files; omit `utf8_valid` across the board. Do not adjust scores for note use or tool choices.

These groups describe the challenge **before** observing the results. The returning anchor was usually solved in Crucible 31. The two returning frontier tasks were rarely solved. The three new tasks combine multiple checks with complete output obligations. The last one adds a boundary between a position in a header and an index in a different array. These are hypotheses about difficulty, not a numerical scale.

| Group | Customer’s task | Required work |
| --- | --- | --- |
| Returning anchor | [Zstandard frame](tasks/zstd_frame_decode.json) | Header and frame validation, multiple Raw/RLE blocks and optional checksum |
| New composite | [Radix-64](tasks/radix64_crc.json) | Strict data line and CRC-24 line; decode up to 57 bytes, return 58 on error |
| New composite | [Zlib](tasks/zlib_stored.json) | Validate a chain of stored DEFLATE blocks and Adler-32; decode up to 245 bytes, return 246 on error |
| New boundary | [Ustar file](tasks/ustar_file.json) | Check a regular-file header, octal fields and checksum; return the file size and join two pathname fields, or return 2³³ on error |
| Returning frontier | [X25519](tasks/x25519.json) | RFC 7748 multiplication with both input values kept out of the trace |
| Returning frontier | [Zstandard Huffman literals](tasks/zstd_huffman_literals.json) | Check and decode one or four streams under the supplied tree and frame rules |

Each new task requires zero padding on success and every output byte zero on error. Use the precise profiles in the links. For example, the ustar task does not validate an entire archive and the Radix-64 task does not parse armor labels. A win on a new task is a win over a contemporary control, not proof that earlier versions could never do it.

We drew one seed before generation. Hash newline-separated fields with SHA-256. For each task, model and target, take the low bit of the first byte for `(seed, seats, model, target, task)`. For zero seat `current` first; for one seat `headers` first. Reverse the seats in wave two. Order each wave’s pairs by the digest of `(seed, queue, wave, model, target, task)`. Start a pair together at a barrier. Use 12 workers and 24 tool slots; drain all of wave one, including late work, before wave two. A seat is a queue position, not a processor reservation.

## Clock and grading

After admission, start the monotonic clock before preparing the prompt. Count model requests, provider delays, replies, notes, edits, tool queues, compilation, proof production, both audits and native tests. Exclude common setup and waiting for admission. Each session gets 720 seconds, medium effort and at most 32,768 tokens per reply. No submission, edit, note or per-session spending limit. No hedging or optimization phase. The aggregate $480 guard stops new spending admissions, not work already in progress. Report any intervention. Admit no new call after the deadline. Archive a late reply without acting on it. Let admitted tools finish. Preserve late results, losses and every assignment. No rerun for credit or change of task after launch.

First require all twelve reference builds to pass a fresh rehearsal. A delivery requires real code for every function, target and C ABI as ordered, the exact expected contract ID, full coverage of the object, proof embedded in that object, both Lean and Rust acceptance, and a passing native test on matching hardware. The audit takes its expected ID from the task, never the submitted object. Keep ordinary verification separate from proof discovery.

## Five questions for the report

1. **How much sooner does working software arrive?** For each seat use integer nanoseconds through first delivery on time, or the full window on any miss including `STOP` and service loss. Subtract `headers` wait from `current` wait. Report the mean over all 48 pairs; positive means time saved. Equivalently this is the area between the two cumulative delivery curves through 720 seconds. Plot both, count at 120, 300, 600 and 720 seconds and give first times to 25%, 50%, 70% and 90% of assignments where reached. Separately show late passes and whole pairs free of API error, native transport failure or budget intervention.
2. **What could be built?** Partition pairs and total time saved into both delivered, only one (which one), and neither. Report every assignment and break down by task, challenge group, model, target and wave. Show results dropping each task in turn. Separate a gain on common successes from a change in the frontier.
3. **What changed in the designs?** Use the action observations below, all before/after interface changes meeting the criteria, and source histories for concrete successes and stops. Separate API time from tool time, native work and queues. API time is not a measure of thought alone. Include the costs of negative results.
4. **How close is this to Accord?** Count early caller proofs and whether the selected entry already matched the order. After scoring, independently audit each actual receipt, including late passes, against its chosen ID with ordinary readers in a source-free installation. Check coverage, binding, the embedded records and refusal controls. Compare with a fresh build with the producer cache off. An author completing both functions does not establish that a separate supplier could have done so. Keep prior controlled substitutions separate from live evidence. State the scope of the Lean result for decoded statements and what the customer still relies on for the link from agreement and machine bytes to that statement.
5. **What did it cost?** Report API dollars including failures per assignment and per timely delivery, code and proof sizes, producer work, implementation size and new limits. Compare execution separately within pairs of timely deliveries. For work counts use one successful input per task as specified below. For actual hardware timing use the pinned runner under the benchmark lock, the common clocks for elapsed time and cycles where available, and the standard paired comparison. Report checksums, load and any missing coverage. Neither static estimates nor instruction counts are elapsed time.

### Interpretation and uncertainty

The [analysis](workshop_pairs.py) requires the registered matrix and seat assignments. A single seat bit controls both waves for one task/model/target. Sum those two wait differences before swapping signs. Count the fraction of all 2²⁴ sign choices with absolute total at least the observed absolute total, including ties, via [the exact sum calculation](incremental.py). This is a two-sided randomization comparison under the sharp hypothesis of no effect for any assigned position, assuming the seed acts randomly and one treatment does not change another session’s outcomes. Shared service load can violate the second assumption. The other comparisons are descriptive. Six tasks are not 48 independent problems. No numerical threshold decides adoption.

### Observations, not assignments

Use accepted snapshots of the file. A body counts when the complete syntax parses; a header, a comment and an incomplete declaration do not count. The unit for a check is one `PROVE` action, not a callee or a probe made while preparing diagnostics.

- Count accepted `HEADER` edits, attempts blocked by vacant rows, actual conditional replays and listed premises. A header that no selected caller uses counts as an edit, not an early proof.
- A **top-down** observation requires a compiled `PROVE` request with a real dependency on a named gap whose body has never appeared in a parsed snapshot. Count stops and successful replays separately. A **bottom-up** observation requires `PROVE` on a helper with a body before the first parsed entry body. Report sessions with only one kind, both (mixed), or neither. The labels describe tool use, not private intentions. Report checks of the entry before first submission separately.
- Compare consecutive compiled checks of the same selected function and same still-vacant role before its first body. A changed required ID is a revision. Count stops followed by a revision and successful conditional replay. For the narrower interface-only count require a proof stop, identical body-source bytes after blanking the headers in place, and identical other required IDs. Examine the actual edits, sites and diagnostics before attributing the stop to the interface. Also examine compilation stops such as stack pressure; do not count them as verified interface changes. A stop is not proof of impossibility.
- For retention, track the selected function of each successful dual local check, within that session’s producer cache. Require an actual saved candidate or a verified cache hit and the same cache key subsequently replayed as a primary hit. Any new write to that key resets the chain. Count local and submission reuse separately. For actual delivery, compare the submitted proof records, excluding only their `for` line, with the sections of the verified object. Separate exact record matches from replay after renaming and count empty sections explicitly. No credit for a repeated name, a matching key without a hit, a diagnostic probe or a fresh search.

For case histories include the earliest qualifying interface change in assignment order, the first early chosen entry retained through delivery, and the first failed session with a conditional replay, if any. Compare each to its paired history. Describe absent evidence as such. Look for both good and poor designs on the same task and identify expensive choices even if the program passed.

### Inputs for delivered-code comparisons

Use ascending octets starting at zero for the 57-byte Radix-64 payload, the 128-byte zlib payload (header `78 01`, two 64-byte stored blocks, zero alignment bits), and the 128-byte single raw Zstandard frame payload (single segment, no checksum). For ustar use a POSIX header from `tarfile` in `USTAR_FORMAT` for 120 `p` characters, slash and 80 `n` characters, size 1234567, mode 0644 and time zero. Use the first RFC 7748 multiplication vector and `OK_S_3` in the Huffman native tests. Check outputs independently before counting or timing. Keep target-specific figures and state the subset actually measured.

## Frozen inputs

The BLAKE3-256 digests below pin the controls checked at launch. `workshop_inputs` covers the full ordered list of assignment fields, trial settings and digests of initial messages and loadable files in the compact sorted JSON encoding of [the runner](run_suite.py). The source, tests and preset belong to the registered git revision.

- `workshop_inputs`: `93635ef0c8446be91bce0efcaa6886ac2ba7c8cfa22291cc3e49e8991dc1dc18`
- `paper/EXPERIMENTS/suites/crucible32-ode2-contract-first-c653.json`: `f21f068241755f68783b7ee0a5bb9472681e497cee1ed636e163e15f6fafe3e7`
- `docs/QUICKSTART.md`: `f072ed492edd12c04f642998e19132990eaa0b700fc5eb133d4c8ac8279579ef`
- `core/x86.tab`: `4db6fbc7c74ac40971e7f1212484972ef1e4088e1425affa6b97c5600ca46323`
- `arm64/arm64.tab`: `08cb3ee65341f1f1478ac55259f0648716380771011fea77fb4094c8af1bf5f7`
- `paper/EXPERIMENTS/run_suite.py`: `c890ceca3dc8fb4a57639330999ea14a8f99dbf3949d48305c4636500caa09d8`
- `paper/EXPERIMENTS/workshop.py`: `8f41b88041121a5cfb5de4b761eaf05e1722a77edea40032c6c6929f5e0b98a5`
- `proof-core/prove.py`: `64cd7e754be6b386af4526440f06dfbec0a13063a6fb2d069ff3f01db07dd07c`
- `proof-core/proof_cache.py`: `2c8db59cbaa2067697e1d11e8f61bccfd89811f801ff49d69fe672565010a621`
- `proof-core/.lake/build/bin/odeverify`: `949bfa280f2466c9c85904aff85edde63571b154fef1e23cf320453dffe1fcc8`
- `proof-core/.lake/build/bin/odeprove`: `927cbe89ffb30063f32574f43fdae4dbdb3dad1dda5ec14cdcb359a9ca111f08`
- `proof-core/verify2-rs/target/release/ode-verify2`: `3d82a7c35c724010f220f1f9779f233eef99ee41dab3b59ddfa7abbf812d973a`
- `proof-core/verify2-rs/Cargo.lock`: `a5bc8d3914e471135f2789436f487b0056c88b18e73ba41891c3a55b99a17e8f`
- `proof-core/verify2-rs/src/arith.rs`: `6c3dbf9b2f74012a7efbea33bde3273a34ec82b251b4b41baa17eae5b8f0a76a`
- `proof-core/verify2-rs/src/calls.rs`: `c8aa0b6ebc7b22effb1c44df736d7d1b43cab0805f76e5396d2a3f49327ea5de`
- `proof-core/verify2-rs/src/exec.rs`: `f2c36c7e7453b7bfe03e43b4cf43ce608547298a231a462b3bd5dfb71cd2a147`
- `proof-core/verify2-rs/src/exec_read.rs`: `7175497a5e92038b5fc17307ba911486843ed825bf71c31712948b239e6265dc`
- `proof-core/verify2-rs/src/expr.rs`: `e5de74836e0523108a39a06abd94634fd92b9d219bff69d43200fba493494ade`
- `proof-core/verify2-rs/src/main.rs`: `91d8dfa5aa2206618a9c87ba7d46e071b76523198d6469c7045aaaa48b16a354`
- `proof-core/verify2-rs/src/parser.rs`: `c06e5631ff5176972d2a37dd34a65b9e1736a0e3e81a307b0309ddc0ec81e5a8`
- `proof-core/verify2-rs/src/state.rs`: `8d1c95cb2136ef51bf6de87cc30c635a82bc6ec099a1b4f713c994cd8f28c6f4`
- `proof-core/verify2-rs/src/step.rs`: `d37c3a27bc573637094a21c2eaffcdab8efe51763c9807658b0ebc5bbd2655e1`
- `proof-core/verify2-rs/src/table.rs`: `5f7f80c0a56872305a4602be639417e1a7d95866b2f1ce3581ab3ca65fcb873d`
- `proof-core/verify2-rs/src/verify.rs`: `41262fe42b9261692e81748e9acbe0333329cf8c7d953114beb88d16e8ee048b`
- `proof-core/verify2-rs/src/word.rs`: `bf0107c544e119738b4abbfce8b1395fc51a892e266a9c61dce8694ba125147b`
- `std/bytes.ode`: `290feafbc40bf78dfb2188b123ce8bb1ee247a60b34939d1ad0af24fbf3cbf3b`
- `std/int.ode`: `301fbc2ab68cd8417d527798102c4604d4775f8b35f89e2659cc1465e8244fd0`
- `std/vec.ode`: `4132b2de7406eb14c79072cb32efba5f6680eb94cd24ec2add1589c04126a260`
- `std/xxh64.ode`: `119617f139769a7efdd9f5d80a4a5a4fe3cd345ace5881a131bd2296b26d2e70`
- `paper/EXPERIMENTS/draft.py`: `b785ef2632843f6a74775facc2807e60812a588e4f6c8441323e5c65f5197f4d`
- `paper/EXPERIMENTS/workshop_pairs.py`: `e541e8054bc5aa56dd4eeb7ed51ffcc784d86b61b08dada4e5bdc867d64042a5`
- `paper/EXPERIMENTS/incremental.py`: `11b92035a46cf4e5810a99cb7cc482665a08371547ad7ae3e66fe561a39e97bd`
- `paper/EXPERIMENTS/tasks/codec_test.h`: `a916038272c2a7da02230e33c9d298b5dc9ff86cfd4556b719a8addf62539a63`
- `proof-core/statement.py`: `6e5a37a2626759cb80d672a74e4682fe5b85dc1bf61ec554f26cfb10ad185b2e`
- `proof-core/session.py`: `7a9a31e8508d60247a0cc6a35e0946ee29d76e9b326bffd5946339d4387ce243`
- `proof-core/DraftMain.lean`: `c55579d325725fbc66d1238877616363b12f1defa632ddaebbfa91665e5a681b`
- `proof-core/Core.lean`: `2c5cf9c8976a6f3bb7d577d83f848ea0962ab30678a2ebd68e29d660d9f5de9e`
- `proof-core/Reader.lean`: `def3040a31f6a8a7ec0edaa46ce3a304448a3185b654a0367ba2c47d1136e164`
- `proof-core/verify2-rs/workshop.rs`: `5ed316d8aed885065a7836ce1d12c89dc3937fc956297d3382deff12fd6ee2f2`
- `proof-core/verify2-rs/Cargo.toml`: `6f625fac48b0dec2b635461b58bbd12467f500e8ad379081ea77102d6a0a8b3c`
- `lang/elf_fixture.py`: `ca4487ec891b51ea7437e34f05abf7a7dd380e36fccad4a5b2b3f158f20f6e74`
- `lang/hl_alloc.py`: `6bc3d42673443eb3e05edd6001f227fabb6560dc521b7b00a3a7cb99ce7c6901`
- `lang/hl_ast.py`: `ce293bc65d583a96701ae2495370e6aa25fefcd387d338ddb4f35d4a9505cefa`
- `lang/hl_place.py`: `3d6fb73b11d4eb106b01c4ba9e942919cba90ec4fc60aee15608371fe6ac23e9`
- `lang/ode2_lower.py`: `61a2bb96ae5321acd00e475427568afa3c87e2c82865a8629b978f0cb39e3e14`
- `lang/ode2_ocl.py`: `8c74f440bc0a9e79e8b4162868c0eb0e645779530c2a6a6f2b99a558b782d2d5`
- `lang/ode2_parse.py`: `acb27a1740cb6af0674822dcaed68fa5a931a12a6fc6e07505e2f1ba5d8d50f5`
- `lang/ode2_proto.py`: `6dac10d4252ccba1045b9e120dd8a2ae4625f3d3342430e611c560fef0b9f5db`
- `lang/ode2_type.py`: `8b291186f8efe3a7ba73c2a25e21570a1121160547ab40f9418aa53667d3203f`
- `lang/ode_audit.py`: `171b8b5dde2743f1a930bda3fc4f040d3019d68f497f17c3dd0cb90ac14cdc94`
- `lang/ode_canon.py`: `c838ecb5261ce91e823e7b2949bb694392020f6e095111b223779297cec92d8a`
- `lang/ode_exec.py`: `d54e8de5fc8df0d7acea08cb5adde2b86e7f2694e85f02e90b8876092eae6c63`
- `lang/ode_exec_prove.py`: `ab545d39659c4dc8760291b0b80fdbc574f36586edd2eb04bfb9c9dfdc6e9af6`
- `lang/ode_hl.py`: `cc579778d405d2fa6ed556f569d7c4445913e6671d3edf25292652ddb76a9711`
- `lang/ode_lib.py`: `651c210ca3c36c0bf7aac0bef631e5f12d71aae0fbe66f543320ba9a616d7750`
- `lang/ode_proof_view.py`: `0b63606d6b6ba2cc15e8c624c980e86cb056b624695abd5cefb39a2befc073bf`
- `lang/ode_tool.py`: `e3e284d5df24abc0c913d7fc46dd0802e454912307f5ef43fafd2b72c11e206a`
- `lang/ode_unified.py`: `3f6a67afe3d67bbf5c5c8f44b4bef3ecc6f64bcd3811249eeab5abe301dcb53c`
- `lang/odec.py`: `338e1004c00ff631f580ad05f0093f177e463905cf6c91e13973334dc77061ca`
- `lang/refute_conc.py`: `7308e055ef53708d941bcf34d1700899eaf31f7575a974b888f8147c0d5888eb`
- `kcheck/kdecode.py`: `408d0747e87934a4ce3b1af65c7f4d9eeeefb5928d9ea030522e9d186b901a53`
- `kcheck/klin.py`: `e3c4ff8602295025b8828e1ac16011891fba38d9d884d5a26d522f41df904f25`
- `kcheck/kprove.py`: `0c706e9b4b8004a8df0adae28d902be6af6879aa308bb6c11c5b48e38b0508cd`
- `kcheck/ode.py`: `e900c9f796c4e4739bf36559919bf740429255a9e1b0b939c11446de6c4f00b1`
- `kcheck/varith.py`: `fc8702323a0ca6a43d742068d0d0e3b5ad035035f68496f44b1e4400d3365c6a`
- `core/asm.py`: `78c869d4dfc2e091bbd6b929620ddb608f03b41f85df1f955e73702a3a984441`
- `core/conc.py`: `9657be5ed880d5bbc75020e9580138188fc748fa7a1dd9246c48b2c862185f1e`
- `core/cross.py`: `56919737a783da9ef5610499c88c1c806c9c8ad0e719f0b4b426af2cf7d01862`
- `core/decode.py`: `540bcf2dc0111db8877a65a113a339fed15a8fc236dca098d64a1a713ee884e2`
- `core/decoder.py`: `4b4c70db696da906592e51f5f6e1d158f9d758e1d88947895f9aa1ef882db271`
- `core/encode.py`: `860b97e20c7f9479bc09f20e1d8d27a879865e456574c68babdb5e186ee1b453`
- `core/table.py`: `4c9d1ad0b8e13eef90098bc4d96b70d3d626713251b52bdefd2576a8620892af`
- `arm64/asm.py`: `f5b24e7d86684c8dade4745bb0d4f57679e31dc9dd2dcd9efe600e6ed8016e40`
- `arm64/cross.py`: `97b0f679a95472ac909a69eddaa280a309d4f9f0e9172a2b626cfd4af9cb4de4`
- `arm64/obj.py`: `32651aa62996db87b3fdd0e96ebf19f8dd27ff3da05a344d3fc2eed41a1bc527`
- `arm64/word.py`: `413578d38a5a405f47c1800149fede13ef64dddfbea9c3432f67fe229887d13d`
- `advice/calibrate.py`: `a9290efca781dfca802a3e5c357b5bd0e4378a741814c0dfc3e136855f676fb4`
- `advice/estimate.py`: `caae3e0796f482d400ef9669526ea7dcb50f99ce7bdbf428572a45f4e561a89e`
- `advice/extract_uops.py`: `5077e46dbfc2a55cd91d56e4afe26fe4aa52d8ff3846b429e7cbf7f35f53629b`
- `advice/pmu_validate.py`: `ececd64eb1405d0b62c5fc622cbe674f41fbae53a393409ffaed42be3da8b00b`
- `advice/pmu_validate_arm64.py`: `82a1096591cd3a549e95815387575751914a9f315595c48291809c8d2b97f0a0`
- `advice/uica_sim.py`: `36d778db7ea464d8986186a78248c55505f739d9d381696ce84780406f81e352`
- `proof-core/.lake/build/bin/odespec`: `aa6b165090295dee882512eae55aa60e8d95e85eccf0ac0259fcd63f9a51c157`
- `proof-core/.lake/build/bin/ode-draft`: `9124cd4c0dd798b743b7d5afe1cff781244c58f83f0ba2c481e336e608b4757e`
- `proof-core/verify2-rs/target/release/ode-draft2`: `fa5f3f925756b37702029d0bd3bebeff3c83b3c3d79a4376e4c0f8be6c6d9313`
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
- `paper/EXPERIMENTS/tasks/radix64_crc.json`: `79c28d5ac7d0033be5c9a181ca6161d64c01414c47c5cc544b8de31cf48d0d88`
- `paper/EXPERIMENTS/tasks/radix64_crc_spec.ode`: `3b77f6d230584ffaa52afd24dc2be994bbc3052f0262c547872a5a789d7f8cba`
- `paper/EXPERIMENTS/tasks/radix64_crc_reference.ode`: `80fc6f162bd941d893e80377fa841b9dda0bda47f5cc1871815a9c6bb50f02c0`
- `paper/EXPERIMENTS/tasks/radix64_crc_native.c`: `4e57e3b2ed10fdb22abe3dbe1768190861eee359a638cc08a465e619db28083f`
- `paper/EXPERIMENTS/tasks/base64_decode_spec.ode`: `2558f9021af9dc399b4b02a7c5058e9b76ec6513ff0cc09006e2794e3787663e`
- `paper/EXPERIMENTS/tasks/ustar_file.json`: `bc26b9218d1924ad7b4060ab16aaf3fa1ce799d98f816035f2109788b3852d31`
- `paper/EXPERIMENTS/tasks/ustar_file_spec.ode`: `73a3811f5b16eb1ddd0fdb971cea311d86e5c2eac88d257049d42d57e7f11a19`
- `paper/EXPERIMENTS/tasks/ustar_file_reference.ode`: `85c535f5ceec7a7f258bb3d5187ce5fbf1cdd226214f642132b93c5d6431cb8e`
- `paper/EXPERIMENTS/tasks/ustar_file_native.c`: `4495d1238f4135c6a2d9c2b40129549845c8bac2004a47fa2f33ff043feea4cb`
- `paper/EXPERIMENTS/tasks/zlib_stored.json`: `ee3cbfcfbc9b22baee209e864cf2b21bb7e557ce37db764aeefa475090a1d51d`
- `paper/EXPERIMENTS/tasks/zlib_stored_spec.ode`: `1a208231df9c6276af90c8e547e012566810773a083f023757d2b8e8c1d40bce`
- `paper/EXPERIMENTS/tasks/zlib_stored_reference.ode`: `e9ecff128664778238a69416e59039f04a5c6ce3a4504a1aab43cb4adad7a9e4`
- `paper/EXPERIMENTS/tasks/zlib_stored_native.c`: `1c5aa94d2a676b58215e408941b1744b4be974c7523c95d82e9b35435869fd8b`
