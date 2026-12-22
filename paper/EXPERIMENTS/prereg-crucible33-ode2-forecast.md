# Crucible 33: does a simulator help an author ship faster verified code?

Suppose a proof reader spends most of its time in a small helper. Cutting the helper's latency may help. Calling it less often may help more. We will give two authors the same working program and the same assembly listing. Only one sees a prediction of what an entire call costs, including its helpers. Each author chooses the implementation to deliver. The deciding measurements come from hardware.

## What the authors build

The first five orders are for [components of a proof reader](../../examples/reading/README.md). They use a slice of at most 65,535 bytes. The last is the [existing compression entry](../../blake3-accord/kernels/block.ode) of a hash library. Each row names a function the recipient can use and a reason to measure it. The task files pin the exact orders, not just these descriptions.

| Task | Function | Work that can change |
| --- | --- | --- |
| [Line end](tasks/line_end.json) | Find LF or the end of the slice. | Early exits and long scans. |
| [Decimal](tasks/decimal_word.json) | Read a decimal word without wrapping. | Digit checks and a dependency chain. |
| [Hexadecimal](tasks/hex_chunk.json) | Decode one to four pairs of hex digits, or return 2³². | Branches and repeated calls to a digit helper. |
| [Spelling](tasks/contract_spelling.json) | Recognize the exact base-32 spelling of a 256-bit identifier. | Fixed-length validation and errors at different positions. |
| [Cancellation](tasks/cancel_pair.json) | Check a pair of small integer rows for a contradiction by addition. | Two adjacent bytes per term and a reduction over coefficients. |
| [Compression](tasks/blake3_block.json) | Transform the chaining value, block, counter and control into all sixteen result words. | Seven rounds of SIMD, scheduling and register pressure. |

The recipient still has to compare the actual digest and establish the source of the premises. These are parts of a verifier. The C and Rust programs are test and measurement tools.

## Assignment and intervention

The [preset](suites/crucible33-ode2-forecast.json) fixes six tasks, two models, x86-64 and AArch64, two waves and two workflows: **48 matched pairs, 96 fresh sessions**. A pair has the same task, model, ISA and wave. The repetitions are not new tasks. Models are `openai/gpt-6.2-astra` and `openai/gpt-6.2-sol`. No prior candidate, other session, external timing, or test oracle goes into a prompt. Both see their own target-specific practice index and can retrieve files with `LOAD`. Both start from the same numbered, working High-Level Ode source, not an empty file. They are told that an identical implementation earns no speed improvement.

- **Listing.** `ASM` returns the generated assembly and register listing. `PROVE` checks the chosen helper or entry. It is not a delivery.
- **Forecast.** The same interface, plus the starting forecast and a fresh forecast after `PROVE` of the entry succeeds against the selected contract. The display includes cycles by case, calls, instruction counts by function, traffic and estimated bottlenecks. Both seats pay the same simulation work for an identical entry query. Only this seat sees its result.

Both can inspect examples with `PROBE` and edit or replace the file. The first successful `SUBMIT` is final. Neither the harness nor the analyst chooses the candidate with the best forecast. The comparison estimates the effect of *offering this feedback*, not of a particular author reading or following it. Count requests, actual forecasts, changes of machine code and retained original implementations separately.

The [scheduler](workshop.py) uses the seed in the preset. Hash the newline-separated seed, `seats`, model, target and task ID with SHA-256. Use the low bit of the first byte to reverse the listing-first order in wave one. Reverse the seats in wave two. Sort pairs within each wave by the digest of the seed, `queue`, wave, model, target and task. Start the pair at a common barrier. Drain wave one before starting wave two. There are 12 workers and 24 tool slots. No shared proof cache between sessions. The model effort is medium, temperature 0.2, up to 32,768 tokens per reply, no hedging.

Each session has 360 seconds from before the first prompt through both audits and native tests, including edits, model and tool waits, and optional examples. Stop admitting work at the deadline; let an admitted tool finish. A miss, late answer or voluntary stop counts as 360 seconds and no timely replacement. Report any service or storage incident. No reruns for credit. Stop new paid requests at $400 of recorded candidate API charges; concurrent requests already in flight may finish. Report actual cost, including misses, separately from preflight and review. If the spending guard intervenes, report coverage and treat the comparison as partial.

## What counts as a delivery

Rehearse all twelve starts with fresh proofs, independent contract IDs and matching hardware. The chosen ID comes from the buyer, never from the submitted object. Require High-Level Ode, the correct target and C ABI, full coverage, the embedded certificate, acceptance by Lean and Rust and a passing native comparison on the target. Both verifiers use a common front end. Native examples are tests, not proofs.

After both waves close, [rebuild each selected program](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_receipt.py) from source with proof reuse disabled. Reconstruct the five orders from the mathematical module and signatures, and use the existing two orders for compression. Check the received object against the chosen order with both readers, the exact proof records, byte identity with the fresh build, and refusal of a wrong ID and an empty proof. A discrepancy stops measurement. Preserve the original score. With **no timely delivery** the existing program stays in service for the execution comparison; it never counts as a successful assignment.

## Forecast and measurement

[Workloads](forecast.py) fix two disjoint sets of eight calls per task. Both seats see a description of the same practice cases. Only the second set goes into the hardware verdict. Cases have equal weight. The reader tests include length and placement variation, successes and errors. Compression varies all inputs. These are deliberately small hot workloads, not samples of an entire application.

The simulator follows the exact decoded instructions in order on each example. It counts calls, models overlapping memory dependencies by byte and schedules one invocation at a time with hot data and correct branch prediction. It does not predict the time to call the code from the measurement loop, cache interruptions or branch misses. Stop after 32,768 modeled instructions per case. If a case exceeds that work budget record a missing forecast, not a smaller cost. Check the interpreter's output against the example. A different answer is a fault to investigate. Seal the original object digests and all evaluation forecasts before any delivery is timed. No fitting to these results.

Use the pinned Linux runner under the benchmark lock. Compare the `zen5` forecast on AMD Zen 5 and transfer the *same* x86-64 deliveries to Intel Ice Lake using `icelake`. On AArch64 use `ampere1` on an AmpereOne virtual machine. The native proof-delivery tests also run on Apple Silicon. Clock preflight found hardware cycle counts on both x86 processors, but not in the Arm guest: on the latter report elapsed time for exploratory rankings only. Do not turn time into cycles using a nominal frequency. A missing platform is a gap in coverage, not permission to change machines after seeing results.

Use `bench-hashes` revision `d4c88a44ad51f855fbdfd9569e3db0482dc14655` for [all clocks, load checks and decisions](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_clock.rs). Each architecture has 6 tasks × 2 models × 2 waves = 24 pairs. The [driver](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_bench.py) adds the starting code to each pair to measure 24 triples. In each of eight placements it uses the same text start within a page for all three members, checks the actual loaded bytes including helpers, and compares every output before and after timing. Measure twelve batches targeting eight milliseconds per batch, each repetition making all eight calls. Use all six permutations of the three processes followed by the original and reverse orders. Reject the whole triple if any process has a busy load window. Admit at most three attempts per placement; otherwise stop that comparison. Preserve all rejected readings. Compare each of the three seat pairs across the 24 assignments on each processor with `summary::discoveries` (50 per mille for both false discovery rate and practical margin). Retain the paired wall and cycle ratios. The measurement is for the whole workload including the same calling loop, not a subtraction of an estimated harness cost.

## Questions fixed before the first candidate

The [scoring code](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/forecast_score.py) separates these questions. Zen 5 is the primary machine. Ice Lake tests transfer of the same programs. Arm guest results are exploratory. Report the three machines separately.

1. **Absolute accuracy.** For each distinct replacement image and entry offset within a task, compare the predicted mean cycles to the arithmetic mean of its measured cycles per call across placements and occurrences. Report median absolute percentage error and counts within 10% and 25%. Report starts separately, with coverage and missing predictions. The operating target is median error at most 25% on new images. No absolute accuracy result without a cycle counter.
2. **Ranking.** For pairs with two timely deliveries and different executable images, compare the predicted direction to the geometric mean of the measured cycle ratios. Use wall ratios for the guest. Exclude ratios within a factor of 1.05 in either direction from the directional fraction, and count them separately. Compare against the direction from *dynamic instruction count alone*. Give ties in the predictor half a hit. A useful signal should beat both half credit and instruction counting. Also report changes from each start separately. Small denominators remain descriptive.
3. **Does the offer help?** Include all 24 assigned pairs on each machine. Use the log of forecast-seat over listing-seat elapsed time, averaged over paired placements. Treat identical executable bytes at the same entry offset as an exact tie, regardless of timing noise. Exponentiate the mean log ratio. Smaller than one favors the offer. Show every task, counts faster, level and slower, time to delivery, costs and code and proof sizes. For the primary comparison flip the sign jointly for both waves of each task and model. The 6 × 2 blocks give 2¹² = 4,096 orders. Enumerate them and report the two-sided fraction at least as extreme as the observation. Look for a reduction of at least 5% with a fraction at most 0.05. Neither a near tie nor a small sample establishes equivalence. Order effects and shared service load can matter.

Report which deliveries would improve the starting library and what happened on the hard cases, even if the offer does not help. This run measures improvement of existing code, not authorship from an empty file or independent authorship of callers and suppliers.

## Pinned inputs

`workshop_inputs` binds assignment order, every initial message and all available practice files.

<details>
<summary>BLAKE3-256 digests in hexadecimal</summary>


- `workshop_inputs`: `c18283adabdfda114558a5e023ac22341b195ae2abfe7c10901b70998fa00a21`
- `paper/EXPERIMENTS/suites/crucible33-ode2-forecast.json`: `a64149be64b40649bd7caba6ed0149ffa363a44eaf00cda60ba1b5e03bad3e34`
- `docs/QUICKSTART.md`: `6579fe960325a84619f275199a3fe0422433c01b7e26c7d6ae9c295e7c27cb65`
- `core/x86.tab`: `4db6fbc7c74ac40971e7f1212484972ef1e4088e1425affa6b97c5600ca46323`
- `arm64/arm64.tab`: `08cb3ee65341f1f1478ac55259f0648716380771011fea77fb4094c8af1bf5f7`
- `paper/EXPERIMENTS/run_suite.py`: `0e1cbdf1a04172a0fe8be8ec8420a04eb29eeb909566a6e2611b1b498f6a1119`
- `paper/EXPERIMENTS/workshop.py`: `e63235c19ee06ac7e346bfd8354923c5466430a58efdcd0cd46be455de26c6e7`
- `proof-core/prove.py`: `3d955c9a2bce754d35699e9a318e023147c08ea48b3fd88f77855cb1919b93c7`
- `proof-core/proof_cache.py`: `62409842de36b83b08d7c8e935e516015943bb69816e8fa10fe976894d30eeb4`
- `proof-core/.lake/build/bin/odeverify`: `f09d2719e91f6e75bdb8d3186e71cd0b229dfb5adcf6412877b34869557ee8fe`
- `proof-core/.lake/build/bin/odeprove`: `e44b633a5832a7507a49c1f1c5bdba4520a78254358ab8c0ed82575eab02d4fb`
- `proof-core/verify2-rs/target/release/ode-verify2`: `dcba0a67fb8148876ccf7cb3d40ed5dddce386907eebf2816f558b8235123be1`
- `proof-core/verify2-rs/Cargo.lock`: `a5bc8d3914e471135f2789436f487b0056c88b18e73ba41891c3a55b99a17e8f`
- `proof-core/verify2-rs/src/arith.rs`: `6c3dbf9b2f74012a7efbea33bde3273a34ec82b251b4b41baa17eae5b8f0a76a`
- `proof-core/verify2-rs/src/calls.rs`: `7ea903014f4655a91a23e1d50a5d30bdd624a714c02a95f201dd85c47416b871`
- `proof-core/verify2-rs/src/exec.rs`: `703347c84e6aa58e45e0f8a53482b77232fb9651c732d6051d94dc139aa1210e`
- `proof-core/verify2-rs/src/exec_read.rs`: `7175497a5e92038b5fc17307ba911486843ed825bf71c31712948b239e6265dc`
- `proof-core/verify2-rs/src/expr.rs`: `9def00b150bbc685b9c89d036663ec87cbd30a9ee736874041a7d1ecdf913ac9`
- `proof-core/verify2-rs/src/main.rs`: `28bf0637b1e6b824fa60b711693bb25d4c9bedf9c6ca134af85911ae70b8575b`
- `proof-core/verify2-rs/src/parser.rs`: `e5f6cffa6dedc2d11a238443879525aaa6816c1f586eb98f8b4819d89ea09cf5`
- `proof-core/verify2-rs/src/state.rs`: `80834720d2510134e00969e10a011b29ea9cb3f594947235bc42887f0aa0d637`
- `proof-core/verify2-rs/src/step.rs`: `a5b5b1699aef85d038b0970f978c9c529c0dc61452026dec3aa16b4374cba243`
- `proof-core/verify2-rs/src/table.rs`: `5f7f80c0a56872305a4602be639417e1a7d95866b2f1ce3581ab3ca65fcb873d`
- `proof-core/verify2-rs/src/verify.rs`: `d108aec9abfaeaebdfa5abff16a64fc62abc2469b8dc3d546279820e750fa72e`
- `proof-core/verify2-rs/src/word.rs`: `9873abf299db9a64876c44247fb86cf40ae4dd19993b69c1cb0e2f0a23e268cc`
- `std/bytes.ode`: `290feafbc40bf78dfb2188b123ce8bb1ee247a60b34939d1ad0af24fbf3cbf3b`
- `std/int.ode`: `301fbc2ab68cd8417d527798102c4604d4775f8b35f89e2659cc1465e8244fd0`
- `std/vec.ode`: `4132b2de7406eb14c79072cb32efba5f6680eb94cd24ec2add1589c04126a260`
- `std/xxh64.ode`: `119617f139769a7efdd9f5d80a4a5a4fe3cd345ace5881a131bd2296b26d2e70`
- `paper/EXPERIMENTS/draft.py`: `b785ef2632843f6a74775facc2807e60812a588e4f6c8441323e5c65f5197f4d`
- `paper/EXPERIMENTS/workshop_pairs.py`: `e541e8054bc5aa56dd4eeb7ed51ffcc784d86b61b08dada4e5bdc867d64042a5`
- `paper/EXPERIMENTS/incremental.py`: `11b92035a46cf4e5810a99cb7cc482665a08371547ad7ae3e66fe561a39e97bd`
- `paper/EXPERIMENTS/tasks/codec_test.h`: `2dfbfed8f8d25a533b86d589d24bc7206e2eb9a15a2863d824508863595d00b2`
- `proof-core/statement.py`: `850ee2af9b405983bf21ad4233362425a209ef98f92a0fbe9b2dc183d57b9d13`
- `proof-core/session.py`: `d08f46c9ed6712c80228243fb71d9fec8965c1abf6e70808322d931d79e0d271`
- `proof-core/DraftMain.lean`: `c55579d325725fbc66d1238877616363b12f1defa632ddaebbfa91665e5a681b`
- `proof-core/Core.lean`: `15f2956f3bf873a3e6098ec535899ba04b9b1821658340f2728a4ad7b2a9497a`
- `proof-core/Reader.lean`: `d7dd5c8bf36f2396afdc1c3435f1ac1cb65a34d96d8b53e733d7528fbbf4e8de`
- `proof-core/verify2-rs/workshop.rs`: `cc694f3baa1e6cae6931a1924882ddf699f2e044c6fafd22d65b9ede20ac9963`
- `proof-core/verify2-rs/Cargo.toml`: `6f625fac48b0dec2b635461b58bbd12467f500e8ad379081ea77102d6a0a8b3c`
- `lang/elf_fixture.py`: `e15acbc37707fbbc858d7747fbce9c7843f37fc54d53cc3174237909958cdf09`
- `lang/hl_alloc.py`: `78059f3d180fc6951fe84422afda22f25e2c4435b944d308289bb49be305630f`
- `lang/hl_ast.py`: `faac36f530a25b38fc6287d7ef828b7946b1c49bd724f419c5854a18134a30f8`
- `lang/hl_place.py`: `90bc58f84b04c2a781b6bcc8f128283db2cdbf99b8a49d780684a3317a8169f3`
- `lang/ode2_lower.py`: `f16a5e74736bf5eef251364223feca7056f58fb526f907b5efd973edac160ed0`
- `lang/ode2_ocl.py`: `f4695f2997adb901211b4ade5993fca3f36f9e1b2d558ec4ca1ec8e8dd79e651`
- `lang/ode2_parse.py`: `2fcc528eff58fcfb7767068b6fd31980403ab69956f7d200ef70091ce270f2bf`
- `lang/ode2_proto.py`: `848cb1f00f28ad7e48984ac349c510756fffc96d7d995e28fb833add042fdec4`
- `lang/ode2_type.py`: `92fc1109719687b502b2c3fcc3a4f3c4a497956f72bcf6c5617ce1b37008f09a`
- `lang/ode_audit.py`: `566116abfbda4cd8a4c30b84bbb12c34fedd9844bc40d8d2e55f1353e0922a2e`
- `lang/ode_canon.py`: `89fa58e72cf59d1aeb5f9c91a0d4221774423c1b1c24a28ad3484fe57d17e4d5`
- `lang/ode_compose.py`: `b8b4c7eeb0b90c92f44f80d34cfc8243ae495c0d4b05bcf4add3441c3ca86b3a`
- `lang/ode_exec.py`: `3044724e2226048cdf18ece2e04da34f4e2fd4e58ed79f67829a32c40a86baa5`
- `lang/ode_exec_prove.py`: `0522a52c64d22cdfd7834418117b4dada8ff6acaf933149f48f7e325603e98c5`
- `lang/ode_hl.py`: `89da7dc6af26988aea19df2e27b4111dfdc11575a818fc98e7e3f0830bbec7aa`
- `lang/ode_lib.py`: `651c210ca3c36c0bf7aac0bef631e5f12d71aae0fbe66f543320ba9a616d7750`
- `lang/ode_link.py`: `9012553d169c8955fe751b63a539bf08e3c780990c3b90e3988f815e290afcb6`
- `lang/ode_proof_view.py`: `0b63606d6b6ba2cc15e8c624c980e86cb056b624695abd5cefb39a2befc073bf`
- `lang/ode_tool.py`: `c40c6d9811625a87c3cdb9c130f749b4a96a13186be228827b3ded459d0a9f68`
- `lang/ode_unified.py`: `fb2ec7acc0b55b97dd57103d392557213f57a130cad7ded56a0b8d94a7a35bd2`
- `lang/odec.py`: `338e1004c00ff631f580ad05f0093f177e463905cf6c91e13973334dc77061ca`
- `lang/refute_conc.py`: `4ff5135c6bea4f4d3726135ae4d8163ac7a61d4a93c59e20ec923a88ad81bf6c`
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
- `advice/estimate.py`: `f1372cad2dea7e5623149fa32847724453b3a67d0f4fa50a101c59bdba8beb66`
- `advice/extract_uops.py`: `5077e46dbfc2a55cd91d56e4afe26fe4aa52d8ff3846b429e7cbf7f35f53629b`
- `advice/pmu_validate.py`: `ececd64eb1405d0b62c5fc622cbe674f41fbae53a393409ffaed42be3da8b00b`
- `advice/pmu_validate_arm64.py`: `82a1096591cd3a549e95815387575751914a9f315595c48291809c8d2b97f0a0`
- `advice/uica_sim.py`: `85f4ed97a0676cfbdbbdbe5fb438020ab4a3672161bac5e947028aae2a65af8d`
- `proof-core/.lake/build/bin/odespec`: `bdb8c73de91503ccd5b469d017d395761ddd023642a23e609463005fcb5031cd`
- `proof-core/.lake/build/bin/ode-draft`: `057afcab5a1f1fab0f0d3cf338ba48b6b4c90253525ad85a54ca31d83a57592d`
- `proof-core/verify2-rs/target/release/ode-draft2`: `a99bdffa39ff37986f652ecfd265903a9f3555160777dadf803032d12d74bb40`
- `paper/EXPERIMENTS/forecast.py`: `71bf0f62e26d07315f288b63754a5b064bb564b320ab8e7a706f997dd83d8099`
- `paper/EXPERIMENTS/forecast_receipt.py`: `f10d3538a38fbcae83b83d31c77d16ee4c03f3c08391918be980517699f5795a`
- `paper/EXPERIMENTS/forecast_bench.py`: `dde1f6b3502c85d095483f607f29f6d0d11d736a1afb0010c8501fb7bb435f89`
- `paper/EXPERIMENTS/forecast_clock.rs`: `bb3612f902ba0fbe9de01f5b4215258df2a71c752f54dae6754d8805ab132e10`
- `paper/EXPERIMENTS/forecast_score.py`: `5399d8a8e90d9b8a9bac5f61261e75627c29736c2616f5e0b565c8b04746f96a`
- `blake3-accord/kernels/orders/x86_64/gmea4ewtuecss5n6wg4ma6n7k7afftljzj5jd4megepzhwxkq53a.ocl`: `33080e12d3a1052975beb1b8c079bf57c052cd69ca7a91f184311f93daea8776`
- `blake3-accord/kernels/orders/arm64/uupg6t5g2mm3elt5v4no4dnxnk6fs3kkowr7i2ul7tv5bswo376a.ocl`: `a51e6f4fa6d319b22e7daf1aee0db76abc596d4a75a3f46a8bfcebd0cacedffc`
- `advice/arch.json`: `39855bb5258787869b343c12e580a50af1a326e9cedc0f1a8fd706ad4b17a4b3`
- `advice/uops_ports.json`: `51b112b6cf5550adf1504c2ced540bc6eedef232f9fb67e968e258bd4a1f2881`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-astra.json`: `dc9eed9e169ebb99f9985177bc2ff57809c34267c95905834cf316a97b6f7cc3`
- `paper/EXPERIMENTS/experience/v5-ode2/gpt-6.2-sol.json`: `32550faca250bfcbf43bc06d16c3589fb068628e660a9e30c88457c57fbd77a0`
- `paper/EXPERIMENTS/tasks/line_end.json`: `29aefb7ff5416a3c78d67db2024b9a0e4eef26a77cf65b2eeaa883836354d7e9`
- `examples/reading/records.ode`: `a357002a976c8289db444f5eb90b3da1feba6c4908a506686b0e9ae82c16cf5b`
- `examples/reading/line_end.ode`: `a7f6076548e22d9769ed17ea272c7161fbcc8477a9742470426c8eb91fae6502`
- `paper/EXPERIMENTS/tasks/line_end_native.c`: `2a0de722300ef101c9cd7f07be5f0d5a2fc17bb4d13b7a6aae72e8db91887915`
- `paper/EXPERIMENTS/tasks/decimal_word.json`: `1d8cbb7ce77f16bfdaaf2bf167671ebe6f08b71f391ffe4e0698940da3ece48d`
- `examples/reading/decimal_word.ode`: `76882f2d16812716c66e6405b4a1acb5f725218ae753d091569541e3e98cb8a1`
- `paper/EXPERIMENTS/tasks/decimal_word_native.c`: `29d34fb7a15245246226bffe56a2f5ad666680aca52c2e26867fa755c4e4eded`
- `paper/EXPERIMENTS/tasks/hex_chunk.json`: `c52ad5c872acccc55d03c1a08746db78ea33f8398e879d9972d77ec30a2786f6`
- `examples/reading/hex_chunk.ode`: `0f8669fce9314ca7165cca9fb23e15c523733fcaecfecbd9f690410dc26e8705`
- `paper/EXPERIMENTS/tasks/hex_chunk_native.c`: `bcf63853efabba664a32e50d2df8f8f8525610e9a6f2896e2779758ccd2da0f7`
- `paper/EXPERIMENTS/tasks/contract_spelling.json`: `cd0c99c3c76b170994a9f9ee1ea88cd2961a4c629b95acec21f60d5dcbeab6d5`
- `examples/reading/contract_spelling.ode`: `8fefb1d896f4e31f6b53b547a8f4e93c7c0952f17af8420c82d0cb4360d5f12a`
- `paper/EXPERIMENTS/tasks/contract_spelling_native.c`: `03670356afc2f412fcaf971cb1682faaf8b56ec5ca681046ddd8a017bdae7644`
- `paper/EXPERIMENTS/tasks/cancel_pair.json`: `7c1d6fc0955e76e0128a51373d29f14bd9f85cde1824495d512943b34ea3d930`
- `examples/reading/cancel_pair.ode`: `43bb43ea30572f8a004a6eb52a01d0c5c5d20896ace45fa90204b93a1d7f7d5f`
- `paper/EXPERIMENTS/tasks/cancel_pair_native.c`: `2c44c1f14c16554dfc3b09aa70f00720f7a7858956dc222081785b9d414473a2`
- `paper/EXPERIMENTS/tasks/blake3_block.json`: `ca82aacd8e15986b142f9464d978ae07822ac29e068f6e4df13e2b92ae9025af`
- `blake3-accord/kernels/block.ode`: `6c2655650c35096ba948bcb74c86e28ec33f704ddcbd29e31c9a2418890f5838`
- `paper/EXPERIMENTS/tasks/blake3_block_native.c`: `ee923e140e213a13b88457ace05c43e191a3da35b0ae99e5b86146ed31ad7358`

</details>
