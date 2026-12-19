# Proof-Carrying Instruction Decoders (`arm64-decode-check` & `x86-decode-check`)

This directory compiles and verifies two standalone, zero-libc, cross-ISA ELF64 `.text` decoders
covering the complete machine tables of Ode (`arm64/arm64.tab` and `core/x86.tab`), each paired
with an independent Lean 4 soundness receipt anchored directly to the live `.tab` file.

## What Carol receives

Each row lists the source file or linked executable, its role, its cross-ISA Accord contract ID,
and its processor feature requirement.

| Artifact | Role | Cross-ISA Accord contract ID | Machine needs |
|---|---|---|---|
| `arm64_decode.ode` | Single-word 32-bit AArch64 decoder (`arm64_decode_word`, all 77 rows of `arm64/arm64.tab`) | `xnm6bewo4nsvaha3tyegkznjlycl3nrwtrykxkphy4lqaff5ttqa` | `none` |
| `arm64_text_gate.ode` | Whole-ELF64 AArch64 `.text` decoder, feature filter, and branch-bounds gate | `iaocpbx7wdvgo3mctibskuvrqth3bkrfoir4evsod57zokwfsjua` | `none` |
| `arm64-decode-check` | Standalone static Linux ELF64 executable reading `POLICY \|\| ELF64` (`<= 1,769,472` B) and writing `"1\n"` or `"0\n"` | `jghzchugh2zciwcf2vy7mj4jr3q36esnincy6fbvynfbyhrpqsuq` | `none` |
| `x86_decode.ode` | Single-instruction variable-length 1..15-byte x86-64 decoder (`x86_decode_one`, all 184 ways across 119 rows of `core/x86.tab`) | `zbkq7szkudeuyyvr5u6jqn4w5medvmk6yphrhktji5w2326n6qsq` | `none` |
| `x86_text_gate.ode` | Whole-ELF64 x86-64 `.text` decoder, feature filter, and relative branch/call bounds gate | `fmmkdxyhvk6xlnhhboukiyqfjluyqkrapshefmewckvlrpwgur7a` | `none` |
| `x86-decode-check` | Standalone static Linux ELF64 executable reading `POLICY \|\| ELF64` (`<= 1,769,472` B) and writing `"1\n"` or `"0\n"` | `r3vatnatb7yoesjzqmknxpsyzq32i5afhnhqeedi4s7yczy665fq` | `none` |

Inputs longer than `1,769,472` bytes fail-stop with exit status `1` and empty `stdout`.

### Policy byte (`stdin[0]`)

- `arm64-decode-check`: `'0'` base AArch64 (`needs=none`), `'1'` `+sha2`, `'2'` `+sha3`, `'3'` `+sha2+sha3`.
- `x86-decode-check`: `'0'` base x86-64, `'1'` `+sse41`, `'2'` `+avx`, `'3'` `+avx2`, `'4'` `+avx512`,
  and `'5'..'9'` add `+sha` to the corresponding tier `'0'..'4'`.

## Independent Lean 4 foundation (live `.tab` anchors)

Every exported Lean 4 theorem in both receipts depends strictly on `[propext, Classical.choice, Quot.sound]`,
with no omitted proofs and no raised heartbeat limits.

### AArch64 live-table receipt (`arm64/arm64.tab`)

- `Arm64Tab.lean` & `Arm64TextModel.lean`: parse `arm64/arm64.tab` at receipt time
  (`checkTabText_sound`) and prove over all `w < 2^32` and all 77 rows: soundness & completeness,
  pairwise disjointness (`rows_pairwise_disjoint`), decode-then-encode round-trip
  (`decode_encode_roundtrip`), and `arm64DecodeVerdict_sound_of_tab`.
- `DecodeEval.lean`, `Arm64DecodeDefs.lean`, `Arm64DecodeBridge.lean`, `Arm64ExecBridge.lean`,
  `Arm64DecodeExec.lean`, `decode_receive.py`: bridge all 14 word equations and all 25 executable
  equations to `Arm64Tab`/`Arm64TextModel`, link native `decode-receipt`, run `Ode.verify_all_sound`
  and `Ode.SoundExec.verifyExecBytes_sound_closed` against live `arm64/arm64.tab`, and refuse
  53 negative controls per ISA (106 total).

### x86-64 live-table receipt (`core/x86.tab`)

- `X86TabData.lean` through `X86Tab.lean`: parse `core/x86.tab` at receipt time
  (`tabMatchesX86Tab_sound`) and prove universally over all variable-length byte streams and all
  184 ways (18 Literal, 26 EVEX, 27 VEX, 113 Legacy):
  1. Soundness (`x86_decode_sound_of_tab`): every nonzero result identifies a valid encoding in `core/x86.tab`.
  2. Completeness (`x86_decode_complete_of_tab`, `x86_decode_zero_iff_of_tab`): every valid encoding
     of any of the 184 ways decodes to its exact `(rowId, wayId, need, length)`.
  3. Prefix-free agreement (`x86_decode_prefix_agree`): no two distinct ways or byte lengths match
     at the same offset.
- `X86TextModel.lean`: defines declarative `ValidX86TextElf` (ELF64 `EM_X86_64` header, unique
  `.text`, zero extra `SHF_EXECINSTR` sections, inductive variable-length `1..15`-byte `TextDecoded`
  partition where every instruction uniquely matches live `core/x86.tab`, feature-policy compliance,
  and in-bounds `rel8`/`rel32` branches and `ET_EXEC` calls) and proves `x86DecodeVerdict_sound_of_tab`.
- `X86DecodeDefs.lean`, `X86DecodeBridge.lean`, `X86ExecBridge.lean`, `X86DecodeExec.lean`,
  `x86_decode_receive.py`: bridge all 24 `x86_decode_one` equations and all 44 `carol_x86_decode.ocl`
  equations (sharing `f0..f23 -> f6..f29` via `DecodeEval.Value_rename`), link native
  `x86-decode-receipt`, run `Ode.verify_all_sound` and `Ode.SoundExec.verifyExecBytes_sound_closed`
  against live `core/x86.tab`, and refuse 85 negative controls per ISA (170 total, including live
  mutations of `core/x86.tab`).

## Running the cold dual-ISA suites

```sh
ODE_PROOF_CACHE=0 python3 examples/decode/test_arm64_decode.py
ODE_PROOF_CACHE=0 python3 examples/decode/test_x86_decode.py
```
