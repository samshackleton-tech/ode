# Proof-Carrying AArch64 Decoder & Standalone `arm64-decode-check`

This example compiles and verifies a standalone, zero-libc, cross-ISA AArch64 instruction decoder
covering all 77 instruction rows in `arm64/arm64.tab`, together with an independent Lean 4
soundness receipt anchored directly to the live `arm64/arm64.tab` file.

## What Carol receives

| Artifact | Role | Cross-ISA contract ID | Machine needs |
|---|---|---|---|
| `arm64_decode.ode` | Single-word 32-bit AArch64 decoder (`arm64_decode_word`) | `xnm6bewo4nsvaha3tyegkznjlycl3nrwtrykxkphy4lqaff5ttqa` | `none` |
| `arm64_text_gate.ode` | Whole-ELF64 AArch64 `.text` decoder, feature filter, and branch-bounds check | `iaocpbx7wdvgo3mctibskuvrqth3bkrfoir4evsod57zokwfsjua` | `none` |
| `arm64-decode-check` | Standalone static Linux ELF64 executable reading `POLICY || ELF64` from `stdin` (`<= 1,769,472` B) and writing `"1\n"` or `"0\n"` | `jghzchugh2zciwcf2vy7mj4jr3q36esnincy6fbvynfbyhrpqsuq` | `none` |

Policy byte (`stdin[0]`):

- `'0'`: base AArch64 (`needs=none` only)
- `'1'`: base + `sha2`
- `'2'`: base + `sha3`
- `'3'`: base + `sha2` + `sha3`

Inputs longer than `1,769,472` bytes fail-stop with exit status `1` and empty `stdout`.

## Independent Lean 4 foundation (`arm64/arm64.tab` live anchor)

Seven standalone Lean 4 modules anchor both `arm64_decode.o` and `arm64-decode-check` directly to
the live `arm64/arm64.tab` file on `[propext, Classical.choice, Quot.sound]` only:

- `Arm64Tab.lean`: parses `arm64/arm64.tab` at receipt time (`checkTabText_sound`) and proves
  universally over all `w < 2^32` and all 77 rows:
  1. Soundness & completeness (`decOpcode_eq_iff_rowMatches`, `decOpcode_zero_iff`).
  2. Pairwise disjointness across all 77 rows (`rows_pairwise_disjoint`).
  3. Exact decode-then-encode round-trip (`decode_encode_roundtrip`).
- `Arm64TextModel.lean`: defines declarative `ValidArm64TextElf` (ELF64 header, unique `.text`,
  no extra `SHF_EXECINSTR` section, every 4-byte instruction word uniquely decoding and round-trip
  encoding against the live `arm64/arm64.tab`, feature policy compliance, and in-bounds PC-relative
  branches) and proves `arm64DecodeVerdict_sound_of_tab`.
- `DecodeEval.lean`, `Arm64DecodeDefs.lean`, `Arm64DecodeBridge.lean`, `Arm64ExecBridge.lean`:
  bridge all 14 canonical equations of `arm64_decode_word` and all 25 canonical equations of
  `carol_arm64_decode.ocl` to `Arm64Tab` and `Arm64TextModel`.
- `Arm64DecodeExec.lean` & `decode_receive.py`: compile a native `decode-receipt` binary that
  runs `Ode.verify_all_sound` and `Ode.SoundExec.verifyExecBytes_sound_closed` against the live
  `arm64/arm64.tab` file, Carol's pinned `.ocl` bytes, decoded statements, and embedded `.ode.proof`
  certificates, and refuses 53 negative controls per ISA (106 total, including live mutations of
  `arm64/arm64.tab`).

## Running the suite

```sh
ODE_PROOF_CACHE=0 python3 examples/decode/test_arm64_decode.py
```
