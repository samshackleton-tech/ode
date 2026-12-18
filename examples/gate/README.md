# Carol's proof-carrying ELF64 `ET_REL` delivery gate

Before Carol runs any verifier or links an object file from Alice, she checks two things at the front door: the delivered file is a well-formed little-endian ELF64 relocatable object (`ET_REL`) with zero startup or teardown hooks and zero stray executable sections, and its `.ode.ocl` contract section hashes under BLAKE3-256 to the exact 52-character lowercase RFC 4648 base-32 contract ID she ordered.

Previously, Python code in `lang/ode_audit.py` and `lang/ode_canon.py` carried out those checks. This directory moves Carol's delivery gate into proof-carrying High-Level Ode machine code with independent Lean 4 soundness proofs anchored directly to `Ode.verify_all_sound` — requiring zero changes to `proof-core/`, `verify2-rs/`, ISA tables, or the compiler.

## Architecture: three `needs=none` cross-ISA components

Carol's delivery gate composes three self-contained `needs=none` proof-carrying components, each emitting an identical canonical `.ode.ocl` contract on both x86-64 and AArch64 (`orders/*.ocl`) with zero vector or host-library requirements:

| Component | Source | Cross-ISA contract ID | Stack | Needs | Role |
|---|---|---|---|---|---|
| ELF64 `ET_REL` structural gate | `elf_spec.ode` + `elf_gate.ode` | `tcktw2vmviwdeej3uowl4kcqj6mdloikk3yjadugnezyycmjrymq` | `2560` B | `none` | Validates ELF64 header, section table, `.shstrtab`, hook absence, `.text`/`.ode.ocl`/`.ode.proof`/`SHT_SYMTAB` uniqueness, symbols, and relocations; outputs `[1, 0..0, ocl_off, ocl_sz]` or 24 zero bytes. |
| Merkle-tree BLAKE3-256 slice hasher | `b3_slice_spec.ode` + `b3_slice.ode` | `4mnmvxteiy2neocnga5tor366bido5x2k4brifgfz566wyscqjkq` | `15360` B | `none` | Computes full multi-chunk Merkle-tree BLAKE3-256 over any in-bounds slice `[off .. off + n)` up to 1 MiB (`1048576` B = `1024` chunks) inside `buf` (`buf.len <= 8388608`), returning 32 zero bytes when out of range. |
| Base-32 verdict formatter | `b32_verdict.ode` | `kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq` | `128` B | `none` | Checks `elf_hdr[0] == 1` and matches all 52 lowercase RFC 4648 base-32 characters of the 32-byte digest against `want`, keeping `elf_hdr` and the digest out of the trace (`hidden a1`, `hidden a2`); writes `"1\n"` or `"0\n"`. |

Each table row names one standalone Ode component, its cross-ISA contract ID, stack budget, target CPU requirement, and role in the composed gate.

All three components pass dual deterministic verification (`odeverify` and `verify2`) with `ODE_PROOF_CACHE=0` on both x86-64 and AArch64.

## What `elf_gate.ode` checks

Given `(elf: &[trace u8], want: &[trace u8; 52])` with `elf.len <= 8388608` (8 MiB, covering objects up to 5.8 MiB with headroom), `elf_gate` accepts (`out[0] == 1`) only when all of the following hold:

1. **ELF64 header:** 64-byte little-endian `ET_REL` object for `EM_X86_64` (62) or `EM_AARCH64` (183), version 1, `e_ehsize == 64`, `e_shentsize == 64`, `2 <= e_shnum <= 64`, in-bounds section header table, null section 0, and a non-empty in-bounds `SHT_STRTAB` section at `e_shstrndx`.
2. **Section safety:** every non-`SHT_NOBITS` section body lies within `elf`, every section name is NUL-terminated inside `.shstrtab`, zero startup or teardown hook sections exist (by `sh_type` 14/15/16 or by names/prefixes `.init`, `.fini`, `.ctors`, `.dtors`, `.init_array`, `.fini_array`, `.preinit_array`), and zero `SHF_EXECINSTR` sections exist outside `.text`.
3. **Unique required sections:** exactly one non-empty non-writable executable `.text`, one non-allocated `.ode.ocl` (`1 <= sh_size <= 1048576`), one non-allocated `.ode.proof`, and one `SHT_SYMTAB` linked to a valid `SHT_STRTAB`.
4. **Symbol hygiene:** null symbol 0, zero `SHN_UNDEF` external symbols, valid local `.text` symbols, and a single non-local `STB_GLOBAL` `STT_FUNC` export inside `.text` whose exact name is `"ode_" ++ want`.
5. **Relocation hygiene:** zero `SHT_REL` sections targeting `.text` or `.rodata`, zero `SHT_RELA` sections targeting `.rodata`, and every `.rela.text` relocation lies in bounds of `.text` with a valid symbol index and an allowed target kind (`R_X86_64_PLT32`/`PC32` on x86-64; `R_AARCH64_CALL26`/`JUMP26`/`ADR_PREL_PG_HI21`/`ADD_ABS_LO12_NC` on AArch64).

## Independent Lean 4 soundness receipt

Twelve standalone Lean 4 modules (zero changes to `proof-core/`) connect all three verified machine-code binaries end to end to declarative ELF64, textbook 16-word multi-chunk BLAKE3-256, and RFC 4648 base-32 properties:

- `GateEval.lean`: shared fuel-free evaluator `evalBody`, oracle soundness `evalBody_sound`, and `[e for x in 0..n]` byte-list lemma `value_each_bytes`.
- `B32Model.lean`, `B32Defs.lean`, `B32Bridge.lean`: pure-Lean RFC 4648 lowercase base-32 encoder, kernel-checked BLAKE3 `""` and `"abc"` test vectors, `verdictLine_sound`, and contract-equation bridge for `b32_verdict.ode` (`f0..f6`).
- `Blake3Model.lean`, `Blake3Defs.lean`, `Blake3Bridge.lean`: textbook 16-word BLAKE3-256 compression (`compressW`) and depth-free binary Merkle tree (`blake3_256`), equivalence to byte-level `compressBytes` (`compressBytes_eq_compressW`), soundness of the bounded-depth slice hasher up to 1 MiB (`b3SliceDigest_eq_blake3`), four kernel-checked official BLAKE3-256 test vectors (0 B, 3 B `"abc"`, 65 B 2-block chunk, and 1,025 B 2-chunk Merkle tree parent merge), and contract-equation bridge for all 40 canonical definitions (`f0..f39`) of `b3_slice.ode`.
- `ElfModel.lean`, `ElfGateDefs.lean`, `ElfGateBridge1.lean`, `ElfGateBridge2.lean`: declarative `ValidElf64ETRel`, `elfGateOut_sound`, and contract-equation bridge for all 39 canonical definitions (`f0..f38`) of `elf_gate.ode`.
- `Gate.lean`: connects `Ode.verify_all_sound` to `elf_observed`, `elf_certify`, `elf_receive`, `b3_observed`, `b3_certify`, `b3_receive`, `b32_observed`, `b32_certify`, `b32_receive`, and the gap-free three-component theorem `composed_gate_sound` proving `want == rfc4648Lower32(blake3_256(elf[ocl_off..ocl_off+ocl_sz]))` and `ValidElf64ETRel elf want ocl_off ocl_sz`. All 23 exported theorems depend on only standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`).

## Running the receipt, controls, and shadow suite

Build `SoundTop`, `odeverify`, and `ode-verify2` first:

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
```

Run the full dual-ISA test suite (cold pack with `--verifier both`, cross-ISA `.ode.ocl` identity across all three components, Lean receipt with 97 negative controls per architecture = 194 total, and live native Linux x86-64 differential shadow execution across 15 BLAKE3 lengths up to 1 MiB, 3 out-of-bounds controls, 6 real cross-ISA objects, and 41 adversarial mutations):

```sh
ODE_PROOF_CACHE=0 python3 -B examples/gate/test_gate.py
```

Or invoke the recipient verifier directly on delivered object files (zero producer source, zero proof search, zero execution of submitted code):

```sh
python3 -I -B examples/gate/receive.py x86_64 elf_gate_x86.o b3_slice_x86.o b32_verdict_x86.o --controls
python3 -I -B examples/gate/receive.py arm64 elf_gate_arm.o b3_slice_arm.o b32_verdict_arm.o --controls
```
