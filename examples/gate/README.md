# Carol's proof-carrying ELF64 `ET_REL` delivery gate

Before Carol runs any verifier or links an object file from Alice, she checks two things at the front door: the delivered file is a well-formed little-endian ELF64 relocatable object (`ET_REL`) with zero startup or teardown hooks and zero stray executable sections, and its `.ode.ocl` contract section hashes under BLAKE3-256 to the exact 52-character lowercase RFC 4648 base-32 contract ID she ordered.

Previously, Python code in `lang/ode_audit.py` and `lang/ode_canon.py` carried out those checks. This directory moves Carol's delivery gate into proof-carrying High-Level Ode machine code with independent Lean 4 soundness proofs anchored directly to `Ode.verify_all_sound` — requiring zero changes to `proof-core/`, `verify2-rs/`, ISA tables, or the compiler.

## Architecture: three verified components

Carol's delivery gate composes three proof-carrying components across two domains:

| Component | Source | Cross-ISA contract ID | Stack | Needs | Role |
|---|---|---|---|---|---|
| ELF64 `ET_REL` structural gate | `elf_spec.ode` + `elf_gate.ode` | `tcktw2vmviwdeej3uowl4kcqj6mdloikk3yjadugnezyycmjrymq` | `2560` B | `none` | Validates ELF64 header, section table, `.shstrtab`, hook absence, `.text`/`.ode.ocl`/`.ode.proof`/`SHT_SYMTAB` uniqueness, symbols, and relocations; outputs `[1, 0..0, ocl_off, ocl_sz]` or 24 zero bytes. |
| Streaming BLAKE3-256 library | `../b3stdin/alice_blake3_stream.ode` | 5 contracts in `../b3stdin/orders/stream/` | `16384` B | AVX / NEON | Hashes the `.ode.ocl` slice `[ocl_off .. ocl_off + ocl_sz)` of any length in constant `1728` B Merkle-tree state. |
| Base-32 verdict formatter | `b32_verdict.ode` | `kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq` | `128` B | `none` | Checks `elf_hdr[0] == 1` and matches all 52 lowercase RFC 4648 base-32 characters of the 32-byte digest against `want`, keeping `elf_hdr` and the digest out of the trace (`hidden a1`, `hidden a2`); writes `"1\n"` or `"0\n"`. |

Each table row names one standalone Ode component, its contract ID, stack budget, target CPU requirement, and role in the composed gate.

Both `elf_gate.ode` and `b32_verdict.ode` emit identical canonical `.ode.ocl` files on x86-64 and AArch64 (`orders/*.ocl`), and both pass dual deterministic verification (`odeverify` and `verify2`) with `ODE_PROOF_CACHE=0`.

## What `elf_gate.ode` checks

Given `(elf: &[trace u8], want: &[trace u8; 52])` with `elf.len <= 8388608` (8 MiB, covering objects up to 5.8 MiB with headroom), `elf_gate` accepts (`out[0] == 1`) only when all of the following hold:

1. **ELF64 header:** 64-byte little-endian `ET_REL` object for `EM_X86_64` (62) or `EM_AARCH64` (183), version 1, `e_ehsize == 64`, `e_shentsize == 64`, `2 <= e_shnum <= 64`, in-bounds section header table, null section 0, and a non-empty in-bounds `SHT_STRTAB` section at `e_shstrndx`.
2. **Section safety:** every non-`SHT_NOBITS` section body lies within `elf`, every section name is NUL-terminated inside `.shstrtab`, zero startup or teardown hook sections exist (by `sh_type` 14/15/16 or by names/prefixes `.init`, `.fini`, `.ctors`, `.dtors`, `.init_array`, `.fini_array`, `.preinit_array`), and zero `SHF_EXECINSTR` sections exist outside `.text`.
3. **Unique required sections:** exactly one non-empty non-writable executable `.text`, one non-allocated `.ode.ocl` (`1 <= sh_size <= 1048576`), one non-allocated `.ode.proof`, and one `SHT_SYMTAB` linked to a valid `SHT_STRTAB`.
4. **Symbol hygiene:** null symbol 0, zero `SHN_UNDEF` external symbols, valid local `.text` symbols, and a single non-local `STB_GLOBAL` `STT_FUNC` export inside `.text` whose exact name is `"ode_" ++ want`.
5. **Relocation hygiene:** zero `SHT_REL` sections targeting `.text` or `.rodata`, zero `SHT_RELA` sections targeting `.rodata`, and every `.rela.text` relocation lies in bounds of `.text` with a valid symbol index and an allowed target kind (`R_X86_64_PLT32`/`PC32` on x86-64; `R_AARCH64_CALL26`/`JUMP26`/`ADR_PREL_PG_HI21`/`ADD_ABS_LO12_NC` on AArch64).

## Independent Lean 4 soundness receipt

Nine standalone Lean 4 modules (zero changes to `proof-core/`) connect the verified machine code to declarative ELF64 and RFC 4648 base-32 properties:

- `GateEval.lean`: shared fuel-free evaluator `evalBody`, oracle soundness `evalBody_sound`, and `[e for x in 0..n]` byte-list lemma `value_each_bytes`.
- `B32Model.lean`, `B32Defs.lean`, `B32Bridge.lean`: pure-Lean RFC 4648 lowercase base-32 encoder, kernel-checked BLAKE3 `""` and `"abc"` test vectors, `verdictLine_sound`, and contract-equation bridge for `b32_verdict.ode` (`f0..f6`).
- `ElfModel.lean`, `ElfGateDefs.lean`, `ElfGateBridge1.lean`, `ElfGateBridge2.lean`: declarative `ValidElf64ETRel`, `elfGateOut_sound`, and contract-equation bridge for all 39 canonical definitions (`f0..f38`) of `elf_gate.ode`.
- `Gate.lean`: connects `Ode.verify_all_sound` to `elf_observed`, `elf_certify`, `elf_receive`, `b32_observed`, `b32_certify`, `b32_receive`, and the end-to-end composition theorem `composed_gate_sound`. Every exported theorem depends on only standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`).

## Running the receipt, controls, and shadow suite

Build `SoundTop`, `odeverify`, and `ode-verify2` first:

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
```

Run the full dual-ISA test suite (cold pack with `--verifier both`, cross-ISA `.ode.ocl` identity, Lean receipt with 54 negative controls per architecture = 108 total, and live native Linux x86-64 differential shadow execution on 9 real objects + 41 adversarial mutations):

```sh
ODE_PROOF_CACHE=0 python3 -B examples/gate/test_gate.py
```

Or invoke the recipient verifier directly on delivered object files (zero producer source, zero proof search, zero execution of submitted code):

```sh
python3 -I -B examples/gate/receive.py x86_64 elf_gate_x86.o b32_verdict_x86.o --controls
python3 -I -B examples/gate/receive.py arm64 elf_gate_arm.o b32_verdict_arm.o --controls
```
