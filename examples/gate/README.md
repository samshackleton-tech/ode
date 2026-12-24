# Carol's proof-carrying ELF64 delivery gates (`ET_REL` and `ET_EXEC`)

Before Carol runs any verifier, links a library object file (`ET_REL`), or executes a static Linux binary (`ET_EXEC`), she checks two things at the front door: the delivered file satisfies strict little-endian ELF64 structural and safety invariants (zero startup or teardown hooks, zero stray executable sections, and for `ET_EXEC` binaries strict W^X program headers, exact `.text` segment binding, zero external symbols, and `e_entry == _start`), and its `.accord` contract section hashes under BLAKE3-256 to the exact 52-character lowercase RFC 4648 base-32 contract ID she ordered.

The gate checks what is listed below and nothing else. A linker acts on more than that: GCC's, for example, takes the code from an LTO section if an object has one, and this gate lets such a section through. `ode audit` refuses it, because it accepts only the file that `ode pack` writes. So for an object that goes to a linker, run `ode audit` as well.

Previously, Python code in `lang/ode_audit.py`, `lang/ode_exec.py`, and `lang/ode_canon.py` carried out those checks. This directory moves both of Carol's delivery gates into proof-carrying High-Level Ode machine code with independent Lean 4 soundness proofs anchored directly to `Ode.verify_all_sound` and `Ode.SoundExec.verifyExecBytes_sound_closed` — requiring zero changes to `proof-core/`, `verify2-rs/`, ISA tables, or the compiler.

## Architecture: shared `needs=none` cross-ISA libraries and standalone `gate-check` / `exec-gate-check`

Both delivery gates share the same `needs=none` BLAKE3-256 hasher (`b3_hdr.ode`), base-32 verdict formatter (`b32_verdict.ode`), and Bob runner helpers (`bob_copy_want.ode`, `bob_short.ode`), each emitting an identical canonical `.accord` contract on both x86-64 and AArch64 (`orders/*.acc`) with zero vector or host-library requirements:

| Component | Source | Cross-ISA contract ID | Stack | Needs | Role |
|---|---|---|---|---|---|
| ELF64 `ET_REL` structural gate | `elf_spec.ode` + `elf_gate.ode` | `qmbgpheqe6sshwibfxj4farrot4jqomljy5mcx576cexdedlngkq` | `2560` B | `none` | Validates ELF64 `ET_REL` header, section table, `.shstrtab`, hook absence, `.text`/`.accord`/`.accord.proof`/`SHT_SYMTAB` uniqueness, symbols, and relocations; outputs `[1, 0..0, ocl_off, ocl_sz]` or 24 zero bytes. |
| ELF64 `ET_EXEC` structural & W^X gate | `exec_gate_spec.ode` + `exec_gate.ode` | `rfxlvuqqgmqnjfn3m6ub2o5ugfp3z7dtqxxkdvvmvpgxonlvw3fq` | `2560` B | `none` | Validates static Linux ELF64 `ET_EXEC` header, strict W^X `PT_LOAD` / non-exec `PT_GNU_STACK`, page alignment, disjoint page spans, exact `.text` == exec `PT_LOAD` binding, optional `.rodata` containment, hook/reloc/`SHN_UNDEF` absence, and unique `_start == e_entry`; outputs the same 24-byte `[1, 0..0, ocl_off, ocl_sz]` descriptor. |
| Merkle-tree BLAKE3-256 slice hasher | `b3_slice_spec.ode` + `b3_slice.ode` | `iq3on2f6m57sndi7xpxcqxodgthy2embtmy73zbvsn4mesjbsina` | `15360` B | `none` | Computes full multi-chunk Merkle-tree BLAKE3-256 over any in-bounds slice `[off .. off + n)` up to 1 MiB (`1048576` B = `1024` chunks) inside `buf` (`buf.len <= 8388608`), returning 32 zero bytes when out of range. |
| Descriptor-driven BLAKE3-256 hasher | `b3_hdr_spec.ode` + `b3_hdr.ode` | `55aoqyakr6itzsv2cqlw5xxm6lnzwp6m2showtdwuxloge5cleba` | `8192` B | `none` | Pure `seval` (`le_bytes(4, ...)`) 1 MiB Merkle-tree BLAKE3-256 hasher reading `(ocl_off, ocl_sz)` directly from the 24-byte gate descriptor; reused verbatim inside both `gate-check` and `exec-gate-check`. |
| Base-32 verdict formatter | `b32_verdict.ode` | `2cn2ahxt2umugty2jffz6p7bcpa6e3gl2urssf5zy6fqz7qylmca` | `128` B | `none` | Checks `elf_hdr[0] == 1` and matches all 52 lowercase RFC 4648 base-32 characters of the 32-byte digest against `want`, keeping `elf_hdr` and the digest out of the trace (`hidden a1`, `hidden a2`); writes `"1\n"` or `"0\n"`; reused verbatim inside both standalone executables. |
| Standalone zero-libc `gate-check` (`ET_REL`) | `carol_gate_check.acc` + `bob_gate_runner.py` | `ltteh3n4dhobhhxq5ioslkntcduy3hdeunkoexxr4yk7t2izipna` | `1064960` B | `none` | Static Linux ELF64 executable (`x86-64` and `arm64`, 65 functions, 100% `.text`) built by Bob-first / Alice-deliver / Carol-link composition; reads `<52-char CID> \|\| <ELF64 .o>` from `stdin` (up to `1048576` B) and writes `"1\n"` or `"0\n"` to `stdout`. |
| Standalone zero-libc `exec-gate-check` (`ET_EXEC`) | `carol_exec_gate_check.acc` + `bob_exec_gate_runner.py` | `jfapgsslbkr3pv6fduoxiaw2ec5opwmod6ypfb32lzopx4hon6ea` | `1785856` B | `none` | Static Linux ELF64 executable (`x86-64` and `arm64`, 71 functions, 100% `.text`) built by Bob-first / Alice-deliver / Carol-link composition; reads `<52-char CID> \|\| <ELF64 binary>` from `stdin` (up to `1769472` B), self-gating both `exec-gate-check-x86` and `exec-gate-check-arm`. |

Each table row names one component, its cross-ISA contract ID, stack budget, target CPU requirement, and role in the gates.

All components pass dual deterministic verification (`odeverify` and `verify2`) with `ODE_PROOF_CACHE=0` on both x86-64 and AArch64.

## Independent three-party composition of `gate-check` and `exec-gate-check`

Both standalone zero-libc Linux ELF64 executables exercise full Alice / Bob / Carol separation on both `x86-64` and `arm64`:

1. **Bob goes first (`bob_gate_runner.py` / `bob_exec_gate_runner.py`, `bob_copy_want.ode`, `bob_short.ode`):** holding only Carol's three library orders and Carol's executable contract (`carol_gate_check.acc` or `carol_exec_gate_check.acc`) — with zero access to Alice's `.ode` sources or `.o` binaries — Bob assembles `_start`, reads `stdin[0..52]` and `stdin[52..len]` in two syscall loops (exiting with status `1` on oversized `stdin` or Linux I/O errors), promotes `stdin[0..52]` across the second read via `bob_copy_want` (`ylxvmnwy3eamx74mp53chzoa3jc6w7aamigzoqnvfpr7bt4ml2hq`), handles `< 52` B inputs via `bob_short` (`vo5zhb2t7fauvvcpipzn73d7botkon6qsd2eqtkgylwzdexx5siq`), calls the three ordered library symbols in sequence, and passes conditional dual verification (`ode_link.audit(..., verifier="both")`).
2. **Alice builds independently:** Alice compiles and proves `elf_gate.ode` or `exec_gate.ode`, together with the shared `b3_hdr.ode` and `b32_verdict.ode`, against Carol's library orders with zero access to Bob's runner or executable contract.
3. **Carol links and verifies without a compiler or prover:** Carol links Alice's verified archive with Bob's verified runner via `ode_link.link`, audits the resulting static ELF64 executable with both `odeverify --exec` and `ode-verify2 --exec`, and runs `exec_receive.py` or `exec_gate_receive.py` to obtain a Lean 4 kernel soundness receipt.

## What `elf_gate.ode` checks

Given `(elf: []vartime u8, want: [52]vartime u8)` with `elf.len <= 8388608` (8 MiB, covering objects up to 5.8 MiB with headroom), `elf_gate` accepts (`dst[0] == 1`) only when all of the following hold:

1. **ELF64 header:** 64-byte little-endian `ET_REL` object for `EM_X86_64` (62) or `EM_AARCH64` (183), version 1, `e_ehsize == 64`, `e_shentsize == 64`, `2 <= e_shnum <= 64`, in-bounds section header table, null section 0, and a non-empty in-bounds `SHT_STRTAB` section at `e_shstrndx`.
2. **Section safety:** every non-`SHT_NOBITS` section body lies within `elf`, every section name is NUL-terminated inside `.shstrtab`, zero startup or teardown hook sections exist (by `sh_type` 14/15/16 or by names/prefixes `.init`, `.fini`, `.ctors`, `.dtors`, `.init_array`, `.fini_array`, `.preinit_array`), and zero `SHF_EXECINSTR` sections exist outside `.text`.
3. **Unique required sections:** exactly one non-empty non-writable executable `.text`, one non-allocated `.accord` (`1 <= sh_size <= 1048576`), one non-allocated `.accord.proof`, and one `SHT_SYMTAB` linked to a valid `SHT_STRTAB`.
4. **Symbol hygiene:** null symbol 0, zero `SHN_UNDEF` external symbols, valid local `.text` symbols, and a single non-local `STB_GLOBAL` `STT_FUNC` export inside `.text` whose exact name is `"accord_" ++ want`.
5. **Relocation hygiene:** zero `SHT_REL` sections targeting `.text` or `.rodata`, zero `SHT_RELA` sections targeting `.rodata`, and every `.rela.text` relocation lies in bounds of `.text` with a valid symbol index and an allowed target kind (`R_X86_64_PLT32`/`PC32` on x86-64; `R_AARCH64_CALL26`/`JUMP26`/`ADR_PREL_PG_HI21`/`ADD_ABS_LO12_NC` on AArch64).

## What `exec_gate.ode` checks (`ET_EXEC`)

Given `(elf: []vartime u8)` with `elf.len <= 8388608`, `exec_gate` accepts (`dst[0] == 1`) only when all of the following hold:

1. **ELF64 `ET_EXEC` header:** 64-byte little-endian `ET_EXEC` (`e_type == 2`) for `EM_X86_64` (62) or `EM_AARCH64` (183), version 1, `e_ehsize == 64`, `e_phentsize == 56`, `e_shentsize == 64`, `2 <= e_phnum <= 16`, `2 <= e_shnum <= 64`, in-bounds program and section header tables, null section 0, and a valid non-empty `.shstrtab`.
2. **Strict W^X program headers:** every program header is either a non-executable `PT_GNU_STACK` (`p_flags % 2 == 0`) or a non-writable `PT_LOAD` (`p_flags ∈ {4, 5}`, `p_filesz == p_memsz`, in bounds, `p_vaddr <= 2^48`, page-aligned `p_vaddr % 4096 == p_offset % 4096`); zero `PT_INTERP`, `PT_DYNAMIC`, or writable segments exist; exactly one `PT_GNU_STACK`, one `PF_R|PF_X` `PT_LOAD`, and at most one `PF_R` `PT_LOAD` exist, with disjoint 4 KiB page intervals when both `PT_LOAD` segments are present.
3. **Section & segment binding:** zero startup/teardown hook sections (by type or name/prefix), zero extra `SHF_EXECINSTR` outside `.text`, unique `.text` (`sh_flags == 6`, matching the exec `PT_LOAD` `vaddr`, `offset`, and `filesz` byte-for-byte), optional non-writable non-exec `.rodata` contained inside the read-only `PT_LOAD` with matching file offset, unique non-allocated `.accord` (`1..1048576` B) and `.accord.proof`, unique valid `SHT_SYMTAB`, and zero `SHT_REL`/`SHT_RELA` sections targeting `.text`, `.rodata`, `.accord`, or `.accord.proof`.
4. **Symbol hygiene & entry binding:** null symbol 0, zero `SHN_UNDEF` external symbols, in-bounds `.text` symbols, and a unique `_start` symbol inside `.text` with `st_size > 0` and `st_value == e_entry`.

## Independent Lean 4 soundness receipts

Twenty-one standalone Lean 4 modules (zero changes to `proof-core/`) connect the three-component library gate (`Gate.lean`), the standalone zero-libc `ET_REL` executable `gate-check` (`GateExec.lean`), and the standalone zero-libc `ET_EXEC` executable `exec-gate-check` (`ExecGateExec.lean`) end to end to declarative ELF64, textbook 16-word multi-chunk BLAKE3-256, and RFC 4648 base-32 properties:

- `GateEval.lean`: shared fuel-free evaluator `evalBody`, oracle soundness `evalBody_sound`, `[e for x in 0..n]` byte-list lemma `value_each_bytes`, `le_bytes(4, ...)` helper `value_le_bytes4_each`, and generic definition-renaming transport `Value_rename`.
- `B32Model.lean`, `B32Defs.lean`, `B32Bridge.lean`: pure-Lean RFC 4648 lowercase base-32 encoder, kernel-checked BLAKE3 `""` and `"abc"` test vectors, `verdictLine_sound`, and contract-equation bridge for `b32_verdict.ode` (`f0..f6`).
- `Blake3Model.lean`, `Blake3Defs.lean`, `Blake3Bridge.lean`: textbook 16-word BLAKE3-256 compression (`compressW`) and depth-free binary Merkle tree (`blake3_256`), equivalence to byte-level `compressBytes` (`compressBytes_eq_compressW`), soundness of the bounded-depth slice hasher up to 1 MiB (`b3SliceDigest_eq_blake3`), four kernel-checked official BLAKE3-256 test vectors (0 B, 3 B `"abc"`, 65 B 2-block chunk, and 1,025 B 2-chunk Merkle tree parent merge), and contract-equation bridge for all 40 canonical definitions (`f0..f39`) of `b3_slice.ode`.
- `B3HdrDefs.lean`, `B3HdrModel.lean`, `B3HdrBridge.lean`: exact computable mirrors, equivalence to `GateBlake3.blake3_256` (`b3HdrBytes_eq_blake3`), and contract-equation bridge for all 30 canonical definitions (`f0..f29`) of `b3_hdr.ode`.
- `ElfModel.lean`, `ElfGateDefs.lean`, `ElfGateBridge1.lean`, `ElfGateBridge2.lean`: declarative `ValidElf64ETRel`, `elfGateOut_sound`, and contract-equation bridge for all 39 canonical definitions (`f0..f38`) of `elf_gate.ode`.
- `ExecGateModel.lean`, `ExecGateDefs.lean`, `ExecGateBridge1.lean`, `ExecGateBridge2.lean`: declarative `ValidElf64ETExec`, `execGateOut_sound`, and contract-equation bridge for all 42 canonical definitions (`f0..f41`) of `exec_gate.ode`.
- `Gate.lean`, `GateExec.lean`, `ExecGateExec.lean`: connect `ExecRead.parseExecOcl`, all canonical definitions (`79` for `gate-check`, `82` for `exec-gate-check`, reusing the component bridges via `Value_rename`), `Ode.verify_all_sound`, and `Ode.SoundExec.verifyExecBytes_sound_closed` to `observed`, `certify`, and `receive`: whenever a static Linux process exits cleanly and writes `"1\n"` to `stdout`, `stdin` has at least 52 bytes, `elf = stdin[52..]` satisfies `ValidElf64ETRel` (for `gate-check`) or `ValidElf64ETExec` (for `exec-gate-check`), and `stdin[0..52]` equals `GateB32.rfc4648Lower32 (GateBlake3.blake3_256 elf[ocl_off..ocl_off+ocl_sz])`. All exported theorems depend on only standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`).

## Running the receipts, controls, and test suites

Build `SoundTop`, `SoundExec`, `odeverify`, and `ode-verify2` first:

```sh
(cd proof-core && lake build)
(cd proof-core/verify2-rs && cargo build --release --locked)
```

Run the three-component library suite (cold pack with `--verifier both`, 194 Lean negative controls across x86-64 and AArch64, and live differential shadow checks):

```sh
ODE_PROOF_CACHE=0 python3 -B examples/gate/test_gate.py
```

Run the standalone zero-libc `ET_REL` `gate-check` executable suite (170 Lean negative controls, 39 adversarial mutations, live execution across 10 real cross-ISA objects):

```sh
ODE_PROOF_CACHE=0 python3 -B examples/gate/test_gate_exec.py
```

Run the standalone zero-libc `ET_EXEC` `exec-gate-check` executable suite (cold Bob-first / Alice-deliver / Carol-link composition on both x86-64 and AArch64 with `--verifier both`, composition negative controls, native Lean executable receipt with 88 negative controls per architecture = 176 total, and live zero-libc Linux execution self-gating both `exec-gate-check-x86` and `exec-gate-check-arm`, refusing 10 `ET_REL` objects, short inputs, 13-byte chunked pipe, oversized stdin, and 49 adversarial `ET_EXEC` mutations per architecture = 98 total):

```sh
ODE_PROOF_CACHE=0 python3 -B examples/gate/test_exec_gate.py
```

Or invoke any recipient verifier directly on delivered artifacts (zero producer source, zero proof search, zero execution of submitted code):

```sh
python3 -I -B examples/gate/receive.py x86_64 elf_gate_x86.o b3_slice_x86.o b32_verdict_x86.o --controls
python3 -I -B examples/gate/receive.py arm64 elf_gate_arm.o b3_slice_arm.o b32_verdict_arm.o --controls
python3 -I -B examples/gate/exec_receive.py gate-check-x86 --controls
python3 -I -B examples/gate/exec_receive.py gate-check-arm --controls
python3 -I -B examples/gate/exec_gate_receive.py exec-gate-check-x86 --controls
python3 -I -B examples/gate/exec_gate_receive.py exec-gate-check-arm --controls
```
