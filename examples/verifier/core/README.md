# Pure-Ode Verifier Core (`examples/verifier/core/`)

This directory holds the pure-Ode (`needs=none`, O(1) stack) verifier components,
object gates, and standalone zero-libc Linux `ET_EXEC` binaries. Every module below
compiles cleanly to both x86-64 and AArch64 with an identical 52-character RFC 4648
lowercase base-32 Accord contract ID, 100% `.text` coverage, zero external symbols,
and dual verification by `odeverify` (Lean 4) and `ode-verify2` (Rust).

## Building blocks

Each row lists a verified pure-Ode library, its exported entry point, its role in
verifying machine code and Accord proof bundles, and its dual-ISA test suite.

| Module | Entry point | Role | Tests |
|---|---|---|---|
| `row.ode` | `check_row_stream` | 254-bit sparse linear rows and Report-269 Farkas `q` refutation in a 128 KiB binary arena | `test_row.py` |
| `path_farkas.ode` | `check_dead_branch`, `check_dead_buf` | Verifier-synthesized 254-bit Farkas dead-branch refutation from live SSA path facts (zero author-supplied `d`/`g` rows) | `test_path_farkas.py` |
| `acc_lex.ode`, `acc_parse.ode` | `parse_acc_check` | Iterative canonical Accord `.acc` lexer and parser in a 512 KiB AST arena | `test_acc_parse.py` |
| `acc_cid_gate.ode` | `check_acc_cid` | BLAKE3-256 + RFC 4648 base-32 contract-ID binding of `.accord` against Carol's `want` | `test_acc_cid_gate.py` |
| `acc_eval_bridge.ode` | `eval_exec_acc`, `eval_any_acc` | Iterative Accord `.acc` AST walker into `seval_core`'s 8 KiB DAG for both `executable` and compiled `contract` `.o` files (constant folding, algebraic identities, `if/else`, `with [k: v, ...]`, `get(put)`) | `test_acc_eval_bridge.py` |
| `sp_parse.ode`, `bundle_gate.ode` | `verify_bundle_check` | `.accord.proof` bundle header and S-expression parser | `test_sp_parse.py`, `test_bundle_gate.py` |
| `proof_row_gate.ode` | `verify_proof_section` | Raw `.accord.proof` verifier combining `bundle_gate` and live 254-bit Farkas `q` rows from `row` | `test_proof_row_gate.py` |
| `proof_extract.ode` | `proof_extract_check` | Extracts native `Core.lean` `t live`, `t dead`, `place N`, and `q ...` lines directly from `.accord.proof` into a CFG proof buffer (zero external `proof_buf`) | `test_elf_direct_verify.py` |
| `seval_core.ode`, `sval_intern.ode`, `sym_join.ode`, `sym_exec.ode` | `exec_stream` | Specification evaluator, value interning, 16-GPR loop-join widening, and symbolic machine state with constant-time noninterference | `test_seval_core.py`, `test_m3_cores.py`, `test_sym_exec.py` |
| `cfg_verify.ode` | `cfg_verify_check` | Deterministic CFG worklist, `live`/`dead` Farkas refutation, `PLACE_JOIN` widening, strict measure decrease, and trace cleanliness | `test_cfg_verify.py` |

## Table-driven ISA parsers, decoders, and symbolic bridges (`2 >> 1`)

Neither architecture relies on an external `.btab` table compiler: both parsers read
the repository's plain-text instruction tables (`arm64/arm64.tab` and `core/x86.tab`)
directly into fixed 8 KiB binary tables. Each row names the paired AArch64 and x86-64
modules and their shared role.

| Role | AArch64 module | x86-64 module | Tests |
|---|---|---|---|
| Raw `.tab` parser into `[8192]u8` | `arm64_tab_parse.ode` | `x86_tab_parse.ode` | `test_arm64_tab_parse.py`, `test_x86_tab_parse.py` |
| Table-driven instruction decoder | `arm64_tab_decode.ode` | `x86_tab_decode.ode` | `test_arm64_tab_decode.py`, `test_x86_tab_text.py` |
| Full `.text` self-decoder | `arm64_tab_text.ode` | `x86_tab_text.ode` | `test_arm64_tab_text.py`, `test_x86_tab_text.py` |
| Table-to-`sym_exec` symbolic bridge | `arm64_sym_bridge.ode` | `x86_sym_bridge.ode` | `test_arm64_sym_bridge.py`, `test_x86_sym_bridge.py` |
| Symbolic + 254-bit Farkas runner | `arm64_proof_run.ode` | `x86_proof_run.ode` | `test_arm64_proof_run.py`, `test_x86_proof_run.py` |
| Machine-code CFG + branch + loop verifier | `arm64_cfg_verify.ode` | `x86_cfg_verify.ode` | `test_arm64_cfg_verify.py`, `test_x86_cfg_verify.py` |

## Multi-layer ELF64 `.o` verifiers and standalone zero-libc executables

The object gates and symbolic ELF64 verifiers compose up to five verified layers on a
compiled ELF64 `ET_REL` object:
(1) `elf_gate` (`e_machine`, section table, exported `accord_<want>`, zero external
symbols, zero extra executable sections), (2) cryptographic BLAKE3-256 binding
(`acc_cid_gate`) plus `.accord` syntax and AST evaluation (`acc_parse`, `acc_eval_bridge`),
(3) `.accord.proof` bundle and live 254-bit Farkas `q` proof verification (`proof_row_gate`),
(4) full `.text` instruction decoding from raw `core/x86.tab` / `arm64/arm64.tab`, and
(5) deterministic symbolic CFG, Farkas dead-branch, loop-decrease, trace noninterference,
and return-value postcondition verification (`carol_fn_verify`, `elf_carol_verify`).
Each standalone `ET_EXEC` wrapper builds via Bob-first `ode_exec_prove.filter_runner`
and Carol zero-prover `ode_link.link` with zero libc, zero Python, zero Rust, and zero
Lean at runtime.

Each row lists a composed gate, end-to-end symbolic verifier, or standalone executable
wrapper, its target input, and its test suite.

| Module | Entry point | Target ELF `.o` / input | Tests |
|---|---|---|---|
| `arm64_obj_gate.ode` | `arm64_obj_gate_check` | AArch64 `.o` + raw `arm64/arm64.tab` | `test_arm64_obj_gate.py` |
| `x86_tab_obj_gate.ode` | `x86_tab_obj_gate_check` | x86-64 `.o` + raw `core/x86.tab` | `test_x86_tab_obj_gate.py` |
| `x86_obj_gate.ode` | `x86_obj_gate_check` | x86-64 `.o` (`x86_text_gate` policy `0..9`) | `test_x86_obj_gate.py` |
| `obj_gate_both.ode` | `obj_gate_check` | Combined dual-ISA x86-64 & AArch64 `.o` | `test_obj_gate_both.py` |
| `carol_fn_verify.ode` | `carol_fn_verify_check` | Carol raw `.acc` + raw `.tab` + x86-64 / AArch64 machine code + proof bundle | `test_carol_fn_verify.py` |
| `elf_carol_verify.ode` | `elf_carol_verify_check` | 5-layer dual-ISA ELF64 `.o` symbolic verifier (`EM_X86_64` & `EM_AARCH64`) | `test_elf_carol_verify.py` |
| `elf_direct_verify.ode` | `elf_direct_verify_check` | Zero-sidecar 5-layer dual-ISA ELF64 `.o` verifier (`(elf, raw_tab, want)` only; replays native `.accord.proof` directly) | `test_elf_direct_verify.py` |
| `compose_verify.ode` | `compose_verify_check` | Two-object Bob-before-Alice ELF64 `.o` composition & `.rela.text` relocation-link verifier (`EM_X86_64` & `EM_AARCH64`) | `test_compose_verify.py` |
| `proof_row_exec.ode` | `proof_row_filter` | Standalone `./ode-proof-gate` (`ET_EXEC`, raw `.accord.proof` on stdin) | `test_proof_row_exec.py` |
| `x86_obj_exec.ode` | `x86_obj_filter` | Standalone `./ode-x86-gate` (`ET_EXEC`, `want \|\| x86-64 .o` on stdin) | `test_x86_obj_exec.py` |
| `arm64_obj_exec.ode` | `arm64_obj_filter` | Standalone `./ode-arm64-gate` (`ET_EXEC`, `want \|\| tab_len \|\| arm64.tab \|\| arm64 .o`) | `test_arm64_obj_exec.py` |
| `obj_both_exec.ode` | `obj_both_filter` | Standalone `./ode-obj-gate` (`ET_EXEC`, dual-ISA x86-64 & AArch64 `.o`) | `test_obj_both_exec.py` |
| `cfg_both_exec.ode` | `cfg_both_filter` | Standalone `./ode-cfg-verify` (`ET_EXEC`, raw `.tab` + x86-64 / AArch64 CFG + Farkas) | `test_cfg_both_exec.py` |
| `carol_fn_exec.ode` | `carol_fn_filter` | Standalone `./ode-verify-carol` (`ET_EXEC`, Carol `.acc` + raw `.tab` + x86-64 / AArch64 code) | `test_carol_fn_exec.py` |
| `elf_carol_exec.ode` | `elf_carol_filter` | Standalone `./ode-elf-verify` (`ET_EXEC`, 5-layer dual-ISA ELF64 `.o` symbolic verifier) | `test_elf_carol_exec.py` |
| `elf_direct_exec.ode` | `elf_direct_filter` | Standalone `./ode-verify` (`ET_EXEC`, zero-sidecar `want \|\| tab_len \|\| raw .tab \|\| ELF64 .o` on stdin) | `test_elf_direct_exec.py` |
| `compose_exec.ode` | `compose_filter` | Standalone `./ode-compose-verify` (`ET_EXEC`, two-object Bob-before-Alice ELF64 `.o` composition verifier) | `test_compose_exec.py` |

## Independent Lean 4 soundness proofs

Three Lean 4 soundness modules anchor the mathematical core and end-to-end 5-layer
ELF64 + independent Bob-before-Alice composition of `examples/verifier/core/` to
`ElfModel.ValidElf64ETRel`, `Blake3Model.blake3_256`, `B32Model.rfc4648Lower32`,
`Arith256Math.decode254`, and `Ode.Arithmetic.refutes_sound` using only Lean's
standard axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom
axioms, compiled with `-DwarningAsError=true`). Each row names a Lean 4 model, its
proved theorems, and the test suite that compiles and audits its axiom footprint.

| Module | Key theorems | Tests |
|---|---|---|
| `PathFarkasModel.lean` | `decode254_diff`, `rowOfGe_holds`, `rowsOfCmp_holds`, `deadBranch_unsat_of_refutes`, `verifiedDSubset_sound`, `rowsOfAff3_holds`, `vacuousOverwrite_sound`, `rowsOfCmp2_holds` | `test_core_lean_sound.py` |
| `CfgModel.lean` | `branch_dead_unreachable`, `branch_trace_agree`, `symStep_sound`, `cfgProof_sound`, `cfgProof_trace_noninterference`, `loop_terminates_of_decrease`, `scanVarBounds_sound`, `cmpRiOffset_sound`, `loopInvariant_sound` | `test_core_lean_sound.py` |
| `ElfCarolModel.lean` | `elfGateCid_sound`, `elfCarol_sound`, `bob_alice_compose_sound` | `test_core_lean_sound.py` |
