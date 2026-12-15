# Proof-Carrying Static Linux Executables with Minimal I/O

Status: design proposal for the proof-carrying BLAKE3 `stdin`-to-`stdout` executable milestone. This proposal specifies a minimal extension to the instruction tables, machine model, canonical Accord contract grammar, and verifier for standalone static Linux ELF64 executables on x86-64 and AArch64.

## 1. Motivation and End-to-End Goal

Today, `ode audit` checks relocatable ELF64 object files (`ET_REL`, `.o`) of pure functions before linking. That leaves two gaps for a real user who wants to run a program:

1. **The link boundary.** Auditing a `.o` file stops before linking. A user runs a final executable, not a relocatable object.
2. **Real input and output.** Pure functions operate only on caller-supplied buffers and registers. A runnable command-line utility must read bytes from standard input, write bytes to standard output, and exit cleanly through the operating system.

Our concrete target closes both gaps in one runnable program:

- **Alice** implements a BLAKE3 library in Ode 2.0 and delivers a proof-carrying `.o` file (and later a second implementation meeting the same library contract).
- **Bob** implements a standalone **static Linux ELF64 executable** (no libc, no dynamic loader) that reads all bytes from `stdin`, calls Alice's BLAKE3 library, formats the 32-byte digest as 64 lowercase ASCII hexadecimal characters followed by a newline (`\n`), writes those 65 bytes to `stdout`, and exits via `exit_group`. Bob's executable embeds its canonical contract in `.ode.ocl` and its complete proof in `.ode.proof`.
- **Carol** writes the canonical Accord executable contract independently and runs the Accord verifier directly on Bob's executable file.

If the verifier returns **`shown`**, Carol knows—without relying on Bob's compiler, Bob's prover, Alice's compiler, Alice's prover, libc, or a dynamic linker—that every legal execution of that exact binary on Linux x86-64 or AArch64:

- executes only decoded, verified instructions from its entry point `_start`,
- touches only its declared stack frame and verified read-only data,
- issues only Linux `read(0, ...)`, `write(1, ...)`, and `exit_group(...)` system calls (never opening files, sockets, or other processes),
- handles arbitrary short reads and short writes,
- consumes all of `stdin`, writes the exact 64-character lowercase hex BLAKE3 digest plus `\n` to `stdout`, and exits with status `0` whenever the kernel returns no I/O error, and
- exits with a nonzero status whenever the kernel returns an I/O error.

## 2. Canonical Executable Contracts in Accord

An executable contract reuses Ode 2.0's pure `spec fn` definitions and adds one top-level `executable` declaration beside `contract`. Below is the canonical form Carol writes for a `stdin`-to-`stdout` hash tool.

```ocl
spec fn f0(a0: &[u8]) -> [u8; 65]
{
    ... // 64 lowercase ASCII hex bytes of blake3(a0), followed by 10 ('\n')
}

executable {
    ensures stdout == f0(stdin)
    stack(8192)
}
```

An `executable` block has no parameters, no return register, and no calling convention: the Linux kernel starts execution at `e_entry` with the process stack pointer aligned to 16 bytes. It supports the same resource and assumption clauses already used by `contract`:

- `ensures stdout == EXPR`: relates the complete `stdin` byte stream to the complete `stdout` byte stream when no kernel I/O error occurs.
- `stack(N)`: constant stack budget `N` (a multiple of 16 bytes) below the initial stack pointer.
- `requires stdin.len <= N` (optional): upper bound on input length for bounded first-slice executables; omitted for full streaming executables over arbitrary finite input.
- `needs(...)` (optional): required CPU extensions (for example, `needs(avx)` on x86-64 if Alice's library uses AVX; omitted for baseline x86-64 or AArch64 NEON).

Like `contract`, a canonical `executable` `.ocl` file is nameless and identified solely by its 52-character lowercase base-32 BLAKE3-256 digest.

**Grade A direct reading.** Accord is the native specification language of the verifier. Rather than relying on a shared Python translator to turn Carol's contract into a separate verifier-facing language, the Lean verifier reads Carol's chosen canonical `.ocl` bytes and the executable's embedded `.ode.ocl` bytes directly, requires exact byte equality, and connects `shown` directly to the mathematical meaning of those bytes inside its soundness proof.

## 3. Minimal Instruction-Table and Machine-Model Extension

### 3.1 One System-Call Statement

Add one constructor `Stmt.syscall` to `proof-core/Table.lean` (parsed from the effect word `syscall`) and one row to each instruction table (both with `ASM = -`, matching `call`/`bl`/`ret`). Table 1 lists the two added instruction rows and the Linux syscall register ABI they use.

| Architecture | Table row | Encoding | Syscall number | Arg 0, 1, 2 | Return | Clobbered by instruction |
| --- | --- | --- | --- | --- | --- | --- |
| x86-64 (`core/x86.tab`) | `syscall` / `.syscall` | `0F 05` | `rax` (0) | `rdi`, `rsi`, `rdx` | `rax` | `rax`, `rcx`, `r11`, `zf`, `cf` |
| AArch64 (`arm64/arm64.tab`) | `svc0` / `.svc0` | `01 00 00 D4` | `x8` (8) | `x0`, `x1`, `x2` | `x0` | `x0`, `zf`, `cf` (`x1`..`x30` kept) |

In `proof-core/Machine.lean`, `execStmt` returns `none` on `Stmt.syscall`; `Core.lean`, `SoundStep.lean`, and `SoundTrace.lean` each gain one `.syscall` refusal arm for pure code, while all eleven protected theorem statements and axiom checks in `proof-core/test_sound.py` stay verbatim. A crucial security property follows automatically: **no ordinary library function (`Meets`), including Alice's BLAKE3 library and all helpers, can execute a system call.**

On AArch64, `arm64/agree/CheckMain.lean` and `Agree.lean` will be extended to cover the new `svc0` row against Google DeepMind's `arm64-semantics` (`Arm64.decode 0xd4000001#32 = some (.svc 0#16)`), keeping 100% row coverage (`77/77`). The ISA row-count ratchets in `lang/test_hl_matrix.py` and `proof-core/test_needs.py` move by `+1` each (`118 -> 119` x86-64, `76 -> 77` AArch64).

### 3.2 Process I/O State and Operational Semantics (`proof-core/Exec.lean`)

Define process execution in a new standalone module `proof-core/Exec.lean` without changing `Ode.State`, `Ode.Runs`, or `Ode.RunsPlain`. A process state pairs a machine state `s : Ode.State` with an explicit I/O state:

```lean
structure IoState where
  stdin  : List Byte      -- remaining bytes of stdin (head is next byte)
  stdout : List Byte      -- bytes written to stdout so far (oldest first)
  failed : Bool := false  -- true iff the kernel returned an error from read or write
```

**Why track `failed`?** Without `failed`, a postcondition saying "either exit 0 with the right stdout, or exit nonzero" would allow a malicious program to ignore `stdin` and always call `exit_group(1)`. Tracking `failed` distinguishes genuine kernel I/O errors from fake error exits: `failed` starts `false` and becomes `true` *only* when a `read` or `write` syscall takes its negative-errno branch.

**Process entry (`ExecEntry`).** On entry to `_start` (at `p.base = e_entry`) with stack budget `stack`, read-only data `pieces`, and initial finite input `input : List Byte`:

- `s.rip = p.base`, `∀ r, s.reg r < M64`, `p.fits`,
- `stack ≤ s.reg RSP`, `s.reg RSP < M64`, `s.reg RSP % 16 = 0` (Linux ELF ABI stack alignment on both architectures),
- `Loaded pieces s`, and the writable stack span `[s.reg RSP - stack, s.reg RSP)` does not overlap code or `pieces`,
- permissions `execPerm stack pieces s` allow reading `[s.reg RSP - stack, s.reg RSP) ∪ pieces` and writing only `[s.reg RSP - stack, s.reg RSP)` (zero writable global memory, zero executable stack),
- initial I/O state `{ stdin := input, stdout := [], failed := false }`.

**Transitions (`RunsExec world pieces arm perm p Q s io`).** From `(s, io)`, execution must halt and satisfy `Q code io_final` across all nondeterministic machine/kernel choices via three rules:

1. **Pure instruction:** `exec perm p i u s = some (.next s')` steps to `(s', io)`. Returning via `ret` has no rule in `_start`: an executable must terminate via `exit_group`.
2. **Pure call:** calling a verified pure function `q` in `world` (`callTarget i = some name`, `inner ⊆ perm`, `RunsPlain world inner q R (afterCall p q i s)`) runs `q` purely and resumes at `backFrom kept s s'` with the same `io`. Every pure function proved by the existing `verdictAll` plugs directly into `RunsExec`.
3. **Allowed Linux system calls (`i.effect = [.syscall]`):** Table 2 defines the exact three permitted syscalls; any other syscall number or file descriptor has no rule and is refused.

| Syscall | Numbers (x86-64 / AArch64) | Memory obligation | Legal kernel outcomes (all must be handled) |
| --- | --- | --- | --- |
| `read(0, buf, len)` | `0` / `63`, `a0 = 0` | `buf + len ≤ M64` and `allowed perm.write buf len` | (1) `io.stdin = []` or `len = 0`: returns `0`, leaving `io` as it was. (2) `io.stdin ≠ []` and `len > 0`: for every `1 ≤ k ≤ min len io.stdin.length`, writes `io.stdin.take k` to `mem[buf .. buf+k)`, advances `stdin := io.stdin.drop k`, returns `k`. (3) Error: for every `1 ≤ e ≤ 4095` and arbitrary bytes written to `mem[buf .. buf+len)`, sets `failed := true`, returns `M64 - e` (`-e` in two's complement). |
| `write(1, buf, len)` | `1` / `64`, `a0 = 1` | `buf + len ≤ M64` and `allowed perm.read buf len` | (1) `len = 0`: returns `0`, leaving `io` as it was. (2) `len > 0`: for every `1 ≤ k ≤ len`, appends `mem[buf .. buf+k)` to `io.stdout`, returns `k`. (3) Error: for every `1 ≤ e ≤ 4095`, sets `failed := true`, returns `M64 - e`. |
| `exit_group(code)` | `231` / `94` | none | Terminates process with exit status `a0 % 256` and current `io`, requiring `Q (a0 % 256) io`. |

**Executable postcondition (`ExecPost`).** Given Carol's contract specification `f0` and initial input `input`:

- If `io_final.failed = false`: `code = 0`, `io_final.stdin = []` (every byte of `stdin` consumed), and `io_final.stdout = f0(input)`.
- If `io_final.failed = true`: `1 ≤ code ∧ code < 256`.

**Termination on arbitrary finite `stdin`.** On every non-EOF, non-error `read` with `len > 0`, `k ≥ 1`, so `io.stdin.length` strictly decreases. On every non-error `write` with `len > 0`, `k ≥ 1`, so remaining output bytes strictly decrease. Both loops therefore terminate on every finite `stdin` under arbitrary adversarial 1-byte short reads and 1-byte short writes.

## 4. Symbolic Verification of `_start` (`proof-core/ExecVerify.lean`)

Because all cryptographic hashing and hex formatting live in pure functions proved by the existing verifier, `_start` itself is tiny (~30–40 instructions: stack setup, `read` loop, calls to pure functions, `write` loop, `exit_group`). Verifying `_start` extends the existing linear-inequality and frame-run state with four symbolic I/O fields:

1. `failed : Bool` (`false` on the normal path, `true` on any error branch from `read` or `write`),
2. `stdinPos : Lin` (number of bytes consumed from `initial_stdin`, with `0 ≤ stdinPos ≤ stdinLen`),
3. `stdinEof : Bool` (`true` once `read` returns `0` on a positive-length request, asserting `stdinPos == stdinLen`),
4. `stdoutRun : Option (SExpr × Lin)` (meaning `io.stdout == expr[0 .. sent]`, starting empty and advancing on each `write` of bytes proved equal to `expr[sent .. sent + k)`).

At each `read` or `write` loop head, an ordinary `place` states the stack-frame invariants (for example, `buf[0 .. got] == stdin[0 .. got]` in Slice 1, or the streaming hasher state holding `b3_stream(stdin[0 .. stdinPos])` in Slice 2) and decreasing measure (`stdinLen - stdinPos` for reading, `65 - sent` for writing). Pure `call` instructions invoke the existing call-boundary check against each callee's already-verified `Contract`. Soundness (`SoundExec.lean`) proves that acceptance implies `RunsExec` for every legal `ExecEntry` and finite `input`, using only Lean's three standard axioms.

The independent Rust verifier (`proof-core/verify2-rs`) will implement the same executable-mode check on identical inputs so Carol can cross-check with `--verifier both`.

## 5. Static Linux ELF64 Executable Format and Audit Rules

Extend `ode audit` (and the standalone executable verifier) to audit standalone static Linux ELF64 executables (`e_type == ET_EXEC = 2`) alongside relocatable `.o` libraries (`ET_REL = 1`). Table 3 summarizes the container invariants enforced on `ET_EXEC` binaries.

| Check | Requirement on static `ET_EXEC` binary | Rationale |
| --- | --- | --- |
| ELF header | Little-endian ELF64, `ET_EXEC`, `EM_X86_64` (62) or `EM_AARCH64` (183), valid `phentsize = 56` and `shentsize = 64`. | Matches Linux x86-64 and AArch64 static executable loaders. |
| Program headers | Only `PT_LOAD` and `PT_GNU_STACK`. Reject `PT_INTERP`, `PT_DYNAMIC`, `PT_TLS`, and unknown loadable types. Require `PT_GNU_STACK` with `PF_X` clear. | Zero libc, zero dynamic loader, non-executable stack. |
| `PT_LOAD` segments | Page-aligned `(vaddr - offset) % 4096 == 0`, `filesz == memsz`, disjoint page spans, strict W^X, zero `PF_W` segments. Exactly one `PF_X` segment (`PF_R \| PF_X`), matching `.text` byte for byte. Optional `PF_R` segment covering `.rodata`. | Every executable byte in the loaded process image is verified `.text`; zero writable globals. |
| Entry point | `e_entry` equals `st_value` of the entry function `_start` in `.text`. | Binds the OS entry point to the verified executable entry. |
| Sections & relocations | Reject startup/teardown hooks (`SHT_INIT_ARRAY`, `.init`, `.fini`, etc.), reject extra `SHF_EXECINSTR` sections, reject any `SHT_REL`/`SHT_RELA` targeting `.text`, `.rodata`, `.ode.ocl`, or `.ode.proof`. | Prevents hidden constructors or patched code. |
| Contract & proof | Exactly one `.ode.ocl` (`sh_flags = 0`, canonical UTF-8 matching Carol's expectation) and one `.ode.proof` (`sh_flags = 0`, single snapshot, no detached fallback). | Preserves mandatory embedded delivery (TOOWTDI). |
| Settled code & coverage | 100% of the executable `PT_LOAD` segment covered by decoded verified functions plus canonical NOP padding (`0x90` / `0xd503201f`). Every inter-function `call`/`jmp` (`rel32`) or `bl`/`b` (`imm26`) resolves to a verified function entry; every `.rodata` load resolves inside the `PF_R` segment with valid bounds and alignment. | Closes the link gap between `.o` and the runnable binary. |

A minimal pure-Python static ELF64 linker (`link_executable` in `lang/ode_exec.py`, keeping `lang/ode_audit.py` strictly `ET_REL`-only) links Bob's compiled `.o` with Alice's proof-carrying BLAKE3 `.o` into this exact layout: `PT_LOAD[0]` (`PF_R`, ELF header + program headers + optional `.rodata` at `0x400000`), `PT_LOAD[1]` (`PF_R | PF_X`, `.text` alone at `0x401000`), `PT_GNU_STACK` (`PF_R | PF_W`), plus non-allocated `.symtab`, `.strtab`, `.shstrtab`, `.ode.ocl`, and `.ode.proof`. Linking reuses Alice's embedded proof records from `alice_b3.o` without re-running the prover on Alice's code, then runs the full executable audit before publishing the binary.

## 6. Composition, Substitution, and Staging

### Vertical Slice 1 — End-to-End Bounded Static Executable
- **Alice's library:** one pure Ode 2.0 function `blake3_one_chunk(out: &out [u8; 32], msg: &[u8])` with `requires msg.len <= 1024`, proved and packed as a standalone proof-carrying `.o` on x86-64 and AArch64.
- **Bob's executable:** `_start` + pure `hex64_nl(out: &out [u8; 65], digest: &[u8; 32])`, proved against Alice's library contract, linked with Alice's `.o` into a static Linux ELF64 executable.
- **Carol's contract:** `executable { requires stdin.len <= 1024  ensures stdout == f0(stdin)  stack(...) }`.
- **Verification:** Direct Lean executable verifier (reading Carol's `.ocl` bytes natively) + Rust `ode-verify2`, plus live execution of the verified x86-64 Linux binary against official BLAKE3 test vectors (including 0 B, 1 B, 63 B, 64 B, 65 B, 1024 B, and short-read pipe inputs).

### Vertical Slice 2 — Full Streaming BLAKE3 + Library Substitution
- **Alice's streaming library:** `b3_init`, `b3_update`, `b3_finalize` over a standard 1,824-byte stack-allocated BLAKE3 hasher state (54-entry CV stack + 64-byte block buffer + counter + lengths), matching the full BLAKE3 tree specification over arbitrary finite input lengths.
- **Second swappable Alice library:** a distinct implementation (e.g., SIMD chunk compression vs. scalar) meeting the exact same library contract ID. Linking Bob's same `.o` and proof with either library produces a verified executable satisfying Carol's same executable contract.
- **Carol's contract:** `executable { ensures stdout == f0(stdin)  stack(...) }` (removing the `1024`-byte bound).

## 7. Reliance Set and Required Adversarial Controls

When Carol's verifier returns `shown` on Bob's executable, Carol relies on:
1. The Lean soundness argument (for the machine model, `Exec.lean`, and direct `.ocl` reader) and the independent Rust cross-check.
2. The static ELF64 loader/decoder invariants connecting the executable's `PT_LOAD` segments to the decoded programs and read-only data.
3. The instruction tables (`core/x86.tab`, `arm64/arm64.tab`).
4. The Linux kernel implementing static ELF64 loading (16-byte-aligned stack with at least `stack` writable bytes, W^X mapping) and `read(0, ...)`, `write(1, ...)`, `exit_group(...)` as modeled, plus the CPU implementing the ISA.

Carol does **not** rely on Bob's compiler or prover, Alice's compiler or prover, libc, a dynamic loader, or an intermediate Python contract translator once direct `.ocl` reading is wired into Lean.

Every implementation pass must include causal negative controls verifying that the verifier **refuses** binaries that:
1. execute any syscall outside `{read(0, ...), write(1, ...), exit_group(...)}` (such as `openat`, `write(2, ...)`, or `socket`),
2. assume a single `read` returns all of `stdin` or a single `write` writes all 65 bytes,
3. ignore a negative errno return from `read` or `write` and exit `0`,
4. exit nonzero when no kernel I/O error occurred,
5. omit the trailing `\n`, emit uppercase hex, or compute the wrong digest,
6. return via `ret` in `_start` or exceed `stack(N)`,
7. issue a syscall inside a pure library function (`Meets`),
8. include `PT_INTERP`, `PT_DYNAMIC`, a writable-and-executable `PT_LOAD`, an executable `PT_GNU_STACK`, `SHT_INIT_ARRAY`, or executable bytes outside decoded functions, or
9. fail to match Carol's independently chosen contract bytes or digest.

## 8. Discipline Meters

- **Meter 1 (`ODE.pdf` / EBNF):** `+1` top-level declaration (`executable`), `+2` built-in stream names (`stdin`, `stdout`) in executable clauses.
- **Meter 2 (verifier size & proofs):** `Core.lean` and all 20 `Sound*.lean` files remain intact for pure functions (zero changes to the 11 protected theorems in `proof-core/test_sound.py`); `Exec.lean` + `ExecVerify.lean` + `SoundExec.lean` are modular additions; ISA tables grow by `+1` row each (`x86.tab`: 118 -> 119, `arm64.tab`: 76 -> 77).
