# Proof-carrying arithmetic refutation verifier

An Accord verifier has to decide whether a candidate linear-arithmetic proof
(`r ... s ... q` records) actually derives a contradiction from a fixed list
of premises supplied by the caller. This directory builds that decision in
High-Level Ode, verifies the resulting x86-64 and AArch64 machine code with
both `odeverify` and `verify2`, and proves in Lean 4 that any binary meeting
this contract and returning `1` implies mathematical unsatisfiability of the
caller's premises via `proof-core/Arithmetic.lean:refutes_sound`.

This work runs alongside `odeverify` and `verify2` in shadow mode; it does not
replace either verifier or claim proof authority over `ode audit`.

## Contract and declared domain

Both `x86_64` and `arm64` objects carry the exact same content-addressed
contract:

- Contract ID: `fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca`
- Exported C-ABI symbol: `accord_fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca`
- Signature: `refute_check(given: []vartime u8, proof: []vartime u8) -> vartime u64 in 0..2`
- Stack budget: `106496` bytes (`needs=none`, `100%` of `.text` covered)

The verifier checks raw ASCII bytes against an explicitly bounded domain and
returns `0` (refused) on any syntax error, missing premise, invalid step,
inexact coefficient division, or value outside the domain. It never silently
wraps or truncates an integer. The table below lists each explicit limit and
the corresponding behavior when exceeded.

| Dimension | Supported domain | Outside domain |
|---|---|---|
| Input slice size | `given.len <= 1048576`, `proof.len <= 1048576` | Contract precondition (`requires`) |
| Total rows in one proof | `n_starts + n_steps <= 256` (`n_starts >= 1`) | Returns `0` |
| Signed integer values and intermediates | Strictly in `(-2^126, +2^126)` | Returns `0` (sentinel `0` in biased code) |
| Line endings and characters | Printable ASCII `32..=126`, LF or CRLF (no lone CR) | Returns `0` |
| Row syntax (`given` and `r` lines) | `r` followed by decimal or lowercase `0x` hex ints, no trailing zero coeff | Returns `0` |
| Step syntax (`s` lines) | `s i a j b d` with five decimal naturals, `i, j < row`, `a, b, d > 0` | Returns `0` |
| Proof grammar | One or more `r` lines, zero or more `s` lines, one `q` line; optional blank lines | Returns `0` |

Signed integers `v` in `(-2^126, +2^126)` are encoded as biased naturals
`v + 2^126` in `[1, 2^127 - 1]` across two 64-bit limbs, with `0` reserved as
the unique error sentinel and `2^126` as the unique canonical zero. Arbitrary
variable-by-variable multiplication and division use MSB-first 126-bit binary
shift-add and binary restoring division over constant `2`, so the existing
Lean and Rust verifiers check the full program without any change to
`proof-core/` or the ISA tables. Columns are evaluated recursively by row
index (`decreases row`), and sink steps (derived rows that no later step
references) are explicitly checked on every column so an invalid or inexact
dead step is refused just as in `Ode.Arithmetic.verify`.

## Files

The table below summarizes each source file in this directory and its role.

| File | Role |
|---|---|
| `spec.ode` | Specification functions (`refutes_bytes` and its 45 helpers) |
| `refute.ode` | High-Level Ode implementation (`refute_check` plus 38 local helpers) |
| `RefuteArith.lean` | Lean proof that biased 126-bit add, multiply, floor division, and exact division match exact `Int` arithmetic |
| `RefuteParse.lean` | Lean proof of line/token bounds and integer parsing against `readNatBytes` and `readIntBytes` |
| `RefuteModel.lean` | Independent `parseGiven` / `parseProof` decoders and pure-Lean mirror of `spec.ode` |
| `RefuteLines.lean` | Lean proof of `r`, `s`, and `q` line validators and row equality |
| `RefuteScan.lean` | Lean proof of `givenValid`, `rowInGiven` (`allAmong`), and `proofScan` |
| `RefuteVerify.lean` | Lean proof of `refutesBytes_sound` anchored to `Ode.Arithmetic.refutes_sound` |
| `RefuteDefs.lean` | The 46 canonical decoded `Def` equations (`f0..f45`), `Shape`, and structural `evalBody_sound` |
| `RefuteBridge1.lean`, `RefuteBridge2.lean`, `RefuteBridge3.lean` | Lean bridge proving `Value ds env (call "f0" [a0, a1]) (.int (refutesBytes g s))` under `Shape ds` |
| `Refute.lean` | Recipient receipt composing `Ode.verify_all_sound`, `f0_gives`, `refutesBytes_sound`, and `Ode.readInt` agreement |
| `receive.py` | Audits a delivery with both verifiers, runs `Refute.lean`, checks `#print axioms`, and exercises 48 negative controls |
| `shadow.py` | Loads only verified `.text` bytes (checking runtime byte identity) and replays real `.o` proof groups in shadow mode |
| `test_arith_verifier.py` | Full end-to-end pack, receive, negative-control, native adversarial, and shadow test suite for `refute_check` |
| `stream_spec.ode`, `stream.ode` | Alice's multi-group framed stream verifier (`check_stream`, `<= 32768` B, `---` / `===` framing) |
| `bob_fmt.ode`, `bob_runner.py` | Bob's independent formatter (`fmt_verdict`) and zero-libc Linux `_start` runner builder (uses only Carol's Orders A and B) |
| `orders/p4pmfn4ghn4arfkzdy5d477mu6ydpz72ru463to4pxgcrcui5cza.acc` | Carol's cross-ISA Library Order A (`check_stream`, `stack(110592)`, `needs=none`) |
| `carol_arith_verify.acc` | Carol's cross-ISA Executable Contract B (`stdin.len <= 32768`, `stdout == verdict_line(f0(stdin))`, `stack(147456)`, `needs=none`) |
| `ArithStream.lean` | Lean sub-slice shift-invariance proof (`refutesRange_eq_refutesBytes`) and multi-group `verdictLine_sound` |
| `ArithExecDefs.lean`, `ArithExecBridge1..3.lean` | The 51 canonical `Def` equations of `carol_arith_verify.acc` (`Shape`) and proof of `verdict_gives` |
| `ArithExec.lean` | Executable receipt composing `ExecRead.parseExecOcl`, `Ode.verify_all_sound`, `Ode.SoundExec.verifyExecBytes_sound_closed`, `verdict_gives`, and `verdictLine_sound` |
| `exec_receive.py` | Audits a standalone `arith-verify` binary with both verifiers, runs `ArithExec.lean`, checks `#print axioms`, and exercises 57 negative controls |
| `test_arith_exec.py` | End-to-end Bob-first / Alice-independent / Carol-link test suite across both ISAs plus live zero-libc Linux execution |

## Standalone zero-libc static Linux executable (`arith-verify`)

To eliminate Python, libc, and `ctypes` from Carol's execution path and exercise
independent three-party composition (`ode_link.link`), the same 126-bit
verifier also composes into a standalone static Linux ELF64 executable on both
`x86-64` and `arm64`:

- **Library Order A** (`orders/p4pmfn4ghn4arfkzdy5d477mu6ydpz72ru463to4pxgcrcui5cza.acc`):
  identical cross-ISA contract ID `p4pmfn4ghn4arfkzdy5d477mu6ydpz72ru463to4pxgcrcui5cza`,
  `requires a1.len <= 32768`, `needs=none`, `stack(110592)`.
- **Executable Contract B** (`carol_arith_verify.acc`):
  identical cross-ISA contract ID `rr2sydhldqwadx3cijlot6lgs4dy3i3l6tpw6w2y2ld5me7atypa`,
  `requires stdin.len <= 32768`, `ensures stdout == verdict_line(f0(stdin))`,
  `needs=none`, `stack(147456)`.
- **Stream grammar on `stdin`**: one or more `(given, proof)` groups separated
  by exact 3-byte `===` lines, with each group split into `given` and `proof`
  by an exact 3-byte `---` line (LF or CRLF, never lone CR). Writes `"1\n"` to
  `stdout` (exit `0`) iff every group in `stdin` is a valid refutation of its
  own premises within the declared domain, and `"0\n"` (exit `0`) otherwise
  (nonzero exit on Linux I/O error).
- **Independent builds**: Bob builds `runner.a` (`_start` + `bob_fmt.o`) using
  only Orders A and B, with zero access to Alice's `stream.ode` or binary;
  Carol audits `runner.a` conditionally before Alice delivers anything. Alice
  builds `library.a` (`stream.o`) against Order A alone. Carol links both with
  `ode_link.link` (zero compiler, zero prover), audits the final static ELF64
  executable with both `odeverify --exec` and `ode-verify2 --exec`, and runs
  `exec_receive.py --controls` (`ArithExec.lean`, 57 negative controls).

## How to run

Build `SoundTop`, `odeverify`, and `ode-verify2` in `proof-core/` first.

Pack and dual-verify for either target:

```sh
ODE_PROOF_CACHE=0 ./ode pack examples/arith/refute.ode --out /tmp/refute_x86.o --fn refute_check --c-abi --target x86_64 --verifier both
ODE_PROOF_CACHE=0 ./ode pack examples/arith/refute.ode --out /tmp/refute_arm.o --fn refute_check --c-abi --target arm64 --verifier both
```

Run the independent Lean receipt and all 48 negative controls (mutating every
canonical equation `f0..f45`, the stack budget, and the embedded proof):

```sh
python3 -I -B examples/arith/receive.py x86_64 /tmp/refute_x86.o --controls
python3 -I -B examples/arith/receive.py arm64 /tmp/refute_arm.o --controls
```

Replay real embedded arithmetic proof groups in shadow mode on the host
architecture (also testing every group with one required premise removed while
holding the proof bytes fixed):

```sh
python3 -I -B examples/arith/shadow.py /tmp/refute_x86.o /tmp/refute_x86.o
```

Run the full automated suites (library `refute_check` and standalone executable
`arith-verify` across both ISAs, Lean receipts, all negative controls, and live
native execution):

```sh
ODE_PROOF_CACHE=0 python3 -B examples/arith/test_arith_verifier.py
ODE_PROOF_CACHE=0 python3 -B examples/arith/test_arith_exec.py
```

Run the standalone static Linux executable directly from a shell:

```sh
printf 'r -1\n---\nr -1\nq\n' | /tmp/arith-verify-x86      # writes 1
printf 'r 0 1\n---\nr -1\nq\n' | /tmp/arith-verify-x86     # writes 0
```

## Reliance set and explicit limits

For the conclusion that running the loaded `refute_check` machine code on
`(given, proof)` in memory and observing return value `1` implies
`forall v, not (forall r in gs, r.holds v)` where `gs` is the decoded premise
list:

- **Carol's mathematical receipt (`receive.py` + `Refute.lean`)** relies on the
  Lean 4 kernel (standard axioms `[propext, Classical.choice, Quot.sound]`
  only), `proof-core/Machine.lean`, `Contract.lean`, `Arithmetic.lean`,
  `SoundTop.lean`, `Reader.lean`, the ISA table (`core/x86.tab` or
  `arm64/arm64.tab`), and the Python ELF-to-statement decoder (`statement.py`
  and `ode_audit.py`). It does not rely on the Ode compiler, proof search, or
  executing the submitted binary.
- **Native shadow execution (`shadow.py`)** additionally relies on the host
  CPU matching the ISA model, the OS loader and `ctypes` ABI call wrapper, and
  the Python harness that extracts `given` and `proof` slices from `.accord.proof`
  sections. `shadow.py` links only the audited `.text` bytes and checks byte
  identity at the runtime address before calling the entry point.
- **Carol's executable receipt (`exec_receive.py` + `ArithExec.lean`)** parses
  Carol's raw `carol_arith_verify.acc` directly inside Lean
  (`ExecRead.parseExecOcl`), checks byte equality with embedded `.accord`,
  re-verifies all 44 pure functions (`verdictAll`) and `_start` (`verifyExec`),
  and relies on the Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`),
  `SoundTop.lean`, `SoundExec.lean`, the ISA table, and the ELF64 instruction
  decoder. Running the resulting static Linux ELF64 executable directly relies
  only on the Linux kernel (`read(0)` / `write(1)` / `exit_group`) and the host
  CPU matching the ISA model, with no Python, libc, or `ctypes` in the decision
  path.
- **Not yet covered:** parsing and decoding the surrounding proof file (ELF
  headers, symbolic execution records, and `t` records outside `r ... s ... q`),
  premises with integers of magnitude `>= 2^126`, proofs with more than `256`
  total rows, single-call slices larger than `1 MiB`, or standalone `stdin`
  streams larger than `32768` bytes.
