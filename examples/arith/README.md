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

- Contract ID: `kqsfb5mw5febtzvowlj3g55aicum4fsaf2ofienu3ing5ip4qaua`
- Exported C-ABI symbol: `ode_kqsfb5mw5febtzvowlj3g55aicum4fsaf2ofienu3ing5ip4qaua`
- Signature: `refute_check(given: &[trace u8], proof: &[trace u8]) -> trace u64<0..2>`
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
| `test_arith_verifier.py` | Full end-to-end pack, receive, negative-control, native adversarial, and shadow test suite |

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

Run the full automated suite (packs both targets, runs Lean receipts with all
48 controls on both targets, checks mutated-binary refusal, runs 46 adversarial
native cases, and replays real Ode objects in shadow mode):

```sh
ODE_PROOF_CACHE=0 python3 -B examples/arith/test_arith_verifier.py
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
  the Python harness that extracts `given` and `proof` slices from `.ode.proof`
  sections. `shadow.py` links only the audited `.text` bytes and checks byte
  identity at the runtime address before calling the entry point.
- **Not yet covered:** parsing and decoding the surrounding proof file (ELF
  headers, symbolic execution records, and `t` records outside `r ... s ... q`),
  premises with integers of magnitude `>= 2^126`, proofs with more than `256`
  total rows, or slices larger than `1 MiB`.
