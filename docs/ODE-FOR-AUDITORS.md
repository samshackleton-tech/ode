# Ode for Security Auditors

You have a proof-carrying library and a contract you expect it to meet. You want to know
whether the machine instructions deliver that result. You do not need the implementation source
or the prover. You do need to review the contract and decide whether its assumptions hold at
each call.

## 1. Start From the Binary

Start with the relocatable ELF64 object that will go to the linker. It must contain exactly
one `.accord.proof` section. A missing proof stops the audit. No other file can supply it,
and the audit never runs a prover. Even a function needing no steps has a `for NAME` header.

Take the expected ID from a contract you reviewed, not from the delivered object. The
example below checks `all_zero`: is every byte in a slice zero? Section 2 gives its
contract. Here `ode` stands for `python3 lang/ode_tool.py` from the repository root.

```sh
ode audit all_zero.o --verifier both \
    --expect-contract zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa
```

For an object with an embedded contract, this command:

1. Checks the canonical contract in `.accord` against your expected ID.
2. Decodes the instructions into a statement, with the contracts of any private helpers, and asks
   both verifiers to check the proof. Each verifier reads the contract you chose from its text.
3. Requires the object to be, byte for byte, the file `ode pack` writes for its code, constants,
   calls, names, contract and proof. A linker acts on more than those: it can merge equal pieces of
   a section, apply other kinds of relocation, take code from an LTO section or add startup hooks.
   An object that asks for any of this is refused. Every byte of `.text` has to belong to a decoded
   function or to validated padding.
4. Prints the full **52-character lowercase base-32 BLAKE3 hashes** (RFC 4648 base-32 without
   padding: letters `a–z` and digits `2–7`) of both the binary and its canonical contract.
   The coverage line wraps here to fit:

```text
BINARY:   all_zero.o
  AUDIT MODE:        match independently expected contract
  TARGET:            arm64
  ABI:               AAPCS64 (arm64 C ABI)
  BLAKE3(binary):    i55jndng5tudp7wbmy6vroa7jpupmjnghrcivaeael7u3jbedzjq
  BLAKE3(contract):  zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa  (embedded .accord)
  SYMBOL:            accord_zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa
  OBLIGATIONS:       requires=0, needs=none, stack=0
  TRACE POLICY:      a0, a0.len
  COVERAGE:          100% of .text (1 function, 13 instructions, 52/52 B;
                     1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)
  PROOF:             1467 B in .accord.proof
  FRONT END:         ELF64 + decoder (Python)
  VERIFIERS:         odeverify (shown), verify2 (shown)
  VERDICT:           shown
```

`ode audit` separates expectation flags from display flags and always reports which of three modes occurred:

1. **`match independently expected contract`** (`--expect-contract ID` and/or `--contract FILE`): the release-gate mode. Every supplied expectation must match `.accord` (mismatches always return `refused` and never fall back to review).
2. **`review embedded contract`** (`--show-contract`, without an expectation): prints the embedded canonical `.accord` text (optionally rendered with local `--glossary G` display names outside the hash; `--glossary` requires `--show-contract`).
3. **`validate embedded contract`** (neither flag): checks internal consistency of `.text`, `.accord`, and `.accord.proof`, without checking against any external expectation.

The example selects both independent verifiers: Lean’s `odeverify` and Rust’s `ode-verify2`.
Use `--verifier verify2` to run the Rust verifier without Lean. Both receive the same decoded
statement from the Python front end. Compare `TARGET` with the processor you will run on
and `ABI` with the calling convention your caller uses. The contract ID alone selects neither.

Check `OBLIGATIONS` against the actual addresses at each call. A word run has a
four-byte alignment requirement even if the instruction can load from any address.
`aligned(a0, 4)` means the address of `a0` must be a multiple of four.
`disjoint(a0, a1, 1)` means the buffers must share no byte. The audit reports these
requirements from the entry statement sent to the verifiers. To accept byte slices
at any address, ask for byte parameters and use `words` and `bytes_of` in the equation.

The front end takes the code, contract and proof from one snapshot. It reads helper source at the
start and gives each verifier the exact bytes that follow. Without a helper block, that
means the entire `.accord.proof` section. Both verifiers accept LF and CRLF. Converting line endings could
conceal a lone carriage return that both would reject. See [proof records](../proof-core/README.md#proof-records).

![The library goes to a shared reader before the two verifiers check the decoded statement.](../paper/figures/fig5-bundle.svg)

### Canonical-Text Contract Identifiers

An Ode contract has **no author-chosen name**; its identifier is the 52-character lowercase base-32 BLAKE3-256 digest of its canonical Ode 2.0 `.acc` text (a canonical-text identifier, not an equivalence test for algebraically distinct formulas). Every caller obligation—including refinement bounds, `requires`, `needs`, `stack`, parameter modes (read-only unmarked, `out`, `mut`), `ensures`, `decreases`, `vartime` types, and `reveal` clauses—enters `.accord` and its digest, while author names, comments, register `calling` clauses, and local `frame(arch)` placement are stripped. Implementations on x86-64 and AArch64 share one identifier whenever their entire canonical contracts match, and receive distinct identifiers whenever any definition, clause, or caller duty differs (such as `stack(8)` vs. `stack(16)`, `needs(avx)`, or different alignment). Every exported linker symbol is `accord_<52-character-hash>`, so a contract mismatch fails at link time as well as during `ode audit`.

When you already know the expected contract hash (for example, from a prior review or registry),
pass it to `--expect-contract` so the tool checks it:

```sh
ode audit path/to/binary \
    --expect-contract zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa
```

Two contracts can describe the same instructions. Changing a caller duty, such as
allowing a larger stack frame, changes the ID. The match is exact: a proof for one
ID does not count as a proof for the other. The `use` declarations in `.ode` select
source modules, not contracts. Each standalone `.acc` includes its own definitions.

Standalone `.acc` files produced by `ode canon --out-dir` are named by their 52-character hash
(`<52-character-hash>.acc`). Whenever `ode audit --contract` or `ode spec-test` reads a
hash-named `.acc` file, it hashes the file's contents and refuses if the contents do not match the
filename.

To inspect the exact canonical contract text that was verified—or render it with your own local
glossary of human-readable names—run:

```sh
ode audit --show-contract path/to/binary
ode audit --show-contract --glossary my_names.json path/to/binary
```

---

## 2. Read and Test the Contract

A matching digest identifies the canonical text. A sound verifier's acceptance establishes
that the decoded instructions meet the contract it read on every admissible input, under the
instruction-table semantics. For the conclusion about the object and the text, you also rely on
that reader, and on the front end's decoding and binding.

Both verifiers read the `.acc` text themselves, of a function and of an executable. To see what
each makes of it, run `odeverify --read CONTRACT.acc` or `ode-verify2 --read CONTRACT.acc`: each
prints the conditions, the promises and the definitions as the terms it checks. The contracts of
private helpers come from the author as lines of the statement. A mistake there can make a proof
fail, but cannot change what is shown of the function you asked about.

The prover uses a third translation, `lang/ode2_ocl.py`. `lang/test_function_contracts.py` compares
all three, and `lang/test_meaning.py` holds them against `lang/meaning.py`, a short evaluator that
states what each operation means. Both use random contracts and the contracts in this repository.

Read the mathematical definitions as carefully as the machine function's signature. The
statement omits parameter and result types on `spec fn` definitions. Check that every call
supplies the right kinds of values, including arguments the function ignores, and that every
arm returns the declared kind. A wrap such as `x +% y` works at the width of its operands
(Language Report, Table 1), so check the declared widths of the values it combines. Check definedness and termination on the intended domain.
The machine verdict does not establish all these properties.

### A complete canonical Ode 2.0 contract example

Below is the exact canonical Ode 2.0 `.acc` contract whose 52-character base-32 BLAKE3 hash is
`zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa`. Every helper and parameter uses a neutral
slot (`f0`, `f1`, `a0`, `a1`); author-chosen names live in an optional glossary file.

```accord
spec fn f1(a0: []u8, a1: nat) -> bool
    requires a1 <= a0.len
    decreases a0.len - a1
{
    if a1 == a0.len { true } else if a0[a1] != 0 { false } else { f1(a0, a1 + 1) }
}

spec fn f0(a0: []u8) -> bool
{
    f1(a0, 0)
}

contract (a0: []vartime u8) -> vartime bool {
    ensures result == f0(a0)
    stack(0)
}
```

In this example `f0` calls `f1` with a slice and the number zero. Each recursive call has the
same slice and an index one larger. The guard ensures that the next index is at most the length,
so the measure decreases and the result is a Boolean. On the empty slice the first arm gives
`true` without a read.

For every valid input, the object may read the slice but write no caller memory. It must return
`f0(a0)`, use no local stack and terminate. The early exit is permitted because the contract allows
the trace to depend on the bytes. Check whether that permission suits your callers.

### Contract Clauses at a Glance

The table pairs common contract clauses with the questions they leave for the caller.

| Clause / Type | What the verifier proves | What you need to check |
|---|---|---|
| `a0: []T` / `[N]T` / `out a0: [N]T` / `mut a0: [N]T` | Buffer passed by pointer (`[]T` adds a trailing `uint64_t` length register); unmarked is read-only, `out` is write-only and disjoint, `mut` is exclusive in-out. | Buffer sizes, element widths, and aliasing match what callers pass. |
| `a1: u64 in lo..hi` / `u32` / `u8` / `bool` | Bounded unsigned integer argument (passed in a full-width 64-bit register). | Bounds and sentinel values match what callers expect. |
| `requires COND` | Assumed true at entry (for example, `disjoint(a0, a1, 64)`, `aligned(a0, 64)`, `a0.len <= 1000`). | Callers actually satisfy alignment, granule disjointness, and bounds, and the preconditions are not contradictory. |
| `ensures result == EXPR` | Binary returns `EXPR` on every valid input. | Edge cases (empty, maximum-length, boundary inputs) match the intended behavior. |
| `ensures a0[0..8] == EXPR` | Binary writes `EXPR` into words 0 to 7 of `a0`. In the order written, the clauses about `a0` cover each of its words once. | Each part matches the intended behavior. |
| `ensures a0 == EXPR` | Binary writes `EXPR` (e.g., byte comprehension or `le_bytes(w, [...])`) into `out`/`mut` parameter `a0`. | Every output byte or word matches the intended behavior. |
| `stack(N)` (or formula) | Binary uses at most `N` bytes of stack (including callees). | Fits inside the caller's stack budget. |
| `decreases EXPR` on a recursive machine function | The measure strictly decreases at recursive calls. | Check a recursive `spec fn` separately. A measure in a definition is not a termination proof. |
| `needs(avx, avx512)` | Binary uses only instructions from the listed CPU features. | Callers check CPU features before calling the function. |

### Testing the contract on concrete vectors

To evaluate any `spec fn` inside a `.acc` contract on RFC vectors, boundary inputs, or regression
cases:

```sh
order=zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa.acc
ode spec-test "$order" --call f0 --arg "[0, 0]"   # -> 1 (true)
ode spec-test "$order" --call f0 --arg "[0, 7]"   # -> 0 (false)
```

---

## 3. Recording Your Audit Result

When reporting your conclusion to your client, record **both** full 52-character base-32 BLAKE3
hashes from `ode audit`:

- **`BLAKE3(binary)`** covers every byte of the library, including its proof.
- **`BLAKE3(contract)`** binds your audit to the exact canonical contract text that the binary was
  proved to satisfy, so your client can check it automatically with `--expect-contract`.

---

## Advanced Chapter A: Auditing Timing Side Channels

*Read this chapter when the code handles keys, authentication tags, passwords, or other data that
must be kept out of timing side channels.*

Ode 2.0 contracts govern which inputs may affect **instructions executed** and **memory addresses
read or written** through `vartime`-qualified types and optional `reveal` clauses:

- **Default (no `vartime` qualifier and no `reveal` clause):** No scalar parameter and no buffer byte
  may influence control flow or memory addresses. For example, our `std/xxh64.ode` avalanche
  contract omits `vartime` everywhere:
  ```accord
  contract (a0: u64) -> u64 {
      ensures result == f0(a0)
      stack(32)
  }
  ```
  A `shown` verdict proves that `a0` never affects which instructions run or which memory addresses
  are touched.
- **Explicit `vartime` types and `reveal` clauses:** Marking `a0: []vartime u8` or `a1: vartime u64`, or
  adding `reveal f1(a0, a1)` for a tag comparison, permits trace dependence only on the listed
  values. Every parameter without `vartime` is kept out of the timing trace (for `[]u8`, only the
  slice length `a0.len` may appear in the trace).

**Scope of the trace theorem:** `Ode.verify_all_trace` guarantees identical instruction streams and
memory-address sequences across runs that agree on the permitted trace inputs. It does not model
data-dependent arithmetic latency on specific CPUs, power or electromagnetic leakage, or speculative
execution (Spectre/Meltdown).

---

## Advanced Chapter B: Mixed-Language Binaries (Ode Linked With Rust or C)

The audit stops at the relocatable ELF object. From there you rely on the linker to copy `.text` and
`.rodata` as they are and to fill in the listed calls and data references; an accepted object asks
it for nothing else. Check that the linker and loader preserve the verified spans, apply the
intended direct call relocations within range and resolve the right entry point. Check the calling
convention and each caller's obligations. Audit other objects separately. A verdict on one object is
not coverage of the final executable.

Where legacy C or Rust callers expect a fixed legacy name, keep that alias as a one-line wrapper
outside Ode pointing to `accord_<52-character-hash>`, so the link still fails if the contract changes.

### An object that calls a function it has not got

Bob's function may call one of Alice's that he knows only by its contract. His object then has the
undefined symbol `accord_<ID>`, and nothing else of hers. Choose her contract as you choose his, and
give its text:

```sh
./ode audit bob.o --expect-contract $BOBS_ID --requires answer.acc --verifier both
```

`CONDITIONAL` means that his function keeps his contract in every program in which hers keeps hers
(exit 0, JSON `verdict` is `null`). Without `--requires`, or with any other contracts than those his
object names, it is refused.

When you have her object, make one of the two, and audit that like any other:

```sh
./ode link bob.o answer.o --out both.o
./ode audit both.o --expect-contract $BOBS_ID --verifier both
```

You need not rely on `ode link`, since the last line checks what it wrote. It refuses contracts that
rely on each other. Think of two functions that call each other for ever: each keeps its contract if
the other does, and neither ever returns.

### Checking two deliveries in either order

For a [worked BLAKE3 example](../examples/b3stdin/), choose the directory `A` of hash-named
`.acc` contracts and the executable contract `B.acc`. Keep your own copies. Check the two archives
in either order:

```sh
./ode audit library.a --contract A --verifier both
./ode audit runner.a --requires A --contract B.acc --verifier both
```

`CONDITIONAL` again means that the proof holds given exactly the listed contracts. It gives no verdict
on a finished executable. Each real function still needs its own embedded evidence.
The archives use numbered Unix `ar` members, with the entry object first in the runner. The
names of the members play no part in binding a call.

After both arrive, `ode link-exec` checks both snapshots, resolves calls by contract ID, checks
that the entry instructions still make the same calls, then audits all of the executable before
writing it. Lean also proves that the two verdicts add up without this last audit
([`program_adds_up`](../proof-core/SoundProgram.lean)): a program that contains the runner and the functions keeps
B, if each of them was shown by itself to keep its contract. The theorem is about decoded programs. It does not
prove the archive reader, the ELF decoder or the linker.

### Auditing standalone static Linux ELF64 executables (`ET_EXEC`)

`./ode audit` also audits standalone zero-libc static Linux ELF64 executables (`ET_EXEC`) produced
by `./ode build-exec` or `./ode link-exec`:

```sh
./ode audit path/to/b3stdin --verifier both \
    --contract examples/b3stdin/carol_b3stdin_stream_x86_64.acc
```

For an `ET_EXEC` binary, the auditor enforces strict W^X static layout (only `PT_LOAD` and
non-executable `PT_GNU_STACK`, zero writable `PT_LOAD` segments, 4 KiB page alignment, zero
dynamic loader or startup hooks, zero external `SHN_UNDEF` symbols, `e_entry == _start`, and 100%
`.text` coverage with NOP-only padding). Both `odeverify --exec` (Lean 4) and `ode-verify2 --exec`
(Rust) parse Carol's raw `.acc` bytes directly, require exact byte equality with the embedded
`.accord`, verify every pure callee, and verify `_start` against the modeled Linux `read(0, ...)`,
`write(1, ...)`, and `exit_group(...)` syscall outcomes (including arbitrary short reads, short
writes, and negative errno returns). Termination and I/O guarantees hold under the modeled syscall
outcomes (assuming stack availability, declared CPU features, syscall return progress, and absence
of external signals such as `SIGPIPE`). For the link between ELF bytes, pure-callee statements, and
the executable verdict, Carol still relies on the shared Python ELF decoder and statement builder.
Lean's theorems about programs (`verifyProgram_sound`, `program_adds_up`, `verifyExec_sound`,
`verifyExecBytes_sound` and `verifyExecBytes_sound_closed`) are checked beside those about functions
by `proof-core/test_sound.py`.

---

## Advanced Chapter C: Installing and Verifying Ode Itself

*Read this chapter if you want to build `odeverify` from source, check its Lean 4 soundness proof,
or review the exact reliance set behind a `shown` verdict.*

### Building `odeverify` and checking its soundness proof

```sh
cd proof-core && lake build odeverify && cd ..
python3 -m unittest proof-core/test_sound.py
```

The test checks the statements of the main results and asks Lean for their axiom dependencies
(`propext`, `Classical.choice` and `Quot.sound`). The [soundness argument](../proof-core/README.md)
concerns the decoded program. It does not cover the input readers, the Python front end or the
Rust verifier.

### What you rely on

The [Language Report](../paper/ODE.pdf) explains each part of this argument. Its [generated
counts](../paper/facts.json) give the sizes of the readers, verifiers, proofs and tables.
The table below separates the common assumptions from those that depend on verifier selection.

| Selection | What connects acceptance to the result you want |
|---|---|
| Every mode | Your choice of contract, target and ABI; correct ELF handling, decoding and binding; the instruction tables and their correspondence to the machine. |
| `--verifier odeverify` | The Lean proof, kernel and axioms, its readers of the contract, statement and proof, and faithful compilation of the executable. |
| `--verifier verify2` | The independent Rust implementation, its readers, dependencies and compiler. The Lean proof does not extend to Rust. |
| `--verifier both` | Both must accept. A disagreement stops the audit. Agreement cannot detect an error common to both inputs, such as a mistake in the specification. |

### Where to go next

- The Ode Language Report: [`paper/ODE.pdf`](../paper/ODE.pdf)
- Practitioner's Quickstart: [`paper/quickstart.pdf`](../paper/quickstart.pdf) / [`docs/QUICKSTART.md`](QUICKSTART.md)
- Verified catalog across x86-64 and AArch64: [`CATALOG.md`](../CATALOG.md)
