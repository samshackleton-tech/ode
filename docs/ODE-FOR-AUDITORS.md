# Ode for Security Auditors

You have a proof-carrying library and a contract you expect it to meet. You want to know
whether the machine instructions deliver that result. You do not need the implementation source
or the prover. You do need to review the contract and decide whether its assumptions hold at
each call.

## 1. Start From the File

Start with the ELF64 object that Ode made and that will go to the linker, or with a Linux program
from `ode link` or `ode build-exec`. Its proof is inside it, in the section `.accord.proof`. No other
file can supply one, and the audit never runs a prover.

Take the ID from a contract you reviewed, not from the delivered file. The example below checks
`all_zero`: is every byte in a slice zero? Section 2 gives its contract. Run the commands from the
root of the repository.

```sh
./ode audit all_zero.o --verifier both \
    --contract zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa
```

Two verifiers do the work, each for itself. You can ask them without `ode audit`:

```sh
proof-core/.lake/build/bin/odeverify \
    zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa all_zero.o
proof-core/verify2-rs/target/release/ode-verify2 \
    zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa all_zero.o
```

A verifier says `shown` when it has found all of this in the file:

1. The contract there has the BLAKE3 hash that you gave.
2. The proof shows that the instructions meet this contract. The verifier reads them from the bytes
   of the code, by the instruction table that it has inside.
3. The file is, byte for byte, the one that Ode writes for this code, contract and proof. A linker
   acts on more of a file than its code: it can merge equal pieces of a section, apply other kinds of
   relocation, take code from an LTO section or add startup hooks. A file that asks for any of this
   is refused.

`ode audit` prints the answers of the verifiers, what the contract asks of a caller, and the full
**52-character lowercase base-32 BLAKE3 hashes** (RFC 4648 base-32 without padding: letters `a–z` and
digits `2–7`) of the file and of its contract:

```text
BINARY:   all_zero.o
  AUDIT MODE:        match independently expected contract
  TARGET:            arm64
  ABI:               AAPCS64 (arm64 C ABI)
  BLAKE3(binary):    t6xl6h76imc3jqyzinpihwmu3gb22ph7dx4nu2cg5aknpukduxiq
  BLAKE3(contract):  zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa
  SYMBOL:            accord_zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa
  OBLIGATIONS:       requires=0, needs=none, stack=0
  RESULT TYPE:       vartime bool
  TRACE POLICY:      a0, a0.len
  CODE:              1 function, 52 B
  PROOF:             746 B in .accord.proof
  VERIFIERS:         odeverify (shown), verify2 (shown)
  VERDICT:           shown
```

`TRACE POLICY` lists what may influence which instructions run and which addresses they touch. Chapter A
explains it.

`ode audit` says in which of three modes it ran:

1. **`match independently expected contract`** (`--contract ID`): the mode for accepting a delivery. The contract in the file must have this ID. Any other is `refused`. Require the verdict `shown`, and not only exit status 0: with `--requires` (Chapter B) the audit also ends with 0 when its verdict depends on other functions.
2. **`review embedded contract`** (`--show-contract` without `--contract`): prints the embedded canonical `.accord` text (optionally rendered with local `--glossary G` display names outside the hash; `--glossary` requires `--show-contract`).
3. **`validate embedded contract`** (neither flag): says that the code meets the contract in the file, whatever that says. It is no reason to accept a delivery.

The example asks both verifiers: Lean’s `odeverify` and Rust’s `ode-verify2`. They share no code, but
both take the instruction tables and your contract as given. `--verifier verify2` needs no Lean. Compare `TARGET` with the processor you will run on and `ABI` with
the calling convention your caller uses. The contract ID alone selects neither.

At each call, check the types of the parameters and the printed `OBLIGATIONS`. Here `requires=0` says
only that the contract has no `requires` clause: the caller still has to pass a slice that can be read
over its whole length. A contract that reads words asks for `aligned(a0, 4)`, the address of `a0` being a
multiple of four, even where the instruction could load from any address.
`disjoint(a0, a1, 1)` means the buffers must share no byte. The audit prints these
requirements from the contract. To accept byte slices
at any address, ask for byte parameters and use `words` and `bytes_of` in the equation.

### Canonical-Text Contract Identifiers

An Ode contract has **no author-chosen name**. Its ID is the BLAKE3 hash of its canonical text, which is in the
section `.accord` of a file, or in an `.acc` file by itself. That text has what a caller owes (parameter
modes and ranges, `requires`, `needs`, `stack`), what the function promises (`ensures`, `decreases`), what
may show in its trace (`vartime`, `reveal`), and every definition that these use. It leaves out what the
author called things, comments, registers (`calling`) and the layout of his stack frame (`frame`).

The tools of `ode` refuse a contract whose text is not in canonical form. `ode canon FILE` prints the canonical
form and its ID.

So implementations for x86-64 and AArch64 have one ID when they meet the same contract. Contracts that differ
in anything have different IDs, even if one function meets both: `stack(8)` and `stack(16)`, or two formulas
that are equal by algebra. A proof for one ID does not count for the other.

The exported linker symbol is `accord_<ID>`. A caller that asks for one contract does not link with a function
that is named for another. The linker compares names and no proofs, so audit the object too.

Standalone `.acc` files produced by `ode canon --out-dir` are named by their 52-character hash
(`<52-character-hash>.acc`). A command that takes an ID finds the text by its hash, whatever the file
is called.

To inspect the exact canonical contract text that was verified—or render it with your own local
glossary of human-readable names—run:

```sh
./ode audit --show-contract path/to/binary
./ode audit --show-contract --glossary my_names.json path/to/binary
```

---

## 2. Read and Test the Contract

A matching digest identifies the canonical text. If the verifier is sound, the instructions in the
file meet the contract that it read there, on every admissible input, under the instruction-table
semantics. So you also rely on it to read the text as you do.

Each verifier reads the `.acc` text itself, for functions and for programs. To see what
it makes of the text, run `odeverify --read CONTRACT.acc` or `ode-verify2 --read CONTRACT.acc`: each
prints the conditions, the promises and the definitions as the terms it checks. The contracts of
private helpers come from the author, as lines of the proof section. A mistake there can make a proof
fail, but cannot change what is shown of the function you asked about.

The prover uses a third translation, `lang/ode2_ocl.py`. `lang/test_function_contracts.py` compares
all three, and `lang/test_meaning.py` holds them against `lang/meaning.py`, a short evaluator that
states what each operation means. Both use random contracts and the contracts in this repository.

Read the mathematical definitions as carefully as the machine function's signature. The verifiers
do not check the parameter and result types of `spec fn` definitions. Check that every call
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

| Clause or type | What it means | What you need to check |
|---|---|---|
| `a0: []T` / `[N]T` / `out a0: [N]T` / `mut a0: [N]T` | Buffer passed by pointer (`[]T` adds a trailing `uint64_t` length register); unmarked is read-only, `out` is write-only and disjoint, `mut` is exclusive in-out. | Buffer sizes, element widths, and aliasing match what callers pass. |
| `a1: u64 in lo..hi` / `u32` / `u8` / `bool` | Bounded unsigned integer argument (passed in a full-width 64-bit register). | Bounds and sentinel values match what callers expect. |
| `requires COND` | The proof assumes this at entry, and shows it of no call (for example, `disjoint(a0, a1, 64)`, `aligned(a0, 64)`, `a0.len <= 1000`). | Callers actually satisfy alignment, granule disjointness, and bounds, and the preconditions are not contradictory. |
| `ensures result == EXPR` | Binary returns `EXPR` on every valid input. | Edge cases (empty, maximum-length, boundary inputs) match the intended behavior. |
| `ensures a0[0..8] == EXPR` | Binary writes `EXPR` into words 0 to 7 of `a0`. In the order written, the clauses about `a0` cover each of its words once. | Each part matches the intended behavior. |
| `ensures a0 == EXPR` | Binary writes `EXPR` (e.g., byte comprehension or `le_bytes(w, [...])`) into `out`/`mut` parameter `a0`. | Every output byte or word matches the intended behavior. |
| `stack(N)` (or formula) | Binary uses at most `N` bytes of stack (including callees). | Fits inside the caller's stack budget. |
| `decreases EXPR` on a recursive machine function | The measure strictly decreases at recursive calls. | Check a recursive `spec fn` separately. A measure in a definition is not a termination proof. |
| `needs(avx, avx512)` | Binary uses only instructions from the listed CPU features. | Callers check CPU features before calling the function. |

### Testing the contract on concrete vectors

Save the text of the contract, for example from `ode audit --show-contract`. Then evaluate any of its
definitions on vectors of a standard, on inputs at the boundaries, or on cases from earlier faults:

```sh
contract=zwmdaxbjvf2dgrdjcyg6elrsioru5p7cxxg3taknrdea6byti3aa.acc
./ode spec-test "$contract" --call f0 --arg "[0, 0]"   # -> 1 (true)
./ode spec-test "$contract" --call f0 --arg "[0, 7]"   # -> 0 (false)
```

---

## 3. Recording Your Audit Result

When reporting your conclusion to your client, record **both** full 52-character base-32 BLAKE3
hashes from `ode audit`:

- **`BLAKE3(binary)`** covers every byte of the library, including its proof.
- **`BLAKE3(contract)`** binds your audit to the exact canonical contract text that the binary was
  proved to satisfy, so your client can check it automatically with `--contract`.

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
  values. Of a parameter without `vartime` the trace can then tell the value of such a `reveal`, and the
  length of a slice, and nothing else.

**Scope of the trace theorem:** `Ode.verify_all_trace` guarantees identical instruction streams and
memory-address sequences across runs that agree on the permitted trace inputs. It does not model
data-dependent arithmetic latency on specific CPUs, power or electromagnetic leakage, or speculative
execution (Spectre/Meltdown).

---

## Advanced Chapter B: Mixed-Language Binaries (Ode Linked With Rust or C)

A verdict on an object stops at the object. From there you rely on the linker to copy `.text` as it is
and to fill in the listed calls; an accepted object asks it for nothing else. Check that the linker
and loader keep the code, resolve each name to the function with that contract, and find the right
entry point. Check the calling convention and each caller's obligations. Audit other objects
separately. A verdict on one object says nothing of the rest of a program.

If C or Rust callers expect a fixed name, write a one-line wrapper outside Ode that calls
`accord_<ID>`. Then the link still fails if the contract changes.

### An object that calls a function it has not got

Bob's function may call one of Alice's that he knows only by its contract. His object then has the
undefined symbol `accord_<ID>`, and nothing else of hers. Choose her contract as you choose his:

```sh
./ode audit bob.o --contract $BOBS_ID --requires $ALICES_ID --verifier both
```

Her text has to be in the current folder, beside the object or in a folder that you give with
`--store`. The name of that file does not matter.

`CONDITIONAL` means that his function keeps his contract in every program in which hers keeps hers
(exit 0, JSON `verdict` is `null`). Without `--requires`, or with any other contracts than those his
object names, it is refused.

When her `answer.o` arrives, link it with `bob.o` into one object, and audit that like any other:

```sh
./ode link bob.o answer.o --out both.o
./ode audit both.o --contract $BOBS_ID --verifier both
```

You need not rely on `ode link`, since the last line checks what it wrote. It refuses contracts that
rely on each other. Think of two functions that call each other for ever: each keeps its contract if
the other does, and neither ever returns.

### Checking two deliveries in either order

In a [worked BLAKE3 example](../examples/b3stdin/) Bob makes the part of a program that reads and
writes, and Alice the five functions that hash. Choose the contracts, and audit the two deliveries in
either order:

```sh
B=rwiwx4qhytudt75qogojthgvjrmph4yhpmirwpgjlnvwd32sn5ua                    # of the program
A=$(basename -s .acc examples/b3stdin/orders/stream/x86_64/*.acc)         # of the five functions
./ode audit library.a --contract $A --verifier both
./ode audit runner.o --contract $B --requires $A --verifier both \
    --store examples/b3stdin/orders/stream/x86_64
```

An archive (Unix `ar`) is only a way to deliver several objects. Each member is audited by itself, and
there has to be exactly one for each contract that you name. `CONDITIONAL` again means that Bob's part
holds where the listed contracts are kept.

After both arrive, make the program and audit it:

```sh
./ode link runner.o library.a --out b3stdin
./ode audit b3stdin --contract $B --verifier both
```

Lean also proves that the first verdicts add up without this last audit
([`program_adds_up`](../proof-core/SoundProgram.lean)): if the runner was accepted on the condition of
the five contracts, and each function was shown to keep its own, a program that contains all of them keeps
B. The theorem speaks of the instructions that the
verifier read in each file. It does not cover the linker that puts them together.

### Auditing Linux programs

`ode audit` takes a program that `ode link` or `ode build-exec` made. It needs no libraries:

```sh
./ode audit path/to/b3stdin --contract $B --verifier both
```

For a program too there is one file for given contents. Its first page is loaded read-only, the code
follows and cannot be written, the stack is not executable, and nothing else is loaded. It asks for no
dynamic loader and has no startup hooks. The entry point is `_start`.

The contract says what the program writes for what it reads. That holds for arbitrary short reads,
short writes and errors of the system calls `read(0, ...)`, `write(1, ...)` and `exit_group(...)`. It
assumes that there is stack, that the processor has the declared features, that system calls return, and
that no signal such as `SIGPIPE` ends the program.

For `odeverify` the theorem [`program_sound`](../proof-core/SoundProgram.lean) goes from the bytes of
the file to every run of the program as it is loaded. You rely on Linux to load the file as its headers
say, on its system calls to do what the model says, and on the processor to do what the tables say.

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
goes from the bytes of the file to the runs of the machine that the tables describe. It does not cover
the compilation of `odeverify` or the Rust verifier.

### What you rely on

The [Language Report](../paper/ODE.pdf) explains each part of this argument. Its [generated
counts](../paper/facts.json) give the sizes of the readers, verifiers, proofs and tables.
The table below separates the common assumptions from those that depend on verifier selection.

| Selection | What connects acceptance to the result you want |
|---|---|
| Every mode | Your choice of contract, target and ABI; the instruction tables and their correspondence to the machine; for an object, the linker. |
| `--verifier odeverify` | The Lean proof, kernel and axioms, its reading of the contract's text, and faithful compilation of the executable. |
| `--verifier verify2` | The independent Rust implementation, its dependencies and compiler. The Lean proof does not extend to Rust. |
| `--verifier both` | Both must accept. A disagreement stops the audit. Agreement cannot detect an error in what both take as given: the tables, and the contract. |

### Where to go next

- The Ode Language Report: [`paper/ODE.pdf`](../paper/ODE.pdf)
- Practitioner's Quickstart: [`paper/quickstart.pdf`](../paper/quickstart.pdf) / [`docs/QUICKSTART.md`](QUICKSTART.md)
- Verified catalog across x86-64 and AArch64: [`CATALOG.md`](../CATALOG.md)
