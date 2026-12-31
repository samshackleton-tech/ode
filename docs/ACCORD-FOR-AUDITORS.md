# Accord for Security Auditors

You have a proof-carrying library and an Accord contract you expect it to meet. You want to know
whether the machine instructions deliver that result. You do not need the implementation source,
its compiler, or the prover. You do need to review the contract and decide whether its assumptions
hold at each call.

## 1. Start From the File

Start with the ELF64 object that will go to the linker, or with a Linux program from `accord link`.
Its contract is inside it in the section `.accord`, and its proof is in `.accord.proof`. No other
file can supply a proof, and the audit never runs a compiler or a prover.

Take the ID from a contract you reviewed, not from the delivered file. The example below checks
`all_zero`: is every byte in a slice zero? Section 2 gives its contract. Run the commands from the
root of the repository.

```sh
./accord verify all_zero.o --verifier both \
    --contract chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda
```

Two verifiers do the work, each for itself. You can ask them without `accord verify`:

```sh
proof-core/.lake/build/bin/accord-verify-lean \
    chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda all_zero.o
proof-core/verify2-rs/target/release/accord-verify-rust \
    chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda all_zero.o
```

A verifier says `shown` when it has found all of this in the file:

1. The contract there has the BLAKE3 hash that you gave.
2. The proof shows that the instructions meet this contract. The verifier reads them from the bytes
   of the code, by the instruction table that it has inside.
3. The file has Accord's canonical ELF64 layout for this code, contract and proof. A linker
   acts on more of a file than its code: it can merge equal pieces of a section, apply other kinds of
   relocation, take code from an LTO section or add startup hooks. A file that asks for any of this
   is refused.

`accord verify` prints the answers of the verifiers, what the contract asks of a caller, and the full
**52-character lowercase base-32 BLAKE3 hashes** (RFC 4648 base-32 without padding: letters `a–z` and
digits `2–7`) of the file and of its contract:

```text
BINARY:   all_zero.o
  TARGET:            arm64
  ABI:               AAPCS64 (arm64 C ABI)
  BLAKE3(binary):    6xijan2w3cfx46weej3v43y2ue5nrm3vaip3oqrvsalhtbb2xjgq
  BLAKE3(contract):  chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda
  SYMBOL:            accord_chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda
  OBLIGATIONS:       requires=0, needs=none, stack=0
  RESULT TYPE:       vartime bool
  TRACE POLICY:      a0, a0.len
  CODE:              1 function, 52 B
  PROOF:             746 B in .accord.proof
  VERIFIERS:         lean (shown), rust (shown)
  VERDICT:           shown
```

`TRACE POLICY` lists what may influence which instructions run and which addresses they touch. Chapter A
explains it.

`--contract ID` is required: the contract in the file must have the ID that you chose, and a file with any
other is `refused`. Require the verdict `shown`, and not only exit status 0: where you name contracts with
`--requires` (Chapter B), the verdict is `conditional` on them, and the exit status is 0 too.

The example asks both verifiers: Lean’s `accord-verify-lean` and Rust’s `accord-verify-rust`. They share no code, but
both take the instruction tables and your contract as given. `--verifier rust` needs no Lean. Compare `TARGET` with the processor you will run on and `ABI` with
the calling convention your caller uses. The contract ID alone selects neither.

At each call, check the types of the parameters and the printed `OBLIGATIONS`. Here `requires=0` says
only that the contract has no `requires` clause: the caller still has to pass a slice that can be read
over its whole length. A contract that reads words asks for `aligned(a0, 4)`, the address of `a0` being a
multiple of four, even where the instruction could load from any address.
`disjoint(a0, a1, 1)` means the buffers must share no byte. The audit prints these
requirements from the contract. To accept byte slices
at any address, ask for byte parameters and use `words` and `bytes_of` in the equation.

### Canonical-Text Contract Identifiers

An Accord contract has **no author-chosen name**. Its ID is the BLAKE3 hash of its canonical text, which is in the
section `.accord` of a file, or in an `.acc` file by itself. That text has what a caller owes (parameter
modes and ranges, `requires`, `needs`, `stack`), what the function promises (`ensures`, `decreases`), what
may show in its trace (`vartime`, `reveal`), and every definition that these use. It leaves out what the
author called things, comments, registers, and the layout of the function's stack frame.

The verifiers refuse a contract whose text is not in canonical form. `accord id FILE` prints the canonical
form and its ID.

So implementations for x86-64 and AArch64 have one ID when they meet the same contract. Contracts that differ
in anything have different IDs, even if one function meets both: `stack(8)` and `stack(16)`, or two formulas
that are equal by algebra. A proof for one ID does not count for the other.

The exported linker symbol is `accord_<ID>`. A caller that asks for one contract does not link with a function
that is named for another. The linker compares names and no proofs, so audit the object too.

Standalone `.acc` files produced by `accord id --out-dir` are named by their 52-character hash
(`<52-character-hash>.acc`). A command that takes an ID finds the text by its hash, whatever the file
is called.

To print the contract that a file has with it, in its canonical text or with your own names for the
canonical ones, run:

```sh
./accord inspect --show-contract path/to/binary
./accord inspect --show-contract --glossary my_names.json path/to/binary
```

This verifies nothing. `./accord verify` takes the same two options, and prints the contract that it verified.

---

## 2. Read and Test the Contract

A matching digest identifies the canonical text. If the verifier is sound, the instructions in the
file meet the contract that it read there, on every admissible input, under the instruction-table
semantics. So you also rely on it to read the text as you do.

Each verifier reads the `.acc` text itself, for functions and for programs. To see what
it makes of the text, run `accord-verify-lean --read CONTRACT.acc` or `accord-verify-rust --read CONTRACT.acc`: each
prints the conditions, the promises and the definitions as the terms it checks. The contracts of
private helpers come from the author, as lines of the proof section. A mistake there can make a proof
fail, but cannot change what is shown of the function you asked about.

The prover uses a third translation, `lang/ode2_acc.py`. `lang/test_function_contracts.py` compares
all three, and `lang/test_meaning.py` holds them against `lang/meaning.py`, a short evaluator that
states what each operation means. Both use random contracts and the contracts in this repository.

Read the mathematical definitions as carefully as the machine function's signature. You may take
the types that they declare as true: `accord id` gives no ID to a contract with a definition whose
result, or whose argument in some call, may not have its declared type, nor to one with a recursion
that is not seen to end, or whose `requires` no call is seen to meet. The verifiers do not repeat
this test. A wrap such as `x +% y` works at the width of its operands ([Accord Language Report](../paper/ACCORD-REPORT.pdf), Table 2). A
definition may have no value for some arguments, such as an element past the end of an array: a
promise is only shown where it has one.

### A complete canonical Accord contract example

Below is the exact canonical Accord (`.acc`) contract whose 52-character base-32 BLAKE3 hash is
`chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda`. Every helper and parameter uses a neutral
slot (`f0`, `f1`, `a0`, `a1`); author-chosen names live in an optional glossary file.

```accord
spec fn f1(a0: []u8, a1: nat) -> bool
    decreases a0.len - a1
{
    if a1 >= a0.len { true } else if a0[a1] != 0 { false } else { f1(a0, a1 + 1) }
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
same slice and an index one larger. Where `f1` calls itself, the index is below the length, so the
measure is above zero there and falls. On the empty slice the first arm gives `true` without a read.

For every valid input, the object may read the slice but write no caller memory. It must return
`f0(a0)`, use no local stack and terminate. The early exit is permitted because the contract allows
the trace to depend on the bytes. Check whether that permission suits your callers.

### Contract Clauses at a Glance

The table pairs common contract clauses with the questions they leave for the caller.

| Clause or type | What it means | What you need to check |
|---|---|---|
| `a0: []T` / `[N]T` / `out a0: [N]T` / `mut a0: [N]T` | Buffer passed by pointer (`[]T` adds a trailing `uint64_t` length register); unmarked is read-only, `out` is write-only and disjoint, `mut` is exclusive in-out. | Buffer sizes, element widths, and aliasing match what callers pass. |
| `a1: u64` / `a1: u64 in lo..hi` | Unsigned integer argument, declared `uint64_t` in C and `u64` in Rust. | Bounds and sentinel values match what callers expect. |
| `requires COND` | The proof assumes this at entry, and shows it of no call (for example, `disjoint(a0, a1, 64)`, `aligned(a0, 64)`, `a0.len <= 1000`). | Callers actually satisfy alignment, granule disjointness, and bounds. (That some call can, `accord id` has checked.) |
| `ensures result == EXPR` | Binary returns `EXPR` on every valid input. | Edge cases (empty, maximum-length, boundary inputs) match the intended behavior. |
| `ensures a0[0..8] == EXPR` | Binary writes `EXPR` into the elements 0 to 7 of `a0`. In the order written, the clauses about `a0` cover each of its elements once. | Each part matches the intended behavior. |
| `ensures a0 == EXPR` | Binary writes `EXPR` (e.g., byte comprehension or `le_bytes(w, [...])`) into `out`/`mut` parameter `a0`. | Every output byte or word matches the intended behavior. |
| `stack(N)` (or formula) | Binary uses at most `N` bytes of stack (including callees). | Fits inside the caller's stack budget. |
| `decreases EXPR` on a recursive machine function | The measure strictly decreases at recursive calls. | Nothing. (That a recursive `spec fn` ends, `accord id` has checked.) |
| `needs(avx, avx512)` | Binary uses only instructions from the listed CPU features. | Callers check CPU features before calling the function. |

### Testing the contract on concrete vectors

Save the text of the contract, for example from `accord inspect --show-contract`. Then evaluate any of its
definitions on vectors of a standard, on inputs at the boundaries, or on cases from earlier faults:

```sh
contract=chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda.acc
./accord eval "$contract" --call f0 --arg "[0, 0]"   # -> 1 (true)
./accord eval "$contract" --call f0 --arg "[0, 7]"   # -> 0 (false)
```

---

## 3. Recording Your Audit Result

When reporting your conclusion to your client, record **both** full 52-character base-32 BLAKE3
hashes from `accord verify`:

- **`BLAKE3(binary)`** covers every byte of the library, including its proof.
- **`BLAKE3(contract)`** binds your audit to the exact canonical contract text that the binary was
  proved to satisfy, so your client can check it automatically with `--contract`.

---

## Advanced Chapter A: Auditing Timing Side Channels

*Read this chapter when the code handles keys, authentication tags, passwords, or other data that
must be kept out of timing side channels.*

Accord contracts govern which inputs may affect **instructions executed** and **memory addresses
read or written** through `vartime`-qualified types and optional `reveal` clauses:

- **Default (no `vartime` qualifier and no `reveal` clause):** No scalar parameter and no buffer byte
  may influence control flow or memory addresses. For example, a hash avalanche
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

## Advanced Chapter B: Mixed-Language Binaries (Accord Objects Linked With Rust or C)

A verdict on an object stops at the object. From there you rely on the linker to copy `.text` as it is
and to fill in the listed calls; an accepted object asks it for nothing else. Check that the linker
and loader keep the code, resolve each name to the function with that contract, and find the right
entry point. Check the calling convention and each caller's obligations. Audit other objects
separately. A verdict on one object says nothing of the rest of a program.

If C or Rust callers expect a fixed name, write a one-line wrapper in C or Rust that calls
`accord_<ID>`. Then the link still fails if the contract changes.

### An object that calls a function it has not got

Bob's function may call one of Alice's that he knows only by its contract. His object then has the
undefined symbol `accord_<ID>`, and nothing else of hers. Choose her contract as you choose his:

```sh
./accord verify bob.o --contract $BOBS_ID --requires $ALICES_ID --verifier both
```

Her text has to be in the current folder, beside the object or in a folder that you give with
`--store`. The name of that file does not matter.

`conditional` means that his function keeps his contract in every program in which hers keeps hers
(exit 0, JSON `verdict` is `null`). Without `--requires`, or with any other contracts than those his
object names, it is refused.

When her `answer.o` arrives, link it with `bob.o` into one object, and audit that like any other:

```sh
./accord link bob.o answer.o --out both.o
./accord verify both.o --contract $BOBS_ID --verifier both
```

You need not rely on `accord link`, since the last line checks what it wrote. It refuses contracts that
rely on each other. Think of two functions that call each other for ever: each keeps its contract if
the other does, and neither ever returns.

### Checking two deliveries in either order

In a [worked BLAKE3 example](../examples/b3stdin/) Bob makes the part of a program that reads and
writes, and Alice the five functions that hash. Choose the contracts, and audit the two deliveries in
either order:

```sh
B=4ojj54dkedo6hpvl6i4hgs6xbiibif5t6uyxwbxjjfxbojscvhsa                    # of the program
A=$(basename -s .acc examples/b3stdin/orders/stream/x86_64/*.acc)         # of the five functions
./accord verify library.a --contract $A --verifier both
./accord verify runner.o --contract $B --requires $A --verifier both \
    --store examples/b3stdin/orders/stream/x86_64
```

An archive (Unix `ar`) is only a way to deliver several objects. Each member is audited by itself, and
there has to be exactly one for each contract that you name. `conditional` again means that Bob's part
holds where the listed contracts are kept.

After both arrive, make the program and audit it:

```sh
./accord link runner.o library.a --out b3stdin
./accord verify b3stdin --contract $B --verifier both
```

Lean also proves that the first verdicts add up without this last audit
([`program_adds_up`](../proof-core/SoundProgram.lean)): if the runner was accepted on the condition of
the five contracts, and each function was shown to keep its own, a program that contains all of them keeps
B. The theorem speaks of the instructions that the
verifier read in each file. It does not cover the linker that puts them together.

### Auditing Linux programs

`accord verify` takes a program that `accord link` made. It needs no libraries:

```sh
./accord verify path/to/b3stdin --contract $B --verifier both
```

For a program too there is one file for given contents. Its first page is loaded read-only, the code
follows and cannot be written, the stack is not executable, and nothing else is loaded. It asks for no
dynamic loader and has no startup hooks. The entry point is `_start`.

The contract says what the program writes for what it reads. That holds for arbitrary short reads,
short writes and errors of the system calls `read(0, ...)`, `write(1, ...)` and `exit_group(...)`. It
assumes that there is stack, that the processor has the declared features, that system calls return, and
that no signal such as `SIGPIPE` ends the program.

For `accord-verify-lean` the theorem [`program_sound`](../proof-core/SoundProgram.lean) goes from the bytes of
the file to every run of the program as it is loaded. You rely on Linux to load the file as its headers
say, on its system calls to do what the model says, and on the processor to do what the tables say.

---

## Advanced Chapter C: Building the Verifiers and Checking the Soundness Proof

*Read this chapter if you want to build `accord-verify-lean` from source, check its Lean 4 soundness proof,
or review the exact reliance set behind a `shown` verdict.*

### Building `accord-verify-lean` and checking its soundness proof

```sh
cd proof-core && lake build accord-verify-lean && cd ..
python3 -m unittest proof-core/test_sound.py
```

The test checks the statements of the main results and asks Lean for their axiom dependencies
(`propext`, `Classical.choice` and `Quot.sound`). The [soundness argument](../proof-core/README.md)
goes from the bytes of the file to the runs of the machine that the tables describe. It does not cover
the compilation of `accord-verify-lean` or the Rust verifier.

### What you rely on

The [Accord Language Report](../paper/ACCORD-REPORT.pdf) specifies the contract language and its machine obligations, and the [Ode Language Report](../paper/ODE.pdf) gives the verifier rules and [generated counts](../paper/facts.json) for the readers, verifiers, proofs and tables.
The table below separates the common assumptions from those that depend on verifier selection.

| Selection | What connects acceptance to the result you want |
|---|---|
| Every mode | Your choice of contract, target and ABI; the instruction tables and their correspondence to the machine; for an object, the linker. |
| `--verifier lean` | The Lean proof, kernel and axioms, its reading of the contract's text, and faithful compilation of the executable. |
| `--verifier rust` | The independent Rust implementation, its dependencies and compiler. The Lean proof does not extend to Rust. |
| `--verifier both` | Both must accept. A disagreement stops the audit. Agreement cannot detect an error in what both take as given: the tables, and the contract. |

### Where to go next

- Accord: Design Principles: [`paper/ACCORD.pdf`](../paper/ACCORD.pdf)
- The Accord Language Report: [`paper/ACCORD-REPORT.pdf`](../paper/ACCORD-REPORT.pdf)
- Soundness argument and verifier internals: [`proof-core/README.md`](../proof-core/README.md)
- Writing and proving implementations in Ode: [`docs/QUICKSTART.md`](QUICKSTART.md) ([`paper/quickstart.pdf`](../paper/quickstart.pdf)) and [`paper/ODE.pdf`](../paper/ODE.pdf)
