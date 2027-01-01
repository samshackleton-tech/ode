# Accord for Security Auditors

You have a proof-carrying library and an Accord contract you expect it to meet. You want to know whether its machine instructions deliver that result. Accord defines what the audit uses: the contract language (`.acc`), the canonical ELF64 object layout, and the verification boundary. You work from the binary and the contract, whatever produced the code. Your part is to review the contract and decide whether its assumptions hold at each call.

## 1. Start From the File

Start with the ELF64 object that will go to the linker, or with a Linux program from `accord link`. The file carries its contract in section `.accord` and its proof in `.accord.proof`. The audit works from these bytes and the contract ID you supply.

Take the ID from a contract you reviewed, obtained independently of the delivered file. The example below checks `all_zero`: is every byte in a slice zero? Section 2 gives its contract. Run the commands from the root of the repository.

```sh
./accord verify all_zero.o --verifier both \
    --contract chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda
```

Two verifiers each do the work independently. You can also run them directly:

```sh
proof-core/.lake/build/bin/accord-verify-lean \
    chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda all_zero.o
proof-core/verify2-rs/target/release/accord-verify-rust \
    chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda all_zero.o
```

A verifier says `shown` when it has established all of this:

1. The contract in the file has the BLAKE3 hash you gave.
2. The proof shows that the instructions meet this contract. The verifier decodes them from the code bytes using its built-in instruction table.
3. The file has Accord's canonical ELF64 layout for this code, contract and proof. A linker acts on more of a file than its code: it can merge equal pieces of a section, apply other kinds of relocation, take code from an LTO section or add startup hooks. A file that asks for any of this is refused.

`accord verify` prints the verifiers' answers, the contract's requirements of a caller, and the full **52-character lowercase base-32 BLAKE3 hashes** (RFC 4648 base-32 without padding: letters `a–z` and digits `2–7`) of the file and its contract:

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

`TRACE POLICY` lists what may influence which instructions run and which addresses they touch (Chapter A).

`--contract ID` is required: a file whose contract has any other ID is `refused`. Require the verdict `shown` as well as exit status 0: when you name contracts with `--requires` (Chapter B), the verdict is `conditional` on them, also with exit status 0.

The example runs both Lean's `accord-verify-lean` and Rust's `accord-verify-rust`. They have separate code, and both take the instruction tables and your contract as given. `--verifier rust` runs without Lean. Compare `TARGET` with your processor and `ABI` with your caller's calling convention, since the contract ID is independent of both.

At each call, check the parameter types and the printed `OBLIGATIONS`. Here `requires=0` means the contract has no `requires` clause. The caller must still pass a slice that is readable over its whole length. A contract that reads words asks for `aligned(a0, 4)`, meaning the address of `a0` is a multiple of four, even where the instruction could load from any address. `disjoint(a0, a1, 1)` means the buffers must share no byte. The audit prints these requirements from the contract. To accept byte slices at any address, ask for byte parameters and use `words` and `bytes_of` in the equation.

### Canonical-Text Contract Identifiers

An Accord contract is identified by the BLAKE3 hash of its canonical text, found in section `.accord` of a file or in a standalone `.acc` file. That text holds the caller's obligations (parameter modes and ranges, `requires`, `needs`, `stack`), the function's promises (`ensures`, `decreases`), what may show in its trace (`vartime`, `reveal`), and every definition these use. Author-chosen names, comments, registers, and stack-frame layout stay outside it.

The verifiers require canonical form. `accord id FILE` prints the canonical form and its ID.

Implementations for x86-64 and AArch64 that meet the same contract therefore share one ID. Any difference in contracts gives a different ID, even if one function meets both: `stack(8)` and `stack(16)`, or two algebraically equal formulas. A proof counts only for its own ID.

The exported linker symbol is `accord_<ID>`, so a caller that asks for one contract links only with a function named for it. The linker compares names alone, so audit the object too.

Standalone `.acc` files produced by `accord id --out-dir` are named `<52-character-hash>.acc`. A command that takes an ID finds the text by its hash, whatever the file name.

To print a file's contract, in canonical text or with your own names for the canonical ones, run:

```sh
./accord inspect --show-contract path/to/binary
./accord inspect --show-contract --glossary my_names.json path/to/binary
```

`inspect` is for reading. `./accord verify` takes the same two options and prints the contract it verified.

---

## 2. Read and Test the Contract

A matching digest identifies the canonical text. If the verifier is sound, the instructions meet the contract it read in the file, on every admissible input, under the instruction-table semantics. You therefore also rely on it to read the text as you do.

Each verifier reads the `.acc` text itself, for functions and programs. To see its reading, run `accord-verify-lean --read CONTRACT.acc` or `accord-verify-rust --read CONTRACT.acc`. Each prints the conditions, promises and definitions as the terms it checks. Contracts of private helpers come from the author, as lines of the proof section. A mistake there can make a proof fail, while what is shown of your requested function stays the same.

The prover uses a third translation, `lang/ode2_acc.py`. `lang/test_function_contracts.py` compares all three, and `lang/test_meaning.py` tests them against `lang/meaning.py`, a short evaluator that states what each operation means. Both use random contracts and the contracts in this repository.

Read the mathematical definitions as carefully as the machine function's signature. You may take their declared types as true. `accord id` withholds an ID from a contract containing a definition whose result, or whose argument in some call, may fall outside its declared type; a recursion that is not seen to end; or a definition whose `requires` no call is seen to meet. `accord id` checks these conditions before giving a contract an ID. A wrap such as `x +% y` works at the width of its operands ([Accord Language Report](../paper/ACCORD-REPORT.pdf), Table 2). A definition may lack a value for some arguments, such as an element past the end of an array: a promise is shown only where it has one.

### A complete canonical Accord contract example

Below is the exact canonical Accord (`.acc`) contract whose 52-character base-32 BLAKE3 hash is `chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda`. Helpers and parameters use neutral slots (`f0`, `f1`, `a0`, `a1`); author-chosen names live in an optional glossary file.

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

Here `f0` calls `f1` with a slice and zero. Each recursive call has the same slice and an index one larger. Where `f1` calls itself, the index is below the length, so the measure is above zero and falls. On the empty slice the first arm gives `true` without a read.

For every valid input, the object may read the slice and must leave caller memory as it was. It must return `f0(a0)`, use zero bytes of local stack, and terminate. The contract lets the trace depend on the bytes, so an early exit is permitted. Check that this suits your callers.

### Contract Clauses at a Glance

| Clause or type | What it means | What you need to check |
|---|---|---|
| `a0: []T` / `[N]T`, and the same after `out` or `mut` | Buffer passed by pointer (`[]T` adds a trailing `uint64_t` length register). With no mode marker it is read-only; `out` is write-only and disjoint; `mut` is exclusive in-out. | Buffer sizes, element widths, and aliasing match what callers pass. |
| `a1: u64` / `a1: u64 in lo..hi` | 64-bit nonnegative integer argument, declared `uint64_t` in C and `u64` in Rust. | Bounds and sentinel values match what callers expect. |
| `requires COND` | The proof assumes this at entry; meeting it is the caller's job (for example, `disjoint(a0, a1, 64)`, `aligned(a0, 64)`, `a0.len <= 1000`). | Callers satisfy alignment, granule disjointness, and bounds. (`accord id` has checked that some call can.) |
| `requires same_or_disjoint(a0, a1)` / `may_overlap(a0, a1)` | `a0` is written and `a1` is only read. Without such a clause they have no byte in common. With the first, a caller may pass one array for both. With the second, the two may overlap in any way. In `ensures`, `a1` is what it held at the call. | This is how callers pass them. |
| `ensures result == EXPR` | Binary returns `EXPR` on every valid input. | Edge cases (empty, maximum-length, boundary inputs) match the intended behavior. |
| `ensures a0[0..8] == EXPR` | Binary writes `EXPR` into elements 0 to 7 of `a0`. Both ends can be given numbers, as in `a0[a1..a0.len]`. In the order written, the clauses about `a0` cover each element once. | Each part matches the intended behavior. |
| `ensures a0 == EXPR` | Binary writes `EXPR` (e.g., byte comprehension or `le_bytes(w, [...])`) into `out`/`mut` parameter `a0`. | Every output byte or word matches the intended behavior. |
| `stack(N)` (or formula) | Binary uses at most `N` bytes of stack, including callees. | It fits the caller's stack budget. |
| `decreases EXPR` on a recursive machine function | The measure strictly decreases at recursive calls. | Nothing further. (`accord id` has checked that each recursive `spec fn` ends.) |
| `needs(avx, avx512)` | Binary uses only instructions from the listed CPU features. | Callers check CPU features before calling. |

### Testing the contract on concrete vectors

Save the contract text, for example from `accord inspect --show-contract`. Then evaluate any of its definitions on a standard's test vectors, boundary inputs, or cases from earlier faults:

```sh
contract=chubsm3wrbbzmwij4gafzmqowxygmnl6kr3qzke7s7ss4iadlfda.acc
./accord eval "$contract" --call f0 --arg "[0, 0]"   # -> 1 (true)
./accord eval "$contract" --call f0 --arg "[0, 7]"   # -> 0 (false)
```

---

## 3. Recording Your Audit Result

When reporting to your client, record **both** full 52-character base-32 BLAKE3 hashes from `accord verify`:

- **`BLAKE3(binary)`** covers every byte of the library, including its proof.
- **`BLAKE3(contract)`** binds your audit to the exact canonical contract text the binary was proved to satisfy, so your client can check it automatically with `--contract`.

---

## Advanced Chapter A: Auditing Timing Side Channels

*Read this chapter when the code handles keys, authentication tags, passwords, or other data that must be kept out of timing side channels.*

Accord contracts govern which inputs may affect **instructions executed** and **memory addresses read or written**, through `vartime`-qualified types and optional `reveal` clauses:

- **Default (no `vartime` qualifier or `reveal` clause):** Scalar parameters and buffer bytes are all kept out of control flow and memory addresses. For example, a hash avalanche contract omits `vartime` everywhere:
  ```accord
  contract (a0: u64) -> u64 {
      ensures result == f0(a0)
      stack(32)
  }
  ```
  A `shown` verdict proves that `a0` never affects which instructions run or which memory addresses are touched.
- **Explicit `vartime` types and `reveal` clauses:** Marking `a0: []vartime u8` or `a1: vartime u64`, or adding `reveal f1(a0, a1)` for a tag comparison, permits trace dependence only on the listed values. For a parameter without `vartime`, the trace can tell only the value of such a `reveal` and the length of a slice.

**Scope of the trace theorem:** `Ode.verify_all_trace` guarantees identical instruction streams and memory-address sequences across runs that agree on the permitted trace inputs. Data-dependent arithmetic latency on specific CPUs, power or electromagnetic leakage, and speculative execution (Spectre/Meltdown) are outside its model.

---

## Advanced Chapter B: Mixed-Language Binaries (Accord Objects Linked With Rust or C)

A verdict covers one object. Beyond it you rely on the linker to copy `.text` as it is and fill in the listed calls; an accepted object asks nothing else of it. Check that the linker and loader keep the code, resolve each name to the function with that contract, and find the right entry point. Check the calling convention and each caller's obligations. Audit other objects separately.

If C or Rust callers expect a fixed name, write a one-line C or Rust wrapper that calls `accord_<ID>`. The link then still fails if the contract changes.

### Compositional verification of external calls

Accord verifies a caller using only its callees' contracts, independently of their implementations. A callee may already exist, arrive in a separate delivery, or have yet to be written.

Suppose Bob's function calls one of Alice's, which he knows by its contract. His object imports the symbol `accord_<ID>` for the linker to resolve. Choose her contract as you choose his:

```sh
./accord verify bob.o --contract $BOBS_ID --requires $ALICES_ID --verifier both
```

Her contract text must be in the current folder, beside the object, or in a folder you give with `--store`, under any file name.

`conditional` means that his function keeps his contract in every program in which hers keeps hers (exit 0, JSON `verdict` is `null`). The `--requires` contracts must be exactly those his object names; otherwise it is refused.

With her `answer.o` in hand, link it with `bob.o` into one object and audit that like any other:

```sh
./accord link bob.o answer.o --out both.o
./accord verify both.o --contract $BOBS_ID --verifier both
```

The last command checks what `accord link` wrote, so the audit covers the linking step. `accord link` refuses contracts that rely on each other. Two functions that call each other forever would each keep its contract if the other did, yet neither would return.

### Checking two deliveries in either order

In a [worked BLAKE3 example](../examples/b3stdin/), Bob makes the part of a program that reads and writes, and Alice the five functions that hash. Choose the contracts, and audit the two deliveries in either order:

```sh
B=4ojj54dkedo6hpvl6i4hgs6xbiibif5t6uyxwbxjjfxbojscvhsa                    # of the program
A=$(basename -s .acc examples/b3stdin/orders/stream/x86_64/*.acc)         # of the five functions
./accord verify library.a --contract $A --verifier both
./accord verify runner.o --contract $B --requires $A --verifier both \
    --store examples/b3stdin/orders/stream/x86_64
```

An archive (Unix `ar`) is a way to deliver several objects. Each member is audited by itself, and there must be exactly one for each contract you name. Again, `conditional` means that Bob's part holds where the listed contracts are kept.

After both arrive, make the program and audit it:

```sh
./accord link runner.o library.a --out b3stdin
./accord verify b3stdin --contract $B --verifier both
```

Lean also proves that the first verdicts compose without this last audit ([`program_adds_up`](../proof-core/SoundProgram.lean)): if the runner was accepted on the condition of the five contracts, and each function was shown to keep its own, a program containing all of them keeps B. The theorem covers the instructions the verifier read in each file; the linker that combines them is outside it.

### Auditing Linux programs

`accord verify` accepts a program made by `accord link`. The program needs no libraries:

```sh
./accord verify path/to/b3stdin --contract $B --verifier both
```

A program, too, has one file for given contents. Its first page is loaded read-only, the code follows and is write-protected, the stack is non-executable, and nothing else is loaded. It asks for no dynamic loader and has no startup hooks. The entry point is `_start`.

The contract says what the program writes for what it reads. This holds for arbitrary short reads, short writes, and errors of the system calls `read(0, ...)`, `write(1, ...)` and `exit_group(...)`. It assumes that stack is available, the processor has the declared features, system calls return, and no signal such as `SIGPIPE` ends the program.

For `accord-verify-lean`, the theorem [`program_sound`](../proof-core/SoundProgram.lean) goes from the file's bytes to every run of the program as loaded. You rely on Linux to load the file as its headers say, on its system calls to behave as modeled, and on the processor to behave as the tables say.

---

## Advanced Chapter C: Building the Verifiers and Checking the Soundness Proof

*Read this chapter to build `accord-verify-lean` from source, check its Lean 4 soundness proof, or review exactly what a `shown` verdict relies on.*

### Building `accord-verify-lean` and checking its soundness proof

```sh
cd proof-core && lake build accord-verify-lean && cd ..
python3 -m unittest proof-core/test_sound.py
```

The test checks the statements of the main results and asks Lean for their axiom dependencies (`propext`, `Classical.choice` and `Quot.sound`). The [soundness argument](../proof-core/README.md) goes from the file's bytes to the runs of the machine that the tables describe. The compilation of `accord-verify-lean` and the Rust verifier are outside its scope.

### What you rely on

The [Accord Language Report](../paper/ACCORD-REPORT.pdf) specifies the contract language and its machine obligations. The [Ode Language Report](../paper/ODE.pdf) documents the verifier rules and [generated counts](../paper/facts.json) for the readers, verifiers, proofs and tables. The table separates common assumptions from those that depend on verifier selection.

| Selection | What connects acceptance to the result you want |
|---|---|
| Every mode | Your choice of contract, target and ABI; the instruction tables and their correspondence to the machine; for an object, the linker. |
| `--verifier lean` | The Lean proof, kernel and axioms, its reading of the contract text, and faithful compilation of the executable. |
| `--verifier rust` | The independent Rust implementation, its dependencies and compiler. The Lean proof covers the Lean verifier only. |
| `--verifier both` | Both must accept. A disagreement stops the audit. An error in what both take as given, the tables and the contract, can pass both. |

### Where to go next

- Accord: Design Principles: [`paper/ACCORD.pdf`](../paper/ACCORD.pdf)
- The Accord Language Report: [`paper/ACCORD-REPORT.pdf`](../paper/ACCORD-REPORT.pdf)
- Soundness argument and verifier internals: [`proof-core/README.md`](../proof-core/README.md)
- Writing and proving implementations in Ode: [`docs/QUICKSTART.md`](QUICKSTART.md) ([`paper/quickstart.pdf`](../paper/quickstart.pdf)) and [`paper/ODE.pdf`](../paper/ODE.pdf)
