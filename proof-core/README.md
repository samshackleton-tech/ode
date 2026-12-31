# What does `shown` establish?

Carol, an auditor, has a proof-carrying ELF object or static Linux executable and a 52-character contract ID she chose independently. **Did the verifiers accept the file against that contract?** The verdict `shown` says both verifiers read the ELF bytes directly, hashed the embedded `.accord` contract to Carol's chosen ID, decoded `.text`, and verified the proof in `.accord.proof` (or `conditional` if external `--requires` contracts were named). **Why does acceptance imply that the machine code meets the contract?** That rests on the Lean soundness theorems proved in this directory.

## Replay a proof

From the repository root, build both verifiers and check the Lean soundness theorems. The last command should report `OK` with all three checks run:

```sh
(cd proof-core && lake build)
cargo build --locked --release --manifest-path proof-core/verify2-rs/Cargo.toml
python3 proof-core/test_sound.py
```

Both verifiers take Carol's chosen 52-character contract ID, the delivered ELF file, and any required external `.acc` contracts directly on the command line:

```sh
./proof-core/.lake/build/bin/accord-verify-lean <52-char-ID> FILE.o [REQ.acc ...]
./proof-core/verify2-rs/target/release/accord-verify-rust <52-char-ID> FILE.o [REQ.acc ...]
```

Each verifier independently parses the ELF container (`Object.lean` / `verify2-rs/src/object.rs`), hashes `.accord` with BLAKE3-256 and checks it equals `<52-char-ID>`, decodes `.text` instructions directly, parses the Accord contract (`AccordRead.lean`, `FnRead.lean`, `ExecRead.lean` / `accord_read.rs`, `fn_read.rs`, `exec_read.rs`), and checks the proof records in `.accord.proof`. `accord verify FILE --contract <ID>` invokes both (`--verifier both` is the default). The [prover](prove.py) takes no part in replay. Use the [Quickstart](../docs/QUICKSTART.md) to build an example or the [auditor’s guide](../docs/ACCORD-FOR-AUDITORS.md) to audit a delivered binary.

## Prove what a contract means

A verifier shows that machine code keeps a contract. What that contract comes to mathematically is for its reader to establish, and Lean can help. One command turns the canonical definitions in an `.acc` file into Lean definitions and proves they agree with `accord-verify-lean`'s evaluator:

```lean
import InLean

definitions_of (include_str "gate_verdict.acc") "f0 index f1 char f2 same f3 piece f4 pieces f5 letter f6 verdict"

#print char      -- f1 of the text, as a definition of Lean
#check f1.said
```

The string gives local Lean names to the canonical definitions; without it they keep `f0`, `f1`, …. `f1.said` is a theorem: whenever `accord-verify-lean`'s evaluator produces a value for `f1`, it equals `char`. Lean's kernel verifies the proof, so nobody relies on `definitions_of`. From there you prove whatever properties you care about for `char`, `verdict`, and the rest.

If a Lean definition with that name already exists in scope, `definitions_of` creates no duplicate and proves it equals the contract definition. A definition shared across two contracts (in the same file or an imported Lean module) is generated once, so a program shares the definitions of its parts.

The command also defines `text` (all contract definitions as `accord-verify-lean` reads them) and `order` (the contract's bounds, stack, and trace obligations: `order true` for AArch64, `order false` for x86-64). [`Receipt.lean`](Receipt.lean) composes your theorem with the soundness proof of `accord-verify-lean`:

```lean
def receive := Receipt.function order text Says fun _ post => says post
```

A receipt is a Lean theorem about every ELF file carrying that contract that `accord-verify-lean` accepts: the function in it satisfies `Says` (`Receipt.returns` extracts a scalar return, `Receipt.leaves` extracts written output bytes, and `Receipt.program` does the same for a static Linux executable). See [`Reading.lean`](../examples/reading/Reading.lean) for five small contracts and [`Gate.lean`](../examples/gate/Gate.lean) for composed byte-writing functions.

## Read a proof item

The standalone arithmetic verifier (`odearith`) validates linear integer refutations. Given `x ≥ 0` and `y ≥ 0`, prove `x + y ≥ 0` by denying the goal (`-1 - x - y ≥ 0`) and deriving a contradiction:

```text
r 0 1
r 0 0 1
r -1 -1 -1
s 0 1 1 1 1
s 2 1 3 1 1
q
```

These six lines form one proof item: `r` introduces a premise row (`c a_0 a_1 ...` for `c + Σ a_k x_k ≥ 0`), `s i a j b d` appends `(a * row_i + b * row_j) / d` (exact division), and `q` checks that the last row is `-k ≥ 0` with `k > 0`.

## Proof records in `.accord.proof`

`.accord.proof` is UTF-8 text, one record per line. Writers end lines with LF; readers also accept CRLF and a final line without trailing LF. Words are separated by ASCII spaces, and blank lines contribute no items. To keep word and line boundaries identical across readers, records exclude these Unicode code points (hex):

```text
0000–001F  007F–00A0  1680  2000–200A  2028  2029  202F  205F  3000
```

For an object with local helpers, `.accord.proof` begins with internal contract headers (`fn NAME`, `assume SYMBOL ...`, `def NAME ...`) followed by one `for NAME` proof block per function (even when a function needs no items).

Within each `for NAME` block, sparse linear inequalities are defined once via `d CONST [COL:COEF ...]`, assigning the next zero-based row ID in that function's row dictionary (reset at every `for NAME`). Each `COL` is a decimal column index below `65536` in strictly increasing order, and each `COEF` is nonzero. Row constants and coefficients are decimal or `0x`-prefixed hexadecimal (optionally negated). Both readers reject zero coefficients, non-increasing columns, and out-of-range row IDs before checking steps.

Each arithmetic refutation is one atomic `q ID... [| I A J B D ...]` record (`qdead` for dead branches in `_start`). A row `c + Σ a_k x_k >= 0` is derived by taking non-negative integer combinations `(a * row_i + b * row_j) / d` (exact division) until deriving `-k >= 0` (`k > 0`), refuting the denied goal. A cited row is a fact, or a fact with a larger constant, or the denied goal. Omitting `|` chains the cited premise rows with unit weights (`a = b = d = 1`). Before a call or a word-array postcondition, `k ID` establishes row `ID`; after `t split`, `k ID` splits a return proof into `row >= 0` and `row <= -1`.

To inspect the proof group containing line `N` of `.accord.proof` (counted from 1) after both verifiers confirm Carol's chosen contract:

```sh
./accord verify FILE.o --contract <52-char-ID> --line N
```

To read an object's embedded contract ID and metadata without running any verifier, run `./accord inspect FILE.o [--show-contract]`.

## Follow a result from a helper to its caller

Suppose a helper returns an index with result type `u64 in 345..501`. Both verifiers parse `u64 in 345..501` directly from the contract into `ResultRange` (`retbelow 501`, `retfrom 345` in diagnostic output), requiring `500 - v >= 0` and `v - 345 >= 0` at every exit of the helper and adding both facts to the caller's state after a call. A tail jump must still establish the caller's promises. See `ResultRange.rows` in [Core.lean](Core.lean) and `ResultRange.rows_spec` in [SoundCall.lean](SoundCall.lean).

## Check why acceptance suffices

The Lean soundness proof covers the direct-ELF entrypoints end-to-end:

* [`SoundFn.lean`](SoundFn.lean) (`verifyObject_sound`, `verifyObject_trace`): if `accord-verify-lean` accepts an ELF `.o` against contract ID `cid`, then the `.accord` bytes hash to `cid`, the parsed contract is met by the decoded machine code (`Meets`), and any two allowed inputs agreeing on `vartime` data produce identical instruction and memory-address traces.
* [`SoundProgram.lean`](SoundProgram.lean) (`verifyExec_sound`): if `accord-verify-lean` accepts a static Linux ELF64 executable against `cid`, then running from `_start` reads stdin, invokes only `read(0)`/`write(1)`/`exit_group`, stays within stack and memory bounds, and writes the specified stdout bytes (or exits nonzero on OS I/O error).
* [`SoundTop.lean`](SoundTop.lean) (`verify_all_sound`, `verify_all_trace`): proves the core symbolic verifier ([Core.lean](Core.lean)) sound for multi-function call graphs and direct self-recursion with a decreasing measure.
* [`Arithmetic.lean`](Arithmetic.lean) proves the sparse linear refutation rule sound over exact integers.
* [`test_sound.py`](test_sound.py) verifies all 11 top-level theorem signatures and confirms they depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with no gaps and no heartbeat-limit overrides.

## What remains outside the theorem?

The Lean theorems establish what `accord-verify-lean` proves about the parsed contract from [`FnRead.lean`](FnRead.lean) / [`ExecRead.lean`](ExecRead.lean) on the processor models in [`Machine.lean`](Machine.lean) and decoders in [`DecodeX86.lean`](DecodeX86.lean) / [`DecodeArm64.lean`](DecodeArm64.lean). They do not prove that the Lean compiler compiled `accord-verify-lean` faithfully (which is why `--verifier both` runs the independent Rust verifier `accord-verify-rust` on the exact same ELF bytes, and why `examples/verifier/core/` provides a third verifier written in Ode itself), nor that the silicon processor or OS loader matches [`Machine.lean`](Machine.lean). Carol must still read the canonical `.acc` contract for her chosen ID to confirm it expresses her intent.

*Ode stands for Object Derivation & Evidence.*
