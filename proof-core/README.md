# What does `shown` establish?

Bob, an auditor, has a proof-carrying library and a contract he chose independently. **Did the verifiers accept the proof?** The verdict `shown` says they did, for the instructions and contract in the decoded statement. **Why does acceptance imply that the instructions meet the contract?** That takes a soundness argument.

## Replay a proof

From the repository root, build both verifiers and check the Lean proofs. The last command should report `OK` with all three tests run.

```sh
(cd proof-core && lake build)
cargo build --locked --release --manifest-path proof-core/verify2-rs/Cargo.toml
python3 proof-core/test_sound.py
```

Use the [Quickstart](../docs/QUICKSTART.md) to make an example or the [auditor’s guide](../docs/ODE-FOR-AUDITORS.md) to check a delivered object. With `--verifier both`, Lean and [Rust](verify2-rs/src/main.rs) each read the chosen contract from its text and independently check the same statement and proof records. The [prover](prove.py) takes no part in replay.

## Prove what a contract means

A verifier shows that code keeps a contract. What the contract comes to is for its reader to find out, and Lean can help him. One command makes Lean’s definitions from those in the contract’s text:

```lean
import InLean

definitions_of (include_str "gate_verdict.acc") "f0 verdict f1 letter f2 pieces f3 piece f4 same f5 char f6 index"

#print char      -- f5 of the text, as a definition of Lean
#check f5.said
```

The string gives names to the definitions; without it they keep those of the text. `f5.said` is a theorem: if `odeverify` finds a value for a use of `f5`, it is what `char` gives. Lean’s kernel verifies it, so nobody has to rely on `definitions_of`, which only writes the proof. From there on you prove what you like about `char`, `verdict` and the others, as about any definition of Lean.

If there is a definition of the name already, the command makes none, and has Lean show that it says the same as the text. So you can write by hand what your theorem is about, for a reader who does not know the contract language. A definition that another contract has too, in the same file or in an import, is made once: a program shares those of its parts.

The command also makes `text`, all definitions as `odeverify` reads them, and `order`, what else the contract asks: of `order true` on AArch64, of `order false` on x86-64. [`Receipt.lean`](Receipt.lean) puts them together with your theorem and with the one about `odeverify`:

```lean
def receive := Receipt.function order text Says fun _ post => says post
```

Such a receipt is a theorem about every file that has this contract and that `odeverify` accepts: the function in it does what `Says` says. Where the contract speaks of the result, `Receipt.returns` gets it out of `post`; where it speaks of bytes that the function writes, `Receipt.leaves` does. `Receipt.program` is the same for a program. Start with [`Reading.lean`](../examples/reading/Reading.lean), which has five small contracts; [`Gate.lean`](../examples/gate/Gate.lean) has functions that write bytes, and a caller of three of them.

## Read a proof item

Given `x ≥ 0` and `y ≥ 0`, prove `x + y ≥ 0` by denying the goal and deriving a contradiction:

```text
r 0 1
r 0 0 1
r -1 -1 -1
s 0 1 1 1 1
s 2 1 3 1 1
q
```

These six lines form one proof item. Number the rows from zero within each item.

* An `r` row gives the constant first, then the coefficient of `x`, then that of `y` if present. The row says the sum is at least zero. Rows 0 and 1 cite the two given facts. Row 2 denies the goal: `-1 - x - y ≥ 0`.
* The five numbers after `s` are a row number and multiplier, another row number and multiplier, and a divisor. The first `s` adds rows 0 and 1 with both multipliers and divisor equal to 1. Row 3 is therefore `x + y ≥ 0`.
* The second `s` adds rows 2 and 3. Row 4 is `-1 ≥ 0`, a contradiction. The `q` ends the refutation.

To inspect the item containing line `N` in a certificate, count physical lines from one, including helper source and blank lines. The [case view](../paper/EXPERIMENTS/results-proof-cases.md) shows the path to the item when a proof splits into cases.

```sh
python3 lang/ode_tool.py advise FILE.o --line N
```

## Proof records

The certificate in `.accord.proof` may begin with a helper block, from `=== accord-helpers ===` through `=== accord-proof ===`. The audit reads that block as source and passes the remaining bytes to the verifiers. Each line is a record. Each function has one `for NAME` record, even when it needs no items. The fields of a `place`, `join` or `check` follow that declaration before the next declaration or proof item.

The two verifier engines work on a statement and raw proof records. They do not read ELF or decide which object a proof belongs to. For an object audit, the front end extracts the records from the same snapshot as the code, using private working files for the engines. It never reads a certificate beside the library.

Statements and raw proof records use UTF-8. Writers end lines with LF. Readers also accept CRLF and a final line ending at EOF. Separate words with ASCII spaces, which may repeat or pad a line. Blank lines contribute no items.

So that both readers see the same word and line boundaries, a record excludes these Unicode code points (in hex), even in expressions and names:

```
0000–001F  007F–00A0  1680  2000–200A  2028  2029  202F  205F  3000
```

Rows are defined once per function with `d CONST [COL:COEF ...]`, assigning the next zero-based row ID in that function's row dictionary (reset at every `for NAME`). Each `COL` is a decimal column index below `65536` in strictly increasing order, and each `COEF` is nonzero. Row constants and coefficients are decimal or hexadecimal with a `0x` prefix, optionally preceded by `-`. Both readers reject zero coefficients, non-increasing columns, and out-of-range row IDs before scope checking.

Before a call or a postcondition on a run of words, `k ID` asks the verifier to establish row `ID` before using it. After `t split`, `k ID` supplies the condition for two proofs of a return: the sum is at least zero in one case and at most −1 in the other. Both proofs must succeed.

Each arithmetic refutation is one atomic `q ID... [| I A J B D ...]` record (`qdead` for dead branches in `_start`). Omitting `|` chains the premise rows with unit weights (`a = b = d = 1`); after `|`, step numbers consist of decimal digits only and index rows local to that `q` record.

During proof discovery, the prover can ask about successive batches of items. `odeprove` takes declarations in its initial file. Each `lines N` command must supply exactly `N` more records and at least one proof item; rolling back (`back`) restores both the item stream and the function's row dictionary. EOF does not supply a missing record.

## Follow a result from a helper to its caller

Suppose a helper returns the end of a field that starts at byte 345. Its result type `u64 in 345..501` lets the caller subtract 345. In a statement, a helper’s contract gives the equation on a `returns` line, then the exclusive upper bound and the inclusive lower bound (`odeverify --read` prints a chosen contract in the same lines):

```text
retbelow 501
retfrom 345
```

Each endpoint is optional. Omit the word limits (2⁶⁴ and zero). Write each other endpoint once in positive decimal, upper before lower. These lines belong to the statement, never to the proof. The identifier covers the canonical contract text, not these translated lines.

For a result `v`, both `500 - v` and `v - 345` must be nonnegative. The verifier checks these two inequalities at each exit. After a call it adds the same inequalities about the actual result to the caller’s facts. A tail jump still has to establish the caller’s promises. See `ResultRange.rows` in [Core.lean](Core.lean) and `ResultRange.rows_spec` in [SoundCall.lean](SoundCall.lean).

## Check why acceptance suffices

Start with the two premises and conclusion of `verify_all_sound` in [SoundTop.lean](SoundTop.lean):

* The program under each name has the instructions in the statement and fits in memory (`Linked`).
* The verifier accepts all the functions ([verdictAll](Core.lean)). An ordinary call uses a contract checked earlier. Direct recursion requires a decreasing measure.
* Each function therefore satisfies its contract ([Meets](Contract.lean)).

Take an entry state in which the program is loaded, writable regions are clear of its bytes and the caller meets the preconditions. Execution returns, accesses only permitted memory and satisfies the postcondition. The caller must still establish that such a state exists.

A separate theorem, `verify_all_trace`, compares two such entries. If they agree on what the trace may depend on, both runs give the same sequence of instruction and memory addresses. [Arithmetic.lean](Arithmetic.lean) proves the refutation rule. [test_sound.py](test_sound.py) checks the main statements and their axiom dependencies.

## What remains outside the theorem?

The Lean proof concerns the verifier’s rules, not its input readers or compiled executable. What it says of an accepted function is about the contract that [FnRead.lean](FnRead.lean) reads from the chosen bytes ([SoundFn.lean](SoundFn.lean)); nobody has proved that this reader understands the text as the Language Report does. Both implementations share the [object audit](../lang/ode_audit.py) and the [decoding to a statement](statement.py). Bob relies on those for the connection to the bytes of the object. He must check that the definitions express his intent, are defined on the right domains and use the declared argument and result types. The statement omits those types on `spec fn` definitions.

For execution on a processor, check the [machine model](Machine.lean), target, ABI and required features. The linker and loader must preserve the code, data and call targets. The [Language Report](../paper/ODE.pdf) describes the object boundary and the evidence for the model.

*Ode stands for Object Derivation & Evidence.*
