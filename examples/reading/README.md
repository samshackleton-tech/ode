# Reading a proof with proof-carrying code

Suppose a reader needs a hexadecimal byte. `0A` and `0a` both mean ten. A general number parser might also read `+A` as ten, but the `piece` record requires two digits. The question for the recipient is whether the *machine code* implements the rule she chose.

A proof reader finds the next record, decodes numbers, checks names and justifies arithmetic. The examples here use five reader functions and one hash function. The recipient chooses each contract. The supplier sends machine code and a proof in one object file.

Here the supplier builds an x86-64 library with the C calling convention, starting at the repository root with [both verifiers built](../../docs/QUICKSTART.md):

```sh
./ode pack examples/reading/hex_chunk.ode --fn hex_chunk --c-abi \
  --target x86_64 --verifier both --out hex_chunk.o
```

The recipient can take just the object and check its embedded proof against the ID of the contract she reviewed:

```sh
./ode audit hex_chunk.o --verifier both \
  --expect-contract gqokojo2wr4uvm4kgmpqotuv4gm57xbsvtqjx2taqsy7lwk7saoa
```

The five reader functions read at most 65,535 bytes and use at most 256 bytes of stack below the return slot. The caller must allow instruction and memory addresses to depend on the input length and contents. Each row explains a return value. The [equations](records.ode) define the answers.

| Entry | Meaning |
| --- | --- |
| [line_end](line_end.ode) | First LF offset, or the length if there is no LF in this slice. |
| [decimal_word](decimal_word.ode) | Decimal digits, including leading zeros, as a 32-bit word. The result 2³² asks the caller to use its general reader. |
| [hex_chunk](hex_chunk.ode) | One to four bytes from pairs of hex digits, most significant byte first, or 2³² on error. |
| [contract_spelling](contract_spelling.ode) | One if the string is a valid lowercase base-32 spelling of a 256-bit digest, zero otherwise. |
| [cancel_pair](cancel_pair.ode) | One if two encoded inequalities add to an impossible constant with no variable terms left, zero otherwise. |

To compare the digest with the contract, the reader also needs to hash the contract. A sixth entry, [blake3_block](../../blake3-accord/kernels/block.ode), computes all 64 output bytes of BLAKE3 compression. The caller supplies the block, chaining value, counter, length and flags.

## A proof step

Sometimes the last step of a long proof is a single addition. If the rows imply `−1 ≥ 0`, no assignment can satisfy the premises. Here the coefficients of `x` cancel:

```text
                 constant    coefficient of x
  x − 3 ≥ 0          −3              1
 −x + 2 ≥ 0           2             −1
          sum        −1              0
```

To fit a signed integer from −128 to 127 into one byte, add 128. Read down each column, constants first. The four inputs become `[125, 130, 129, 127]`. Each pair includes two offsets, so subtract 256 from its sum:

- Constant: `125 + 130 − 256 = −1`.
- Coefficient of `x`: `129 + 127 − 256 = 0`.

Add as integers. Two zero bytes give −256, not zero.

This is the case of [the arithmetic rule](../../proof-core/Arithmetic.lean) with both multipliers and the divisor equal to one. The caller must establish both premises, pair the same variable positions and keep all terms. This representation is for a calculation in memory. It does not change the proof format.

## Two suppliers, one contract

[blocks.ode](blocks.ode) implements the same five contracts as the table. Its line scanner checks sixteen bytes between loop tests, then four, then one. It returns as soon as it sees LF. Its decimal reader can wait until the tenth digit to test for overflow. Longer inputs need a loop because leading zeros are legal.

Try the other hex decoder with the same expected ID. It checks pairs of characters and calls a helper with a contract for one digit. The audit covers the helper too.

```sh
./ode pack examples/reading/blocks.ode --fn hex_chunk --c-abi \
  --target x86_64 --verifier both --out pairs.o
./ode audit pairs.o --verifier both \
  --expect-contract gqokojo2wr4uvm4kgmpqotuv4gm57xbsvtqjx2taqsy7lwk7saoa
```

## What does a successful audit mean?

An audit checks a proof against a contract. Does that contract express what you need? For example, `cancel_pair` should agree with the arithmetic verifier even if the rows have different lengths and come from earlier steps. You can ask Lean to establish this separately from the choice of implementation.

Build `SoundTop` and both verifiers. Check the two hexadecimal objects together:

```sh
python3 -I -B examples/reading/receive.py x86_64 \
  hex_chunk=hex_chunk.o hex_chunk=pairs.o
```

Choose a contract on the left of `=` and give the object on the right. The [driver](receive.py) checks the ID and the embedded proof with both verifiers. It then gives Lean the decoded statement and proof records from the same bytes. It neither executes the object nor looks for a proof.

[Reading.lean](Reading.lean) relates each equation to a mathematical answer. `Reading.certify` connects that answer to the result register or output bytes of the machine code. Here are the conclusions for the six choices.

| Choice | What Lean establishes |
| --- | --- |
| `line_end` | `List.idxOf 10` on the input bytes. The caller decides whether to consume LF. |
| `decimal_word` | On a nonempty sequence of character codes, `Decimal.matchesReader` agrees with `readDigits 10` up to the 32-bit limit. An error or a larger number gives 2³². |
| `hex_chunk` | For one to four complete pairs, `Hexadecimal.matchesReader` agrees with `readBytes`. The caller keeps the byte count: `00AF` and `AF` have the same value. |
| `contract_spelling` | `Spelling.valid` requires 52 characters. The first 51 carry five bits each. The last, `a` or `q`, carries one bit and four padding bits. |
| `cancel_pair` | `Cancellation.finish` preserves both answers of `refutes` when this is the last addition. `Cancellation.impossible` rules out every assignment satisfying the original rows when the answer is one. |
| `blake3_block` | [BlockOrder.lean](BlockOrder.lean) connects the [compression entry](../../blake3-accord/kernels/block.ode) to [AccordBlake.compress](../../blake3-accord/checks/AccordBlake.lean) for all 64 output bytes. The two input runs may overlap. |

For cancellation, the caller checks that the starting rows belong to the given premises, performs all earlier steps and supplies the two rows at the specified indices, encoded as above. For compression, the four equations have different local numbers in the hash and compression contracts. `AccordNames.same` proves that swapping these numbers consistently preserves evaluation at every depth. Only the mathematical comparison uses the swap; both verifiers see the original job.

The conclusions require the decoded programs and data at the stated addresses, the contract's entry conditions and the target's instructions. The recipient still relies on the shared decoder for the translation from ELF and contract bytes to the statement. These proofs do not cover the loader, the Python driver, a complete proof reader or the hardware.

## Use the six entries together

With the builds above, run the [integration test](../../paper/EXPERIMENTS/test_reading.py) on Linux x86-64 with AVX or on Apple Silicon:

```sh
python3 -B paper/EXPERIMENTS/test_reading.py
```

It checks both targets, then calls the local implementations. The [test driver](../../paper/EXPERIMENTS/forecast_use.py) compares the instructions in memory with the bytes it verified, including helpers. It uses the entries to read source digests, hash the files, check the contract identifiers and inspect arithmetic proofs in the objects themselves. It tests each answer against a separate calculation.

The driver reads the starting rows from evidence that both verifiers have already checked. Python still parses the surrounding records and does the general arithmetic. This is a `run`, not a proof that the driver is correct.
