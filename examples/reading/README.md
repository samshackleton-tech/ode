# Reading a proof with proof-carrying code

Suppose a program has to read a byte that is written in hexadecimal. `0A` and `0a` both mean ten. A general number parser might also read `+A` as ten, but here a byte is two digits. Somebody sends you machine code that reads such bytes. Does it implement the rule that you chose?

A program that reads a proof finds the next record, decodes numbers, checks names and justifies arithmetic. The examples here are five functions for that. The recipient chooses the contract of each. The supplier sends machine code and a proof in one object file.

Here the supplier builds an x86-64 library with the C calling convention, starting at the repository root with [both verifiers built](../../docs/QUICKSTART.md):

```sh
./ode pack examples/reading/hex_chunk.ode --fn hex_chunk \
  --target x86_64 --verifier both --out hex_chunk.o
```

The recipient can take just the object and check its embedded proof against the ID of the contract she reviewed:

```sh
./accord verify hex_chunk.o --verifier both \
  --contract d2yhc7cwos47grqumyowhcn2i5hoec4bmxrgmyl4btwkdwvvpjiq
```

The five functions read at most 65,535 bytes and use at most 256 bytes of stack below the return slot. Which instructions run and which addresses they touch may depend on the length and the contents of the input. Each row gives the ID of a contract and explains the return value that it promises. The [equations](records.ode) define the answers.

| Contract | Function | Meaning |
| --- | --- | --- |
| `os2qbv64m5awb6r4ezptmean4gndrcyh6vdb7l3thfbdlozhkv7a` | [line_end](line_end.ode) | First LF offset, or the length if there is no LF in this slice. |
| `uux4g6ywjmzsy25sl5wq7i3z7dcbt226buhxmmooswvgbgiz7pca` | [decimal_word](decimal_word.ode) | The number that decimal digits say, below 2³²; leading zeros are allowed. On an error or a larger number it returns 2³², which asks the caller to use its general reader. |
| `d2yhc7cwos47grqumyowhcn2i5hoec4bmxrgmyl4btwkdwvvpjiq` | [hex_chunk](hex_chunk.ode) | One to four bytes from pairs of hex digits, most significant byte first, or 2³² on error. |
| `z46yvz3hcxfzxv57mzyrwadtj4qbls2yz36ecqbn6csqifq5idsa` | [contract_spelling](contract_spelling.ode) | One if the string is a valid lowercase base-32 spelling of a 256-bit digest, zero otherwise. |
| `kxvoxbt2ei65x5tsnlym3ytclv5a3uwp6e7wimcwgfvtl6op6w5q` | [cancel_pair](cancel_pair.ode) | One if two encoded inequalities add to an impossible constant with no variable terms left, zero otherwise. |

## A proof step

`cancel_pair` is for the last step of a proof when that is a single addition. If the rows imply `−1 ≥ 0`, no assignment can satisfy the premises. Here the coefficients of `x` cancel:

```text
                 constant    coefficient of x
  x − 3 ≥ 0          −3              1
 −x + 2 ≥ 0           2             −1
          sum        −1              0
```

To fit a signed integer from −128 to 127 into one byte, add 128. Read down each column, constants first. The four inputs become `[125, 130, 129, 127]`. Each pair includes two offsets, so subtract 256 from its sum:

- Constant: `125 + 130 − 256 = −1`.
- Coefficient of `x`: `129 + 127 − 256 = 0`.

Add as integers, and not modulo 256: two zero bytes stand for −128 and −128, which give −256.

This is the case of [the arithmetic rule](../../proof-core/Arithmetic.lean) with both multipliers and the divisor equal to one. The caller must establish both premises, pair the same variable positions and keep all terms. This representation is for a calculation in memory. It does not change the proof format.

## Two suppliers, one contract

[blocks.ode](blocks.ode) implements the same five contracts as the table. Its line scanner checks sixteen bytes between loop tests, then four, then one. It returns as soon as it sees LF. Its decimal reader tests for overflow only from the tenth digit on, since nine digits always fit in 32 bits. It still needs a loop, because there may be any number of leading zeros.

Try the other hex decoder with the same expected ID. It checks pairs of characters and calls a helper with a contract for one digit. The audit covers the helper too.

```sh
./ode pack examples/reading/blocks.ode --fn hex_chunk \
  --target x86_64 --verifier both --out pairs.o
./accord verify pairs.o --verifier both \
  --contract d2yhc7cwos47grqumyowhcn2i5hoec4bmxrgmyl4btwkdwvvpjiq
```

## What does a successful audit mean?

An audit checks a proof against a contract. Does that contract express what you need? For example, `cancel_pair` should agree with the arithmetic verifier even if the rows have different lengths and come from earlier steps. You can ask Lean to establish this separately from the choice of implementation.

Ask for both hexadecimal objects together, by the ID of the contract:

```sh
python3 examples/receipt.py examples/reading/Reading.lean \
  d2yhc7cwos47grqumyowhcn2i5hoec4bmxrgmyl4btwkdwvvpjiq hex_chunk.o pairs.o
```

The [driver](../receipt.py) has both verifiers check the ID and the proof in each file. Then it asks Lean which of the receipts in [Reading.lean](Reading.lean) is about this contract: `Reading.hex_chunk`. A receipt is a theorem about every file that `accord-verify-lean` accepts with this contract. It says what the function in the file returns, in every program that has it, when it is called as the contract allows. The driver does not run the function, and it searches for no proof.

`Reading.lean` takes the text of each contract ([orders](orders/)) and makes Lean's definitions from its equations, with [one command](../../proof-core/README.md#prove-what-a-contract-means) that also proves that they say the same. Then it relates them to a mathematical answer. Here are the answers for the five.

| Receipt | The answer |
| --- | --- |
| `line_end` | `List.idxOf 10` on the input bytes. The caller decides whether to consume LF. |
| `decimal_word` | On a nonempty sequence of character codes, `Decimal.matchesReader` agrees with `readDigits 10` up to the 32-bit limit. An error or a larger number gives 2³². |
| `hex_chunk` | For one to four complete pairs, `Hexadecimal.matchesReader` agrees with `readBytes`. The caller keeps the byte count: `00AF` and `AF` have the same value. |
| `contract_spelling` | `Spelling.valid` requires 52 characters. The first 51 carry five bits each. The last, `a` or `q`, carries one bit and four padding bits. |
| `cancel_pair` | `Cancellation.finish` preserves both answers of `refutes` when this is the last addition. `Cancellation.impossible` rules out every assignment satisfying the original rows when the answer is one. |

For cancellation, the caller checks that the starting rows belong to the given premises, performs all earlier steps and supplies the two rows at the specified indices, encoded as above.

Each conclusion is about the bytes of the file: it says that its code, wherever a linker has put it, returns the answer when the caller has kept the conditions of the contract, on a processor whose instructions do what [the table](../../core/x86.tab) says. The recipient relies on Lean, on this table, and on `accord-verify-lean` having been compiled as it is written. She does not rely on the supplier, on the compiler that made the file, or on any Python: the driver only asks and prints, and she can [ask the verifier herself](../../docs/ACCORD-FOR-AUDITORS.md).

## Test all five

With both verifiers and `Receipt` built (`lake build` in `proof-core/` builds both), run the [test](test_reading.py):

```sh
python3 examples/reading/test_reading.py
```

It packs both implementations of each contract for both targets and gives them to the driver. It also changes one equation, the stack or a limit of a contract, and then no receipt may fit. On x86-64 Linux it also calls the machine code and compares its answers with a separate calculation in Python. Those calls are a `run`, not a proof.
