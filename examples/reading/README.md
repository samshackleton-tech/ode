# Five functions for reading proofs

Suppose a reader needs a hexadecimal byte. `0A` and `0a` both mean ten. A general number parser might also read `+A` as ten, but the `piece` record requires two digits. The question for the recipient is whether the *machine code* implements the rule she chose.

From the repository root, with both verifiers built, a supplier can produce this object:

```sh
./ode pack examples/reading/hex_chunk.ode --fn hex_chunk --c-abi \
  --target x86_64 --verifier both --out hex_chunk.o
```

The recipient can take just the object and check its embedded proof against the ID of the contract she reviewed:

```sh
./ode audit hex_chunk.o --verifier both \
  --expect-contract ssocq3lb57zu6oypfndf45xqyqke3e5fffkpe4cmjik4p6cwurda
```

The five entries take a readable byte slice of at most 65,535 bytes. They return a number, need at most 256 bytes of stack below the return slot, and permit the trace to depend on the length and bytes. Each row describes what the caller can conclude from that number. The [equations](records.ode) define the answers.

| Entry | Meaning |
| --- | --- |
| [line_end](line_end.ode) | First LF offset, or the length if there is no LF in this slice. |
| [decimal_word](decimal_word.ode) | Decimal digits, including leading zeros, as a 32-bit word. The result 2³² asks the caller to use its general reader. |
| [hex_chunk](hex_chunk.ode) | One to four bytes from pairs of hex digits, most significant byte first, or 2³² on error. |
| [contract_spelling](contract_spelling.ode) | One for the lowercase base-32 spelling of a 256-bit digest, zero otherwise. Checking the spelling does not compare the digest to the contract. |
| [cancel_pair](cancel_pair.ode) | One if two encoded inequalities add to an impossible constant with no variable terms left, zero otherwise. |

## A proof step

`x − 3 ≥ 0` and `−x + 2 ≥ 0` imply `−1 ≥ 0`. Put the constants first, then the two coefficients of each variable. Add 128 to each integer to represent it as a byte. The example becomes `[125, 130, 129, 127]`. The first pair sums to less than 256 and the second to exactly 256. A pair of zero bytes does **not** cancel: it represents −128 twice.

This is the case of [the arithmetic rule](../../proof-core/Arithmetic.lean) with both multipliers and the divisor equal to one. The caller must establish both premises, pair the same variable positions and keep all terms. This representation is for a calculation in memory. It does not change the proof format.

These are components, not a full verifier. Neither the choice of premises nor the code calling the functions follows from the five proofs.
