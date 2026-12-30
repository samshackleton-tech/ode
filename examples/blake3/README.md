# What BLAKE3 is, for a proof about a program

A theorem that says "this program writes the BLAKE3 hash of its input" is worth as much as its definition of BLAKE3. Here is the one that our theorems use: [Blake3Spec.lean](Blake3Spec.lean), [the specification of BLAKE3](https://c2sp.org/BLAKE3) in Lean. It is the work of [BLAKE3-Servil](https://github.com/servil-software-factory/BLAKE3/tree/next/c2sp/BLAKE3), taken unchanged. There, a test compares it with the text of the specification: the compression function is generated from the pseudocode, and the tree is written by hand below the sentences that it follows.

```lean
/-- The BLAKE3 hash of a message, 32 bytes, by the specification. -/
def blake3 (msg : List Nat) : List Nat := (Blake3.hash (message msg)).data.toList.map UInt8.toNat
```

The table says what the theorems about our programs come to, for every input that the program takes.

| Program | What Lean says of it |
|---|---|
| [The fast `b3stdin`](../b3stdin/fast/) | It writes `Specified.blake3` of its input in hexadecimal digits |
| [A compression kernel for AArch64](../b3stdin/fast/#one-kernel-for-blake3-servil) | It leaves the chaining value that `BLAKE3_COMPRESS` of the specification gives |
| [`gate-check` and `exec-gate-check`](../gate/) | They write `1` only if the ID that they are given is `Specified.blake3` of the contract in the file, in 52 letters and digits |
| `accord-verify-lean`, where it finds the ID of a contract ([VerifierBlake3.lean](VerifierBlake3.lean)) | The ID is the specified hash of the contract's text, for a text of any length |

A program does not work as a specification is written: it hashes many chunks side by side and keeps a stack of subtrees. The proofs about it therefore use a BLAKE3 on words and trees, `Blake3Words.digest` in [Blake3Words.lean](Blake3Words.lean). [Specified.lean](Specified.lean) shows that it gives the specified hash for every message, so that a reader does not have to read it.

## Test

```sh
python3 examples/blake3/test_blake3.py
```

The test compares the hash of `Blake3Spec.lean` with the one that is written in it, has the kernel of Lean check all four files twice, and runs the specification on the published test vectors of up to 8 KiB.
