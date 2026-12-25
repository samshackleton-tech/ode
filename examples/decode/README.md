# Is this code made of instructions that we know?

A verifier that reasons about machine code has to know what each byte of it means. The first question is the plainest: is the code one instruction after another, all of them in the table that says what each does? The examples here answer it, in Ode, for AArch64 and for x86-64. Lean proves that the answers agree with the tables, **for every word of 32 bits, and for every string of bytes**. (Whether a table agrees with the processor is another question, and is tested.)

| Part | What it answers | Contract |
|---|---|---|
| `arm64_decode_word` | Which of the 77 rows of [arm64.tab](arm64.tab) does this word belong to, and what are its fields? Or to none? | `eb3fhwr2kv3zvj32xx665msn67ijr7rxrrukefwb3r5ne5p3o4ca` |
| `arm64_text_gate` | The same for all the code of an ELF file | `3ov2k52rdpfmpeyu65iuhf3bwbogsb5lgjdww3kp3isy45zm666q` |
| `arm64-decode-check`, a Linux program | The same for the ELF file that it reads | `lyxfhe6trzaath63g7g7v34rjv4zolzboul5v5qruri32t7l2spq` |
| `x86_decode_one` | Which of the 184 forms in [x86.tab](x86.tab) do the bytes at this place have, and how many are they? Or none? | `yqllalncgakvhqkyz2i52bszza36fqxsbp456ce4qxjxoshknnia` |
| `x86_text_gate` | The same for all the code of an ELF file | `kykouppjfoqg645dpspifvirf72afqbaehpblayceshho2hs5ywa` |
| `x86-decode-check`, a Linux program | The same for the ELF file that it reads | `qqbjrozztxbbag2bmz4zk63sfjdr5e5f24xa6z52frk4fiendlkq` |

Each part can be made for x86-64 and for AArch64, whichever code it looks at. None needs a feature of the processor beyond the base.

## The programs

Each program reads a digit that says which features are allowed, and then an ELF file: up to 1,769,472 bytes in all. It writes `1` only if every byte of the code belongs to an instruction, no instruction needs a feature that is not allowed, and no branch leaves the code. Otherwise it writes `0`.

| Digit | AArch64 | x86-64 |
|---|---|---|
| `0` | base | base |
| `1` | base, SHA2 | base, SSE4.1 |
| `2` | base, SHA3 | base, SSE4.1, AVX |
| `3` | base, SHA2, SHA3 | base, SSE4.1, AVX, AVX2 |
| `4` | | base, SSE4.1, AVX, AVX2, AVX-512 |
| `5` to `9` | | as `0` to `4`, and SHA |

Three people make a program, and what joins their work is two contracts, one for the program and one for a function. Bob's part reads the input and writes the answer; `ode build-runner` makes it from the two contracts alone. Alice's part, the function, looks at the file. Carol, who chose the contracts, puts the two together. From the root of the repository, with [both verifiers built](../../docs/QUICKSTART.md):

```sh
D=examples/decode
A=3ov2k52rdpfmpeyu65iuhf3bwbogsb5lgjdww3kp3isy45zm666q      # of the function
B=lyxfhe6trzaath63g7g7v34rjv4zolzboul5v5qruri32t7l2spq      # of the program

./ode build-runner --preset filter --target x86-64 --contract $B --requires $A \
    --store $D --store $D/orders --out runner.o                                          # Bob
./ode pack $D/arm64_text_gate.ode --c-abi --target x86_64 --verifier both --out gate.o   # Alice
./ode link runner.o gate.o --out arm64-decode-check                                      # Carol

python3 examples/receipt.py $D/Arm64DecodeExec.lean $B arm64-decode-check
(printf 0; cat some-program-for-arm64) | ./arm64-decode-check
```

## What Lean says

`examples/receipt.py` has both verifiers read the program, and then asks Lean for a theorem about it. There are four, two in each of `Arm64DecodeExec.lean` and `X86DecodeExec.lean`:

- `Arm64DecodeExec.word`: for every word, the function finds the one row that it belongs to, or says that there is none. The fields that it returns, written into this row, give the word again. No word belongs to two rows.
- `X86DecodeExec.one`: for every buffer and every place in it, the function finds the one form that the bytes there have, or says that there is none. No two forms fit in one place, and no form is the beginning of another.
- `Arm64DecodeExec.program` and `X86DecodeExec.program`: the program writes `1` only for a file as described above (`ValidArm64TextElf`, `ValidX86TextElf`).

These theorems are about the rows in the two tables. Lean reads the text of the table itself (`Arm64Tab.lean`, `X86Tab.lean`), so the proofs do not go through with another table. The test tries that. Lean reads the contracts too: `definitions_of` makes what they say from their text ([how](../../proof-core/README.md#prove-what-a-contract-means)).

The two tables are Ode's as they were in December 2026, when the decoders were proved. [Ode's own](../../core/x86.tab) have gained instructions since, and these decoders refuse code that uses the newer ones. They have also lost four, which read constants from a file's data: Ode's verifiers accept no file that has any. A test checks that every other row here is still in Ode's tables with the same meaning and the same bytes.

## Test

```sh
python3 examples/decode/test_decode.py
```

The test makes all of this for both processors. On x86-64 Linux it also runs it: the functions on each form with each of its bytes changed, on random words and buffers, and on their own code, beside the decoders in `arm64/word.py` and `core/decode.py`; the programs on real files, on code that needs each feature, and on files made to mislead them.
