# One hash program, from two people who never meet

Carol wants a Linux program that reads its standard input and writes its BLAKE3 hash, in 64 hexadecimal digits and a new line. Alice makes the functions that hash. Bob makes the part that reads the input, calls these functions and writes the answer. **Neither needs the other's code, proof or binary, and either can be first.**

What joins them is contracts, which Carol chooses. A contract says exactly what a piece of machine code does and what it needs. Its ID is the hash of its text.

- [Five for the functions](orders/stream/x86_64/): set up a table of hashes, copy it, compute a new hash, store it, and finish with the last piece of the input. Each file is named by its ID.
- [One for the program](carol_b3stdin_stream_x86_64.acc): what it writes, for every input of up to 2⁶⁴ − 1 bytes.

Bob proves that his part keeps the contract of the program **if** the functions keep theirs. The proof covers the stack too: what he uses and what each function may use together stay within what the contract of the program allows.

The commands are for x86-64 Linux with AVX and start at the root of the repository, with [both verifiers and the prover built](../../docs/QUICKSTART.md).

```sh
X=examples/b3stdin
A=$(basename -s .acc $X/orders/stream/x86_64/*.acc)                # the IDs of the five for the functions
B=4ojj54dkedo6hpvl6i4hgs6xbiibif5t6uyxwbxjjfxbojscvhsa             # the ID of the one for the program
```

## Bob can be first

```sh
python3 examples/b3stdin/build_b3stdin.py build-runner --target x86-64 --contract $B --requires $A \
    --store $X --store $X/orders/stream/x86_64 --out runner.o
```

Carol checks what he sends before there is a single function:

```sh
./accord verify runner.o --contract $B --requires $A --store $X/orders/stream/x86_64
```

The verdict is `conditional`, with five lines `REQUIRES`, one for each function: his file keeps the contract of the program if it is linked with functions that keep these five.

## Alice can be first

```sh
./ode pack $X/alice_blake3_stream.ode --target x86-64 --contract $A --verifier both --out library.a
```

Her file is an archive of five objects, one for each function. Carol checks that they keep the five contracts, no more and no fewer. For that she needs neither the contract of the program nor Bob:

```sh
./accord verify library.a --contract $A
```

## Carol puts them together

```sh
./accord link runner.o library.a --out b3stdin
./accord verify b3stdin --contract $B
printf abc | ./b3stdin
```

`accord link` writes the program only if both verifiers accept it. It needs no compiler and no prover. Carol does not rely on it: her audit of the program starts from the bytes of the file, and no contract is left that somebody else has to keep. The hash is

```text
6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85
```

To change suppliers, repeat Alice's step with [the other implementation](alice_blake3_stream_alt.ode), and then Carol's. `runner.o` stays as it is. For AArch64, say `--target arm64`, put `orders/stream/arm64` for `orders/stream/x86_64` everywhere, and let `B` be the ID of [this contract](carol_b3stdin_stream_arm64.acc). On other systems than Linux all of this works too, but for running `b3stdin`.

## What Carol relies on

She has read the contract of the program and found that it says what BLAKE3 is; from then on its ID is enough. That the program keeps this contract, whatever Alice, Bob and their tools did, rests on one verifier of her choice, on [the table](../../core/x86.tab) of what each instruction does, and on Linux and the processor when it runs. [The guide for auditors](../../docs/ACCORD-FOR-AUDITORS.md) says more, and [the test](../../lang/test_b3stdin_exec.py) goes through both orders, each person in a folder of his own that has only what he needs.

This program reads its input a kilobyte at a time. [The fast one](fast/) takes a fourteenth of the time for 64 MiB, on the machine that is described there.
