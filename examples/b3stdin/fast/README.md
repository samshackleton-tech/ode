# A fast BLAKE3 program with a proof

This Linux program reads its standard input, up to 2⁶⁴ − 1 bytes, and writes its BLAKE3 hash. It uses no library, not even that of C. On x86-64 it hashes with AVX-512, on AArch64 with NEON. On the x86-64 machine that is described below, 64 MiB from memory take 16 ms. All of its code is written in Ode and proved, and Lean says what the proof means: **for every input of that length the program writes its BLAKE3 hash, or ends with a status that says that the system reported an error.**

## Build it and run it

The commands are for x86-64 with AVX-512 and start at the root of the repository, with [both verifiers and the prover built](../../../docs/QUICKSTART.md).

```sh
F=examples/b3stdin/fast
A=$(basename -s .acc $F/orders/x86_64/*.acc)                       # the contracts of six functions
B=vpzdstdiadmduudjqqkalerlgx3qtd6dp3bsoc3z7vx7uwxzbe7a             # the contract of the program

# Bob makes the part that reads, calls the functions and writes the digits
./ode pack examples/b3stdin/bob_hex.ode --fn hex64_nl --target x86-64 --verifier both --out hex.o
python3 $F/bob_fast_runner.py x86-64 runner.o hex.o

# Alice makes the functions that hash
./ode pack $F/alice_b3_fast_x86.ode --target x86-64 --contract $A --verifier both --out library.a

# Carol, who chose the contracts, puts both together and asks what the result does
./accord link runner.o library.a --out b3stdin-fast
python3 examples/receipt.py $F/FastB3Exec.lean $B b3stdin-fast
printf abc | ./b3stdin-fast
```

The last line prints

```text
6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85
```

For AArch64 say `arm64` for `x86-64`, take `$F/orders/arm64` and `alice_b3_fast_arm.ode`, and let `B` be `3rdouchsisvpbxb2civ7c3t2peom6wlardfriorwrkgca4l6fvxa`.

Bob and Alice know only Carol's contracts, so either can be first. [The slower example](../) goes through that step by step.

## What makes it fast

- **Each `read` asks for 128 KiB**, at the start of a page, and nothing is copied afterwards. BLAKE3 finishes the last piece of an input differently, and a program that hashes as it reads cannot know which piece is the last. So this one keeps the hashes of the two halves of the latest 128 KiB apart until more input comes or the end does.
- **Wide kernels.** On x86-64 a group is sixteen chunks, one in each lane of AVX-512, and two groups are hashed together ([b3_wide.ode](b3_wide.ode), [b3_twins.ode](b3_twins.ode)). On AArch64 a group is four chunks, and two are hashed together too ([b3_neon8.ode](b3_neon8.ode)). The instructions of the two groups take turns, so one works while the other waits for its own results.

## How fast it is

Every figure is a mean over whole runs, in alternating pairs. All hashes were compared with BLAKE3's.

### The program, on x86-64 Linux

On one core of an otherwise idle machine, from a file in memory, and in the last row from a pipe that another core fills. Beside it are [the slower example](../) and a program in C that only reads, 128 KiB at a time.

| Input | Pairs of runs | This program | The slower example | The program in C that only reads |
|---|---:|---:|---:|---:|
| 64 B | 40 | 0.65 ms | 0.65 ms | 0.76 ms |
| 4 KiB | 40 | 0.65 ms | 0.65 ms | 0.75 ms |
| 128 KiB | 32 | 0.73 ms | 1.09 ms | 0.81 ms |
| 1 MiB | 24 | 0.91 ms | 4.24 ms | 0.83 ms |
| 64 MiB | 16 | 16.4 ms (3.8 GiB/s) | 238 ms (0.26 GiB/s) | 8.9 ms (7.0 GiB/s) |
| 64 MiB, pipe | 10 | 16.9 ms (3.7 GiB/s) | 238 ms (0.26 GiB/s) | 8.9 ms (7.0 GiB/s) |

So about half of the 16.4 ms goes into reading, if this program reads as fast as the one in C. On short inputs it ends before that one, which has the start of the C library to pay for.

### Its largest function alone, on an Apple M6

One call of `b3_side64` hashes 64 KiB: 64 chunks and the 63 parents above them. The table gives its speed over 60 alternating rounds, from the cache, in two runs, beside two others: the same function as it was before, and a kernel written by hand in assembly, which hashes the chunks only.

| | First run | Second run |
|---|---:|---:|
| Two groups of four lanes, parents eight at a time | 3.44 GiB/s | 3.44 GiB/s |
| As it was: one group of four lanes, parents one at a time | 1.97 GiB/s | 1.97 GiB/s |
| By hand: eight lanes, no parents | 4.08 GiB/s | 4.09 GiB/s |

## What Lean says

`examples/receipt.py` has both verifiers read the program, and then asks Lean for a theorem about it. `FastB3Exec.lean` has one for each processor, since each contract names the steps of its own code. Both end in the same words: the program writes the hash of its input that [the specification of BLAKE3 in Lean](../../blake3/) gives, in hexadecimal. The proof uses a BLAKE3 on words and trees that is shown to give the same hash, and `FastBlakeModel.lean` shows that hashing in pieces of 128 KiB does too. In `FastB3Defs.lean`, Lean makes the definitions of the two contracts from their text ([how](../../../proof-core/README.md#prove-what-a-contract-means)), and `FastB3Common.lean`, `FastB3Arm.lean` and `FastB3X86.lean` show that they give the same.

Carol relies on [the specification](../../blake3/Blake3Spec.lean) for what BLAKE3 is, on Lean, on the tables that say what each instruction does, and on `accord-verify-lean` having been compiled as it is written. When she runs the program she also relies on Linux and on the processor. She does not rely on the compiler that made it, on Alice or on Bob.

## One kernel for BLAKE3-Servil

BLAKE3-Servil, a library in Rust and assembly, has proofs in Lean about the Rust code of its `hash`. They end where that code calls the assembly. On AArch64 the smallest such call compresses one block in place, and the proofs assume of it what they call `C1`: the chaining value afterwards is that of the specification's `BLAKE3_COMPRESS`, for every chaining value, block, counter, length and flags.

[b3_compress_in_place.ode](b3_compress_in_place.ode) is a function with the arguments of that call. Both verifiers show that it keeps its contract, `v4qq3jjvb7ox5ichekruyzh5fgjzvibkbx56pv6ygdtxtpbbpf7q`, with a proof of 947 bytes, and that its trace depends on nothing. The sixteen words of the state stay in registers from the first round to the last, and each word of the block is read where it is added, so its 959 instructions use 80 bytes of the stack, for the caller's registers. `CompressExec.lean` proves that every object file with this contract that `accord-verify-lean` accepts does what `C1` says, in the registers and the memory of an AArch64 processor. The two proofs meet in the same file, the specification of BLAKE3 in Lean. Between them stays the step from a call in Rust to those registers, which neither proves.

## Test

```sh
python3 examples/b3stdin/fast/test_b3stdin_fast.py
python3 examples/b3stdin/fast/test_compress.py
```

The first makes both programs, asks for both theorems, and changes one definition or one limit of a contract, in 110 ways: the theorems must fit none of the changed ones. On Linux it runs them on the 35 published vectors, on inputs around the limits of the pieces, on input that comes in small pieces, and with an output that is closed. The second makes the kernel, asks for its theorem and, on AArch64, runs it with 2,000 random arguments.
