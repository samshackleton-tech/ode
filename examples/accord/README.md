# Machine code that keeps Accord contracts

This folder has the contracts of the [Accord report](../../paper/ACCORD-LANGUAGE.pdf). For four of them there is also machine code that keeps them, for x86-64 and for AArch64. It was compiled from Ode, a small language for code that comes with a proof. Each source is beside its contract.

| Contract | What the code does | Source |
|---|---|---|
| [`find.acc`](find.acc) | finds the first byte `b` in `a` | [`find.ode`](find.ode) |
| [`add_into.acc`](add_into.acc) | adds eight 32-bit numbers to eight others | [`add_into.ode`](add_into.ode) |
| [`choose.acc`](choose.acc) | copies `x` or `y`, and its timing does not show which | [`choose.ode`](choose.ode) |
| [`quarter_round.acc`](quarter_round.acc) | computes the quarter round of ChaCha20 | [`quarter_round.ode`](quarter_round.ode) |

Each object file, such as `find.x86-64.o`, has three things in it: the instructions, the text of the contract, and a proof that the instructions keep the contract on every call. A verifier is a program that reads this file and checks the proof. It needs no source and no compiler.

## Verify the code

You need Python 3.9 or later and [Rust](https://rustup.rs). There are two verifiers. Build the one in Rust, from the root of the repository:

```sh
(cd proof-core/verify2-rs && cargo build --release --locked)
```

Read [`find.acc`](find.acc) and decide whether it asks for what you want. Its ID is a hash of what it says, so one ID always stands for one contract:

```console
$ ./accord id examples/accord/find.acc
f45ni7wughrp4o3iso3acuoumnn6x5dtdd6xw4qmkwpozhkuu3fa
…
```

Does the machine code keep the contract with this ID?

```console
$ ./accord verify examples/accord/find.x86-64.o --verifier rust --contract f45ni7wughrp4o3iso3acuoumnn6x5dtdd6xw4qmkwpozhkuu3fa
…
  CODE:              1 function, 49 B
…
  VERDICT:           shown
```

`shown` is about every call. For every `a`, of any length, and every `b`, the code returns the place of the first `b`, or the length of `a` if there is none. It is also about what the contract does not allow. There is no `may change`, so the code writes to no memory. There is no `may use`, so it takes no stack. And `may reveal a, b` lets its timing depend on `a`, on where `a` is, and on `b`, but on nothing else.

## Try to fool it

Byte 97 of that file, counted from 0, is 75 in hexadecimal: `jne`, which skips `return i` as long as the byte has not been found. Change it to 74 (164 in octal), which is `je`, and jumps in the opposite case:

```console
$ cp examples/accord/find.x86-64.o /tmp/fooled.o
$ printf '\164' | dd of=/tmp/fooled.o bs=1 seek=97 conv=notrunc
$ ./accord verify /tmp/fooled.o --verifier rust --contract f45ni7wughrp4o3iso3acuoumnn6x5dtdd6xw4qmkwpozhkuu3fa
…
  VERDICT:           refused
…
```

Or send good code for another contract. `choose.x86-64.o` has a valid proof, but `find` is what you asked for:

```console
$ ./accord verify examples/accord/choose.x86-64.o --verifier rust --contract f45ni7wughrp4o3iso3acuoumnn6x5dtdd6xw4qmkwpozhkuu3fa
…
  VERDICT:           refused
  ERROR:             accord-verify-rust: refused: the contract in this file is mbgljy4i5mfnjixyjq3zzvu56wnyjfs5pnrxmsqisvog7czttazq, and not f45ni7wughrp4o3iso3acuoumnn6x5dtdd6xw4qmkwpozhkuu3fa
```

## Call it

The file exports one function, which C can call like any other. Its name is `accord_` followed by the ID of its contract. [`call.py`](call.py) calls it on Linux and on a Mac with Apple silicon. This looks for the first `c` in `machine code`:

```console
$ python3 examples/accord/call.py find "machine code" c
2
```

## Make the proof yourself

For this you also need [Lean](https://lean-lang.org/install/). The prover and the second verifier take a few minutes to build:

```sh
(cd proof-core && lake build)
```

Compile the source, find a proof, and ask both verifiers:

```console
$ ./ode pack examples/accord/find.ode --target x86-64 --out /tmp/find.o
…
  VERIFIERS:         lean (shown), rust (shown)
  VERDICT:           shown
```

Now make a mistake in the source, and return the first byte that is *not* `b`:

```console
$ sed 's/a\[i\] == c/a[i] != c/' examples/accord/find.ode > /tmp/mistake.ode
$ ./ode check /tmp/mistake.ode --store examples/accord --target x86-64
refused with a proof: counterexample (find, probe #2):
…
  input:    a=[65], a_len=1, b=1
…
  actual:   result = 0, a_len = 1, b = 1
…
```

The tool has found a call on which the contract is broken. There is no 1 in `[65]`, so the answer has to be 1, the length. This code answers 0, and `if index < len(a) then a[index] = b` is not so.

## Write your own

The folder [`small`](small) has seventeen more contracts to start from, each with its source:

| Contract | What the code does | Source |
|---|---|---|
| [`clamp.acc`](small/clamp.acc) | brings a number into a range | [`clamp.ode`](small/clamp.ode) |
| [`count.acc`](small/count.acc) | says how often `b` is in `a`, and its timing shows only how long `a` is | [`count.ode`](small/count.ode) |
| [`digit.acc`](small/digit.acc) | says whether a byte is one of the characters 0 to 9 | [`digit.ode`](small/digit.ode) |
| [`equal.acc`](small/equal.acc) | compares two arrays, and its timing does not show where they differ | [`equal.ode`](small/equal.ode) |
| [`fill.acc`](small/fill.acc) | writes the same byte to every place of an array | [`fill.ode`](small/fill.ode) |
| [`hex.acc`](small/hex.acc) | gives the value of a hexadecimal digit, or -1 for any other character | [`hex.ode`](small/hex.ode) |
| [`index.acc`](small/index.acc) | finds the first byte `b` in `a`, or gives -1 if there is none | [`index.ode`](small/index.ode) |
| [`load_be.acc`](small/load_be.acc) | reads a 32-bit number, the highest byte first | [`load_be.ode`](small/load_be.ode) |
| [`mask.acc`](small/mask.acc) | XORs an array with another one of the same length, and its timing shows only how long they are | [`mask.ode`](small/mask.ode) |
| [`memmove.acc`](small/memmove.acc) | copies an array to another one, which may overlap it in any way | [`memmove.ode`](small/memmove.ode) |
| [`move.acc`](small/move.acc) | moves bytes from one place of an array to another, where the two may overlap | [`move.ode`](small/move.ode) |
| [`prefix_sum.acc`](small/prefix_sum.acc) | replaces each number of an array by the sum of all numbers up to it | [`prefix_sum.ode`](small/prefix_sum.ode) |
| [`reverse.acc`](small/reverse.acc) | turns an array around, in place | [`reverse.ode`](small/reverse.ode) |
| [`sorted.acc`](small/sorted.acc) | says whether an array is in order | [`sorted.ode`](small/sorted.ode) |
| [`swap.acc`](small/swap.acc) | exchanges two elements of an array | [`swap.ode`](small/swap.ode) |
| [`upper.acc`](small/upper.acc) | turns the small letters of a text into capitals, in place, and its timing shows only how long the text is | [`upper.ode`](small/upper.ode) |
| [`xor_to.acc`](small/xor_to.acc) | XORs each byte of an array with a key and writes the result to another array, or to the same one | [`xor_to.ode`](small/xor_to.ode) |

1. Say what you want in a contract. The [Accord report](../../paper/ACCORD-LANGUAGE.pdf) describes the language.
2. Get its ID with `./accord id`.
3. Write the code in a file beside the contract. The function names the ID that it is for, as in `extern "C" fn clamp(x, lo, hi) = "…" { … }`. The [Ode report](../../paper/ODE.pdf) describes the language of the code.
4. Ask for a proof:

```console
$ ./ode check examples/accord/small/equal.ode --target x86-64 --verifier both
shown: equal (…)
…
```

Where there is no proof yet, the tool shows a call on which the contract is broken, or the step at which the proof stops. A loop needs an `invariant`, which says what is so each time it comes around. [`fill.ode`](small/fill.ode) has the shortest one. Those of [`count.ode`](small/count.ode), [`equal.ode`](small/equal.ode), [`index.ode`](small/index.ode), [`mask.ode`](small/mask.ode), [`move.ode`](small/move.ode), [`prefix_sum.ode`](small/prefix_sum.ode), [`reverse.ode`](small/reverse.ode) and [`sorted.ode`](small/sorted.ode) say more.

## What the tools read so far

The report describes the whole language. So far the tools read contracts of procedures that take

- numbers, with or without a sign, and truth values,
- arrays of numbers, whose length is part of the contract, as in `[8]u32`, or any number, as in `[]u32`; those whose numbers have a sign are only read,
- two arrays that may be the same or overlap, where one of them may change and the other one is only read,

and that return a number, a truth value, or nothing. What is required and what is promised can be said with `if`, `and`, `or` and `not`, and what is promised also with `every`, `some`, `sum`, `where`, and definitions. For an array that may change, the contract has to say what all of it is afterwards.

Arrays of numbers with a sign that change, records, definitions that use themselves, objects and programs are still to come. A contract with something in it that the tools do not read yet is refused.

## What `shown` relies on

You rely on the verifier that you run, on its table of what each instruction does ([x86-64](../../core/x86.tab), [AArch64](../../arm64/arm64.tab)), and on your processor to do that. You do not rely on the Ode compiler, on the prover, or on whoever sent you the file.

The two verifiers were written apart from each other, one in [Rust](../../proof-core/verify2-rs) and one in Lean. Of the one in Lean it is proved what its `shown` means, from the bytes of the file to the runs of the machine ([`verify_sound`](../../proof-core/SoundAccord1Verify.lean)). What it is to keep a contract is defined in [`Accord1.lean`](../../proof-core/Accord1.lean), in the terms of the report.
