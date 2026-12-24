# Verifying the arithmetic of a proof

A proof in Ode has steps of arithmetic: some rows are given, and from them follows that −1 ≥ 0, so no numbers satisfy them all. Whether such a step is right is for a verifier to decide. That part of a verifier is here, written in Ode, as a function to call, `refute_check`, and as a Linux program, `arith-verify`. **If the answer is 1, the given rows hold for no integers.** A theorem in Lean says so of every file that is accepted with the right contract.

A row is a sum that is at least zero. `r -3 1` says −3 + x ≥ 0. The proof repeats the rows that it starts from, then derives others, and `q` says that the last one is impossible:

```text
given:   r -3 1          x - 3 >= 0
         r 2 -1         -x + 2 >= 0
proof:   r -3 1
         r 2 -1
         s 0 1 1 1 1     -1 >= 0     (row 0 times 1, plus row 1 times 1, divided by 1)
         q               the last row is impossible
```

The caller supplies the given rows. Each row that a proof starts from has to be among them, so a proof cannot assume anything more.

## The function

`refute_check(given, proof)` returns 1 or 0. Its contract is `fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca`, the same on x86-64 and AArch64; it asks for 106,496 bytes of stack and for no feature of the processor. The answer 0 says only that it did not follow the proof: the rows may hold for some integers or for none. The table says how far it goes.

| | Handled | Beyond that |
|---|---|---|
| Each input | up to 1 MiB | the contract does not allow the call |
| Rows of one proof, given and derived | up to 256 | it returns 0 |
| Numbers, also those on the way | between −2¹²⁶ and 2¹²⁶ | it returns 0 |
| A division | that is exact for each variable | it returns 0 |

Make it, and ask what its contract means, from the root of the repository with [both verifiers built](../../docs/QUICKSTART.md):

```sh
./ode pack examples/arith/refute.ode --fn refute_check --c-abi --target x86_64 --verifier both --out refute.o
python3 examples/receipt.py examples/arith/Refute.lean \
  fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca refute.o --controls
```

The second command needs neither the function's source nor the compiler that made `refute.o`. Both verifiers read that file, and Lean answers with the name of a theorem about it, `Refute.receive`. `--controls` also tries fifty other contracts, each with one equation or one limit changed. The theorem must fit none of them.

## The program

`arith-verify` reads one or more such pairs from its standard input and writes one answer for all of them: `1` only if every proof is right. A line `---` stands between the given rows and the proof, and a line `===` between two pairs. Three people make it, and what joins their work is two contracts:

- **Carol**, who will use the program, chooses two contracts: [one for the program](carol_arith_verify.acc), `mhrvnwqhl7lmuuwaohlftsx2da66q6w5jnjacxmmvq7spgkwv4ta`, and [one for a function that reads the pairs](orders/), `p4pmfn4ghn4arfkzdy5d477mu6ydpz72ru463to4pxgcrcui5cza`.
- **Bob** writes `_start`, which reads the input, calls that function, and writes the answer ([bob_runner.py](bob_runner.py), [bob_fmt.ode](bob_fmt.ode)). He can prove his part before the function exists.
- **Alice** writes the function ([stream.ode](stream.ode)). She never sees the contract of the program.
- **Carol** puts the two files together. That takes no compiler and no prover.

```sh
A=p4pmfn4ghn4arfkzdy5d477mu6ydpz72ru463to4pxgcrcui5cza
B=mhrvnwqhl7lmuuwaohlftsx2da66q6w5jnjacxmmvq7spgkwv4ta

# Bob
./ode pack examples/arith/bob_fmt.ode --c-abi --target x86_64 --verifier both --out bob_fmt.o
python3 examples/arith/bob_runner.py x86-64 runner.o bob_fmt.o
./ode audit runner.o --contract $B --requires $A --store examples/arith/orders

# Alice
./ode pack examples/arith/stream.ode --c-abi --target x86_64 --verifier both --out stream.o

# Carol
./ode link runner.o stream.o --out arith-verify
python3 examples/receipt.py examples/arith/ArithExec.lean $B arith-verify

printf 'r -1\n---\nr -1\nq\n' | ./arith-verify        # 1
printf 'r 0 1\n---\nr -1\nq\n' | ./arith-verify       # 0: this row is not among the given ones
```

The program itself runs on Linux; the other commands work on other systems too. For AArch64 say `arm64` in place of both `x86_64` and `x86-64`.

## What the answer 1 means, and what you rely on

`Refute.receive` says of an accepted object file: in every program that has this function, when it is called as its contract allows and returns 1, then `given` and `proof` can be read, the steps are right by the rules of Ode's own verifier (`Ode.Arithmetic.refutes`), and no integers satisfy the given rows. `ArithExec.receive` says of an accepted program that it writes `1` only if this is so for each pair in its input (`ArithStream.verdictLine_sound`).

For that you rely on Lean, on [the table](../../core/x86.tab) of what each instruction does, on `odeverify` having been compiled as it is written, and, when you run the code, on the processor and the operating system. You do not rely on the compiler that made the file, on whoever sent it, or on any Python.

This is one part of a verifier. Reading the rest of a proof, and whether its rows follow from the machine code, are not decided here.

## Files

The table lists the files in the order in which one would read them.

| File | What it has |
|---|---|
| [spec.ode](spec.ode), [refute.ode](refute.ode) | What the function decides, and how |
| [stream_spec.ode](stream_spec.ode), [stream.ode](stream.ode) | The same for a whole input |
| `Refute.lean`, `ArithExec.lean` | The receipts |
| `RefuteArith.lean`, `RefuteParse.lean`, `RefuteLines.lean`, `RefuteScan.lean`, `RefuteModel.lean`, `RefuteVerify.lean` | The same decision written in Lean, and why the rows hold for no integers when it is 1 |
| `ArithStream.lean` | The same for a whole input |
| `RefuteDefs.lean`, `RefuteBridge1..3.lean`, `ArithExecDefs.lean`, `ArithExecBridge1..3.lean` | Why the definitions in the contracts are this decision |
| [shadow.py](shadow.py) | Calls the function on every step of arithmetic in the proofs of real object files |
| [test_arith_verifier.py](test_arith_verifier.py), [test_arith_exec.py](test_arith_exec.py) | The tests: both processors, both verifiers, the receipts with their controls, and runs on inputs made to mislead |
