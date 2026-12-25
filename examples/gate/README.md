# Does this file have the contract that I chose, and is it well made?

Carol has an ID: the hash of the contract that she chose. Somebody sends her a file. Two small Linux programs, written in Ode, look at it before anything else does. `gate-check` reads the ID and, right after it, an object file; `exec-gate-check` reads the ID and a program. Each writes `1` or `0`. Lean proves what a `1` means:

- The text of the contract in the file has this ID. That is the BLAKE3 hash of the text, in 52 letters and digits (`GateBlake3.blake3_256`, `GateB32.rfc4648Lower32`).
- The file has one section of code and one contract, no hooks that run before or after the code and no symbol from elsewhere. If it is a program, no memory can be both written and run (`GateElf.ValidElf64ETRel`, `GateExecElf.ValidElf64ETExec`).

A `1` does not say that the code keeps the contract, or that an object is fit to be linked: a linker looks at more than these programs do. GCC's, for example, takes the code from an LTO section if an object has one, and `gate-check` lets such a section through. `ode audit` says both, and refuses every file whose form is not exactly the one that Ode writes.

## The parts

The table names each function and program with the contract that it keeps, on x86-64 and on AArch64.

| Part | What it answers | Contract |
|---|---|---|
| `elf_gate` | Is this object file well made, and where is the contract in it? | `nvr2zmmfjx6iutufraim76xmzaqded2nnlzcajia743icl5l6ssq` |
| `exec_gate` | The same for a program | `bnzd672pctutx6xcfn3ouetun2gpsltg4xyz7tbsbtu2wd5fifpa` |
| `b3_hdr` | What is the BLAKE3 hash of the contract at the place that one of these two has found? (Up to 1 MiB) | `gfid7cna5x357op7r5jbkmdxdck3dk2r7po2dfy7vi3p64ermloa` |
| `b3_slice_256` | The same of any part of a buffer | `55i4wnojsdz2rut344xsvq7xevpu7d5vpmewq3kfzaxnywc5utpq` |
| `gate_verdict`, in [b32_verdict.ode](b32_verdict.ode) | Are these 52 characters the ID that this hash has? Which instructions run does not depend on the hash | `w6ltjx65aijctkh2ztrh57jspkrb6eg6gpbpi5ua6fyeszr4xfua` |
| `gate-check` | All of this for an object; up to 1 MiB of input | `n5u7j4mvdp75ept4tavu23qrgzmqpeoknvdugmev3h2sv3v534ra` |
| `exec-gate-check` | All of this for a program; up to 1,769,472 bytes of input | `5wbwkz2eeski4cto2ondsg2trvgiovqe2qrumfgdw2uq6zdxsmra` |

Three people make a program, each without the others' code. Bob writes `_start`: it reads the ID and the file, calls three functions one after the other, and writes the answer. He proves his part from Carol's contracts, before the functions exist. Alice writes the functions from the same contracts. Carol puts them together with no compiler and no prover. From the root of the repository, with [both verifiers built](../../docs/QUICKSTART.md):

```sh
G=examples/gate
B=n5u7j4mvdp75ept4tavu23qrgzmqpeoknvdugmev3h2sv3v534ra

# Bob
for f in bob_copy_want bob_short; do ./ode pack $G/$f.ode --target x86_64 --verifier both --out $f.o; done
python3 $G/bob_gate_runner.py x86-64 runner.o bob_copy_want.o bob_short.o

# Alice
for f in elf_gate b3_hdr b32_verdict; do ./ode pack $G/$f.ode --target x86_64 --verifier both --out $f.o; done

# Carol
./ode link runner.o elf_gate.o b3_hdr.o b32_verdict.o --out gate-check
python3 examples/receipt.py $G/GateExec.lean $B gate-check

(printf gfid7cna5x357op7r5jbkmdxdck3dk2r7po2dfy7vi3p64ermloa; cat b3_hdr.o) | ./gate-check       # 1: the contract of b3_hdr
(printf w6ltjx65aijctkh2ztrh57jspkrb6eg6gpbpi5ua6fyeszr4xfua; cat b3_hdr.o) | ./gate-check       # 0: another one
```

`exec-gate-check` is made the same way, with `bob_exec_gate_runner.py`, `exec_gate`, `ExecGateExec.lean` and its own contract. Given its own ID and file, it answers `1`.

## What Lean says

`examples/receipt.py` has both verifiers read the file and then asks Lean for a theorem about it. `Gate.lean` has one for each of three functions, and `composed_gate_sound` for somebody who calls all three. `GateExec.lean` and `ExecGateExec.lean` have one for each program. Behind them stands what each definition in the contracts comes to: `ElfModel.lean` and `ExecGateModel.lean` for the file, `Blake3Model.lean` and `B3HdrModel.lean` for the hash (by the text of the BLAKE3 specification, checked on four published vectors), `B32Model.lean` for the letters. These definitions are not copied by hand: `definitions_of` makes them from the text of the contracts, with the proof that they say the same ([how](../../proof-core/README.md#prove-what-a-contract-means)).

## Tests

```sh
python3 examples/gate/test_gate.py             # the three functions
python3 examples/gate/test_programs.py         # both programs
```

Both make everything for both processors. On x86-64 Linux they also run it, on real files of both processors and on files with one fault each: 38 kinds of fault in an object, 49 in a program ([faulty.py](faulty.py)).
