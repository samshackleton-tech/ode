# Does this file have the contract that I chose, and is it well made?

Carol has an ID: the hash of the contract that she chose. Somebody sends her a file. Two small Linux programs, written in Ode, look at it before anything else does. `gate-check` reads the ID and, right after it, an object file; `exec-gate-check` reads the ID and a program. Each writes `1` or `0`. Lean proves what a `1` means:

- The text of the contract in the file has this ID. That is the BLAKE3 hash of the text, in 52 letters and digits (`GateBlake3.blake3_256`, `GateB32.rfc4648Lower32`).
- The file has one section of code and one contract, no hooks that run before or after the code and no symbol from elsewhere. If it is a program, no memory can be both written and run (`GateElf.ValidElf64ETRel`, `GateExecElf.ValidElf64ETExec`).

A `1` does not say that the code keeps the contract, or that an object is fit to be linked: a linker looks at more than these programs do. GCC's, for example, takes the code from an LTO section if an object has one, and `gate-check` lets such a section through. `ode audit` says both, and refuses every file whose form is not exactly the one that Ode writes.

## The parts

The table names each function and program with the contract that it keeps, on x86-64 and on AArch64.

| Part | What it answers | Contract |
|---|---|---|
| `elf_gate` | Is this object file well made, and where is the contract in it? | `qmbgpheqe6sshwibfxj4farrot4jqomljy5mcx576cexdedlngkq` |
| `exec_gate` | The same for a program | `rfxlvuqqgmqnjfn3m6ub2o5ugfp3z7dtqxxkdvvmvpgxonlvw3fq` |
| `b3_hdr` | What is the BLAKE3 hash of the contract at the place that one of these two has found? (Up to 1 MiB) | `55aoqyakr6itzsv2cqlw5xxm6lnzwp6m2showtdwuxloge5cleba` |
| `b3_slice_256` | The same of any part of a buffer | `iq3on2f6m57sndi7xpxcqxodgthy2embtmy73zbvsn4mesjbsina` |
| `gate_verdict`, in [b32_verdict.ode](b32_verdict.ode) | Are these 52 characters the ID that this hash has? Which instructions run does not depend on the hash | `2cn2ahxt2umugty2jffz6p7bcpa6e3gl2urssf5zy6fqz7qylmca` |
| `gate-check` | All of this for an object; up to 1 MiB of input | `ltteh3n4dhobhhxq5ioslkntcduy3hdeunkoexxr4yk7t2izipna` |
| `exec-gate-check` | All of this for a program; up to 1,769,472 bytes of input | `jfapgsslbkr3pv6fduoxiaw2ec5opwmod6ypfb32lzopx4hon6ea` |

Three people make a program, each without the others' code. Bob writes `_start`: it reads the ID and the file, calls three functions one after the other, and writes the answer. He proves his part from Carol's contracts, before the functions exist. Alice writes the functions from the same contracts. Carol puts them together with no compiler and no prover. From the root of the repository, with [both verifiers built](../../docs/QUICKSTART.md):

```sh
G=examples/gate
B=ltteh3n4dhobhhxq5ioslkntcduy3hdeunkoexxr4yk7t2izipna

# Bob
for f in bob_copy_want bob_short; do ./ode pack $G/$f.ode --target x86_64 --verifier both --out $f.o; done
python3 $G/bob_gate_runner.py x86-64 runner.o bob_copy_want.o bob_short.o

# Alice
for f in elf_gate b3_hdr b32_verdict; do ./ode pack $G/$f.ode --target x86_64 --verifier both --out $f.o; done

# Carol
./ode link runner.o elf_gate.o b3_hdr.o b32_verdict.o --out gate-check
python3 examples/receipt.py $G/GateExec.lean $B gate-check

(printf 55aoqyakr6itzsv2cqlw5xxm6lnzwp6m2showtdwuxloge5cleba; cat b3_hdr.o) | ./gate-check       # 1: the contract of b3_hdr
(printf 2cn2ahxt2umugty2jffz6p7bcpa6e3gl2urssf5zy6fqz7qylmca; cat b3_hdr.o) | ./gate-check       # 0: another one
```

`exec-gate-check` is made the same way, with `bob_exec_gate_runner.py`, `exec_gate`, `ExecGateExec.lean` and its own contract. Given its own ID and file, it answers `1`.

## What Lean says

`examples/receipt.py` has both verifiers read the file and then asks Lean for a theorem about it. `Gate.lean` has one for each of three functions, and `composed_gate_sound` for somebody who calls all three. `GateExec.lean` and `ExecGateExec.lean` have one for each program. Behind them are the same decisions written in Lean and why they mean what they should: `ElfModel.lean` and `ExecGateModel.lean` for the file, `Blake3Model.lean` for the hash (by the text of the BLAKE3 specification, checked on four published vectors), `B32Model.lean` for the letters. The files `...Defs.lean` and `...Bridge.lean` show that the definitions in the contracts are these decisions.

## Tests

```sh
python3 examples/gate/test_gate.py             # the three functions
python3 examples/gate/test_programs.py         # both programs
```

Both make everything for both processors. On x86-64 Linux they also run it, on real files of both processors and on files with one fault each: 38 kinds of fault in an object, 49 in a program ([faulty.py](faulty.py)).
