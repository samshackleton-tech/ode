# `./accord-verify-ode`: a verifier written in Ode

An Ode function has a contract: what it returns, how much stack it uses, and what an observer may learn from how it runs.
`ode pack` compiles the function and puts three things into one object: the machine code, the contract, and a proof that the
code keeps the contract. Two programs can check such a proof: `accord-verify-lean`, in Lean, and `accord-verify-rust`, in Rust.

This folder has a third, written in Ode itself, for small functions. Two things connect its answer with what the function does.
`accord-verify-lean` and `accord-verify-rust` verify that the machine code of this verifier meets its specification. And a proof in Lean shows
what that specification is worth: a function that this verifier accepts keeps its contract, as long as the one that it calls
keeps its own. "Keeps" has the meaning that it has for `accord-verify-lean`, on the same model of the processors. The proof starts from
the bytes that this verifier reads.

## An example

`answer.ode` returns 42 for every `x` that its contract allows. The contract limits `x` to 0..100, so `x >= 200` is never true.
`vartime` says that how the function runs may depend on `x`, so that an observer may learn something about it:

```ode
extern "C" fn answer(x: vartime u64 in 0..100) -> vartime u64
    ensures result == 42
    stack(0)
{
    if x >= 200 { return 99 }
    return 42
}
```

Save it in the root of the repository, and run this there. The verifier reads the name of the contract that you want kept, on a
line of its own, and then the object, which can be for x86-64 or AArch64. The name is the hash of the contract's text, and
`ode pack` prints it.

```sh
python3 examples/verifier/core/build_accord_verify_ode.py accord-verify-ode     # makes the verifier: a static x86-64 Linux program, no libc
./ode pack answer.ode --out answer.o
(echo em5gufx4cjqtq4nlk35l4xj3sfuz6be5ooz3ijyopqd4ctho5eka; cat answer.o) | ./accord-verify-ode
```

It writes `1 00`: accepted. This means, for every call that follows the calling convention of the platform and leaves the
function the stack that the contract asks for:

- For every argument that the contract allows, the function returns, and returns what the contract says.
- It uses no more stack than the contract allows. It writes to nothing but its own stack, and leaves the registers and the stack
  pointer as a caller expects.
- The trace is the sequence of instructions it runs and of addresses it uses. With code and stack at the same addresses, it is
  the same for any two allowed inputs that agree on everything marked `vartime`. Here `x` is marked, so the trace may depend on
  it.

If it cannot establish this, it writes `0` and a number that says why; `fn_verify_spec.ode` has the list.

## Two objects, checked apart

Alice writes `answer`, and Bob a function that calls it. All that he needs of hers is the text of its contract, `answer.acc`,
which they agreed on. She need not have written the function. This is `bob.ode`, which names that contract by its ID:

```ode
extern "C" fn answer = "em5gufx4cjqtq4nlk35l4xj3sfuz6be5ooz3ijyopqd4ctho5eka"

extern "C" fn bob(x: vartime u64 in 0..50) -> vartime u64
    ensures result == 42
    stack(16)
{
    let y: vartime u64 = answer(x + 50)
    return y
}
```

To check his object, give the text of her contract too:

```sh
./accord id answer.ode --out answer.acc                           # the contract alone, which needs no more than its lines
./ode pack bob.ode --out bob.o
(echo ctgvcdctw5snweeycavhm6abh5bp3w5bjdd3mu6xiuaiejwjfh7q em5gufx4cjqtq4nlk35l4xj3sfuz6be5ooz3ijyopqd4ctho5eka; cat answer.acc bob.o) | ./accord-verify-ode
```

The first line now has two names: the contract that his function has to keep, and the one that it may count on. `1 00` means: if
the function that it calls keeps Alice's contract, then his keeps his. The verifier checks that the text has the second name,
and that his object calls a function by that name. What the answer is about is in your line alone, whoever wrote the files: a
file that brings the text of a contract which the line does not name is refused.

Her object is verified by itself. Neither check needs the other object. If both are accepted, and the linker sets his call to
her function, then his function keeps his contract. If hers called a third, that one would have to be verified too, and so on,
down to a function that calls none.

## How it decides

It follows the code with symbols in place of numbers: a register holds `x + 3`, say. A branch whose outcome is not known makes
two paths, and each path keeps what it knows as facts of the form `x <= y + c`. Read such a fact as a step from `x` to `y`, of
length `c`. Steps can be put together: `x <= y + 3` and `y <= z + 4` give `x <= z + 7`. The shortest way from `x` to `z` gives
the tightest bound. By such bounds the verifier shows that a branch cannot go one way, that a sum stays below 2^64, that an
argument is in the range that Alice's contract asks for, and that the result is the right one.

Of a loop it follows one round, with symbols that stand for the numbers of any round. The proof names where the loop starts, the
registers that every round leaves as they are, what is true at the start of every round, and a register whose number is larger
after each round. Since that number stays below 2^64, the loop ends. The verifier checks all of this. It relies on nothing else
that the proof says.

## What it reads

| Part | Limits |
|---|---|
| Code | At most 960 bytes and 240 instructions, of 30 forms on x86-64 and 31 on AArch64: moves, `add`, `sub`, `and`, `or`, `xor`, `cmp`, conditional moves and jumps, calls, `push` and `pop`, loads and stores of stack slots (`fn_code_spec.ode`). They may use any register but AArch64's x18, which is the platform's |
| Contract | At most 4 parameters, `u64`, each with or without a range and `vartime`. It can say that the result equals a number below 2^32 or one of the parameters, and how much stack is used, `stack(N)`. Nothing else (`fn_contract_spec.ode`) |
| Control flow | At most 256 steps over all paths; at most one loop, with up to 4 variables and 4 facts; calls to at most one other function |

Anything outside this is refused. And outside the code and the proof, every byte of the object has to be what `ode pack` writes
for these parts, since a linker acts on more of an object than its code.

## What you rely on

- **You, that the contract is the one you want.** The verifier compares a name. Read the text that has it.
- **`accord-verify-lean` or `accord-verify-rust`**, that the machine code of this verifier, 43 KB, meets its specification, the files
  `*_spec.ode`.
- **Lean, and the definitions that the theorems below use**, that `1 00` means what this page says. A verifier can meet its
  specification and still be wrong. The first version of this one did, and it accepted 18 of 30 faulty test objects.
  `lean/Says.lean` has the theorems, with every definition of this folder that they use.
- **The processor, the system and the linker**, that they do as their manuals say.

## What is proved

`accord-verify-lean` has its own theorem, about definitions in `proof-core/`: `Meets` and `TraceOk` say what it is to keep a contract,
for a model of the processors whose instructions are the rows of `core/x86.tab` and `arm64/arm64.tab`; `Object.file` says which
file Ode writes for given parts; `contractId`, what the hash of a text is; and `readFunction`, which contract a text says. Four
theorems in `lean/` say in the same words what this verifier's answer means.

> **`one_object`.** Suppose the answer is `1 00`. Then what was read is a line, the texts of contracts, and an object. The line has
> the hash of the object's contract, and the hashes of the contracts that it requires; the texts are theirs. The object is, byte
> for byte, the file that Ode writes for its parts. The object's function is what the tables give for the bytes of its code. And
> in every program where the functions that have the names of the required contracts keep them, it keeps its own: it does what
> `readFunction` reads in the text, and its trace shows no more than that allows.
>
> **`by_lean_verifier`.** The last sentence is also true of an object that `accord-verify-lean` accepts.
>
> **`add_up`.** Take objects for one kind of processor that were accepted one by one, each by one of these two verifiers, and
> each requiring only contracts of those before it. In every program that has their functions under their names, every one of
> these contracts is kept.
>
> **`receive`.** Suppose that `accord-verify-lean` accepts a file for the contract of the program `accord-verify-ode`. Then the program in this
> file, as the system starts it, reads all of its input, if that is no more than 1 MiB, and ends. If it has written `1 00`, its
> input is as `one_object` says.

So nobody has to know how this verifier takes an object apart, or what it makes of the bytes. And a function that is too large
for it can be verified by `accord-verify-lean`, and be called by one that is not.

The first of them is about the answer that the contract of this verifier asks for. The last is about the program that you run. It
starts from the contract's text, `lean/accord-verify-ode.acc`: Lean makes its own definitions from those in the text, and proves that
they say what `accord-verify-lean` reads there. The proofs use only the three standard axioms of Lean. The first command here has Lean verify them. The second asks both verifiers about
the program, and then sees whether its contract is the one that `receive` is about:

```sh
python3 examples/verifier/core/test_lean.py                       # two minutes
python3 examples/receipt.py examples/verifier/core/lean/Program.lean nmo7kfms7x2o7bzctq5zvnanjxaa6lunxzohpuge3finmqmj2mna accord-verify-ode
```

## What is tested

A test can find a fault, and cannot show that there is none.

- **Pairs.** `fn_cases.py` has 128 pairs of objects. The two of a pair are alike but for one thing, and for it one of them does
  not keep its contract. All 128 of these are refused, and all 128 of the others accepted.
- **Instructions.** For 68,846 instructions of x86-64 and 27,518 of AArch64, `test_fn_code.py` compares what the verifier takes
  them for with the tables `core/x86.tab` and `arm64/arm64.tab`. They agree. The tables are tested too: their rows are run on
  processors of both kinds.
- **Contracts.** We changed words of contracts at random, 14,400,000 times, and each character of two contracts to every
  other. Every changed text that this verifier accepted, Ode's own front end accepts too, and reads the same in it.
- **Changed objects.** We changed each bit of the code of 164 objects in turn, and found no broken contract among those still
  accepted. We changed each bit of the rest of four objects, apart from the proof: all were refused.
- **Search.** `fuzz_fn_verify.py` makes functions and proofs, true and false, changes them at random, and runs what is accepted
  in an emulator made of the instruction tables. Of 21,797,376 objects 6,235,378 were accepted, and it found no broken contract
  among them. On the first version of the verifier the same search finds one in seconds.
- **Changes to the verifier itself.** We made 2,615 changes to its code, one at a time: a check gone, or a number one greater.
  105 do not compile, and the tests notice 2,189 of the others. We read the remaining 321, and found none that lets the verifier
  accept something wrong. They take away a check that another one repeats or that only a proof needs, change something that
  has no effect, or make the verifier refuse more.

## Files

Each `*_spec.ode` says what the file of the same name does, and has the comments a reader needs.

| File | What it does |
|---|---|
| `fn_verify` | the whole: reads the parts, asks the others, answers |
| `fn_object` | is this the file that `pack` writes for its parts? |
| `acc_cid_gate`, `fn_tokens`, `fn_contract` | the contract: does it have this name, and what does it say? |
| `fn_proof` | what the proof says of the loop |
| `fn_code`, `fn_prog` | the machine code, as a program of simple operations |
| `cfg_verify` | follows every path of that program |
| `facts` | what a path has shown, and what follows from it |
| `words` | a table of numbers: the one kind of memory that all of these use |

`lean/` has the proof. It is about `lean/accord-verify-ode.acc`, the contract of the program, which `make_lean.py` writes when the
specification changes. The contracts are the same on both machines: that of the program is
`nmo7kfms7x2o7bzctq5zvnanjxaa6lunxzohpuge3finmqmj2mna`, and that of `ode_verify`, the function that it calls, is
`gcnmxrxprqjqpdv32b5wflgcg42wzksu6elrcpdk3l5xrrd5726a`.

```sh
python3 examples/verifier/core/test_fn_verify.py                  # five minutes
```
