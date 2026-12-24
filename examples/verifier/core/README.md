# `./ode-verify`: a verifier written in Ode

An Ode function has a contract: what it returns, how much stack it uses, and what an observer may learn from how it runs.
`ode pack` compiles the function and puts three things into one object: the machine code, the contract, and a proof that the
code keeps the contract. Two programs can check such a proof: `odeverify`, in Lean, and `ode-verify2`, in Rust.

This folder has a third, written in Ode itself, for small functions. `odeverify` and `ode-verify2` verify that the machine code
of this verifier meets its specification. And a proof in Lean shows what that specification is worth: a function that this
verifier accepts keeps its contract, as `odeverify` understands it, on the same model of the processors. The proof assumes
that both verifiers read the same instructions and the same contract in an object, which is tested.

## An example

`answer.ode` returns 42 for every `x` that its contract allows. The contract limits `x` to 0..100, so `x >= 200` is never true.
That `x` is `vartime` means that an observer may learn of it from how the function runs:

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
line of its own, and then the object. The name is the hash of the contract's text; `ode pack` prints it.

```sh
python3 examples/verifier/core/build_ode_verify.py ode-verify     # makes the verifier: a static Linux program, without libc
./ode pack answer.ode --out answer.o
(echo em5gufx4cjqtq4nlk35l4xj3sfuz6be5ooz3ijyopqd4ctho5eka; cat answer.o) | ./ode-verify
```

It writes `1 00`: accepted. This means:

- For every argument that the contract allows, the function returns, and returns what the contract says.
- It uses no more stack than the contract allows. It writes to nothing but its own stack, and leaves the registers and the stack
  pointer as a caller expects.
- The trace, which is the sequence of instructions it runs and of addresses it uses, is the same for any two allowed inputs
  that agree on everything marked `vartime`. Here `x` is marked, so the trace may depend on `x`.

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
./ode canon answer.ode --out answer.acc                           # the contract alone, which needs no more than its lines
./ode pack bob.ode --out bob.o
(echo ctgvcdctw5snweeycavhm6abh5bp3w5bjdd3mu6xiuaiejwjfh7q; cat answer.acc bob.o) | ./ode-verify
```

`1 00` now means that his function keeps his contract if hers keeps hers. Bob's object names Alice's contract, so the text of
another is refused. If both objects are accepted, and the linker sets his call to her function, then his function keeps his
contract. The two need not be verified together. If her function called a third, that one would have to be verified too, and
so on, down to a function that calls none.

## How it decides

It follows the code with symbols in place of numbers: a register holds `x + 3`, say. A branch whose outcome is not known makes
two paths, and each path keeps what it knows as facts of the form `x <= y + c`. Read such a fact as a step from `x` to `y`, of
length `c`. Steps can be put together: `x <= y + 3` and `y <= z + 4` give `x <= z + 7`. The shortest way from `x` to `z` gives
the tightest bound. With such bounds the verifier decides whether a branch can go a certain way, whether a sum stays below
2^64, whether an argument is in the range that Alice's contract asks for, and whether the result is the right one.

Of a loop it follows one round, with symbols that stand for the numbers of any round. The proof names where the loop starts, the
registers that every round leaves as they are, what is true at the start of every round, and a register that grows from round to
round. Since no register can grow for ever, the loop ends. The verifier checks all of this. It relies on nothing else that the
proof says.

## What it reads

| Part | Limits |
|---|---|
| Code | At most 960 bytes and 240 instructions, of 30 forms on x86-64 and 31 on AArch64: moves, `add`, `sub`, `and`, `or`, `xor`, `cmp`, conditional moves and jumps, calls, `push` and `pop`, loads and stores of stack slots (`fn_code_spec.ode`). They may use any register but AArch64's x18, which is the platform's |
| Contract | At most 4 parameters, `u64` or `usize`, each with or without a range and `vartime`. The contract can say that the result is a number below 2^32, or one of the parameters; and `stack(N)`. Nothing else (`fn_contract_spec.ode`) |
| Control flow | At most 256 steps over all paths; at most one loop, with up to 4 variables and 4 facts; calls to at most one other function |

Anything outside this is refused. And outside the code and the proof, every byte of the object has to be what `ode pack` writes
for these parts, since a linker acts on more of an object than its code.

## What you rely on

- **You, that the contract is the one you want.** The verifier compares a name. Read the text that has it.
- **Its specification**, the files `*_spec.ode`: what they define is what `1 00` means. A verifier can meet its specification and
  still be wrong. The first version of this one did: it accepted 18 of 30 faulty test objects. The next two sections say what is
  proved of the specification now, and what is tested. If that is not enough for you, use `ode audit`, which asks the other two.
- **`odeverify` or `ode-verify2`**, that the machine code of this verifier, 43 KB, meets its specification.
- **The processor and the linker**, that they do as their manuals say.

## What is proved

`Meets` and `TraceOk` are what `odeverify` means by keeping a contract. They are defined in `proof-core/`, for a model of the
processors whose instructions are the rows of `core/x86.tab` and `arm64/arm64.tab`. The theorem `two_objects` in
`lean/Object.lean` says of this verifier:

> Suppose it accepts Bob's object, given the text of Alice's contract, and Alice's object, given nothing else; and `odeverify`
> reads the same instructions and the same contracts in both. Then in every program that has the two functions where they are named, each
> meets its contract, and no trace shows more than the contract lets it.

For any given object Lean can compute whether both verifiers read the same (`codeOk` and `says`, in `lean/Agree.lean`). They do
in all 246 objects that `test_lean.py` tries: functions with every form of instruction that this verifier knows, and contracts
of every kind.

The theorem is about the contract of `ode_verify`: it says what follows if `ode_verify` returns what its contract says. That the
program you run does so is what `odeverify` and `ode-verify2` verify. The proof uses only the three standard axioms of Lean. This
command has Lean verify it, and compare what is read in those objects:

```sh
python3 examples/verifier/core/test_lean.py                       # two minutes
```

## What is tested

A test can find a fault, and cannot show that there is none.

- **Pairs.** `fn_cases.py` has 128 objects that do not keep their contracts, each with a twin that does and differs in that
  alone. All 128 are refused, and all 128 twins accepted.
- **Instructions.** For 68,846 instructions of x86-64 and 27,518 of AArch64, `test_fn_code.py` compares what the verifier takes
  them for with the tables `core/x86.tab` and `arm64/arm64.tab`. They agree. The rows of the tables are run on processors.
- **Contracts.** We changed words of contracts at random, 14,400,000 times, and each character of two contracts to every
  other. Every changed text that this verifier accepted, Ode's own front end accepts too, and reads the same in it.
- **Changed objects.** We changed each bit of the code of 164 objects in turn, and found no broken contract among those still
  accepted. We changed each bit of the rest of four objects, apart from the proof: all were refused.
- **Search.** `fuzz_fn_verify.py` makes functions and proofs, true and false, changes them at random, and runs what is accepted
  in an emulator made of the instruction tables. Of 7,378,176 objects 2,088,754 were accepted, and it found no broken contract
  among them. In the first version of the verifier it finds one in seconds.
- **Changes to the verifier itself.** We made 2,602 changes to its code, one at a time: a check gone, or a number one greater.
  105 do not compile, and the tests notice 2,182 of the others. We read the other 315, and found none that lets the verifier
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

`lean/` has the proof, and `make_lean.py` writes the definitions it is about. `ode_verify`, the function that
`./ode-verify` runs, has one contract on both machines: `gbyixmzaioclcm26zhpjzh6yf7ywcoj7qnv5blo4scluzjl3gj7q`.

```sh
python3 examples/verifier/core/test_fn_verify.py                  # five minutes
```
