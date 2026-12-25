# Proposal: Each Verifier Reads the File Itself

- **Date:** 2026-12-24
- **Status:** Built: both verifiers, the theorems, the front end, the tests and all examples. The reviews of the first draft and of
  the code are worked in (section 8).
- **What is asked:** may both verifiers take the file that Carol received, and no longer a text about it that Python wrote?

## 1. What it is for

Carol receives `bob.o`. She has chosen a contract, and wants to know that this file keeps it. Until now `ode audit` went three
steps:

```
bob.o  --Python-->  a statement: which functions, which instructions, which inner contracts  --both verifiers-->  shown
```

`odeverify` is proved sound, and its theorem spoke of the statement. If Python misread the file, both verifiers said `shown` of
code that was not in it. The second verifier did not help, since it was given the same statement. For an object with two
functions of 3 and 6 instructions, that step ran 1,825 different lines of 13 Python files.

The aim, in one sentence: Carol relies on one verifier of her choice, on the table of what each instruction does, and on her
processor, and on no other program of ours.

## 2. What Carol does

```sh
odeverify   ctgvcdctw5snweeycavhm6abh5bp3w5bjdd3mu6xiuaiejwjfh7q bob.o answer.acc
ode-verify2 ctgvcdctw5snweeycavhm6abh5bp3w5bjdd3mu6xiuaiejwjfh7q bob.o answer.acc
```

She names the contract by its ID, which is the hash of its text. Then come the file and the text of each contract that the file
may require. Each verifier answers in one line and with its exit status, 0 or 1:

```
requires em5gufx4cjqtq4nlk35l4xj3sfuz6be5ooz3ijyopqd4ctho5eka
```

This says: the function in the file keeps the chosen contract wherever a function is linked that keeps the one with this ID. A file
that requires nothing gets the answer `shown`. A program is asked about in the same way. The tables for x86-64 and AArch64 are
inside each verifier, so no path chooses them; `--table` prints them.

`ode audit` runs these commands and prints what they say with some facts about the file. Nobody has to rely on it.

## 3. What a verifier reads

One principle holds at each step: *finding* is relied on for nothing, *writing* is what is relied on, and the verdict is that the
bytes are equal.

**The file is the one that is written for its parts.** The parts are the functions and their code, the calls, the contract and the
proof. A verifier finds them in the file, writes the file for them, and compares. Any difference is a refusal. So the format is
defined by the function that writes it (`Object.file`, in Lean), and everything that a hand-made file might hide is refused without
being named: a second section of code, a symbol that nobody expects, bytes between two functions, names or relocations in another
order. The report describes this file in section 6.1.

**An instruction is what the table writes.** Each row of a table says in which ways its instances are written in bytes. A verifier
looks for a row and its fields, writes the instance, and compares the bytes.

**A contract is named by its hash.** Both verifiers compute BLAKE3. The contract in the file has to have the ID that Carol chose. The
exported function has the name `accord_` and this ID. A function that is called and not in the file has the ID of what it has to keep in its
name, and one of the texts that Carol gave has to have this hash. The order of the texts makes no difference.

**What the proof says of private functions is a step of the proof.** The proof section begins with their contracts and with
definitions, in lines that the verifiers read already. Whatever they say is shown of the code, or the file is refused.

## 4. What an answer means now

The theorems start from the bytes. For a program (`SoundProgram.program_sound`):

> If `odeverify ID FILE` answers `shown`, then FILE is the file for some parts; the contract in it has the hash ID; and the
> program, once the system has loaded this file, keeps the contract for every input that it allows.

For a function (`SoundObject.verifyObject_sound`) it says the same of every program that has the functions of the file where the
file says, and that has, for each contract that is required, a function that keeps it. If each function of a program comes from a file
that was accepted, the conditions are met (`add_up`, `program_adds_up`); no two of these files need to be verified together.

`Receipt.lean` is for somebody who has understood a contract. He proves in Lean what its equations come to, for example that the output is
the BLAKE3 hash of the input. He then has a theorem about every file with this contract that `odeverify` accepts. Six of the
examples had such proofs already, through the statement that Python wrote. That took 3,522 lines of Python in ten files and 1,900
lines of Lean, which are gone. They share one file of each now: `examples/receipt.py`, 164 lines, and `Receipt.lean`, 149.

What the theorems do not cover: that `odeverify`, a compiled program, does what its Lean text says; that a processor does what the
table says, which is tested row by row; and that a linker and the operating system put the code where they are told. They say that the
contract in the file has the ID that Carol gave. That it is the text that she has read rests on BLAKE3: nobody can find two texts with one hash.
The second verifier, in Rust, has
no theorem. Tests compare it with the first: on each bit of the code of an object, on one bit of every other byte, and on parts
that are changed one at a time.

## 5. What it costs, and what it takes away

The first table counts lines that somebody has to read who wants to know what an answer rests on.

| | Before | Now |
|---|---:|---:|
| Python that reads the file for both verifiers | 16,124 (17 files) | 0 |
| Lean, the verifier and what its theorems speak of | 17,884 | 18,795 |
| Rust, the second verifier | 21,256 | 22,177 |

The verifiers grew by five per cent. Python still prints the report of `ode audit`: 13,052 lines in 11 files, on which no verdict
rests. An answer of `odeverify` takes 9 ms for a small object, and 1.4 s for one with 229 functions.

These are gone, with no notice, since nobody uses them yet:

- the ways of asking a verifier about a file through a statement (`--function`, `--exec`, `--runner`) and the argument that named the
  table;
- the section of an object with contracts in Ode's syntax for its private functions, and its reader;
- archives as the form of a program's first half, and `ode link-exec`. `ode build-runner` writes an object like any other, and `ode link`
  makes the program;
- paths to contracts at the command line: `--contract` and `--requires` take IDs, `--store` the folders where texts may be found;
- read-only data in objects. No function written in Ode has any.

`--statement` stays, for the prover and for the tests of single steps.

## 6. The verifier written in Ode

`./ode-verify` had a theorem with one condition: that it and `odeverify` read the same instructions and the same contract in an object. That was
tested for 246 objects, and could not be proved while `odeverify` saw no bytes. Now both read the same bytes, and it is proved: the theorem has no
condition, and starts from what `./ode-verify` reads (`examples/verifier/core/lean/Verdict.lean`).

`./ode-verify` accepts only some files: one function, at most one other that it calls. For one kind of these `odeverify` finds no verdict: where the
code has a call that is never run and that no relocation names, it cannot read that call. `ode pack` makes no such file.

## 7. What was considered

- **To leave it, and test the Python reader more.** It was well tested. But a mistake in it reached both verifiers.
- **To run the verified decoders of `examples/decode`.** They are written in Ode and proved against the tables. They answer "which
  row is this?", and Python would still have written a statement of the answers.
- **To put the decoded instructions into the object**, so that a verifier only has to encode them and compare. The object would then
  say everything twice.
- **To give the verifiers a format of their own instead of ELF.** Then a program of ours would stand between the file that is verified
  and the file that is linked.
- **To accept more than one form of file**, for example with other gaps between functions, or with a tail that two functions share. Each
  form would be one more thing to define, prove and test. The old kernels that needed it are gone.

## 8. What the reviews changed

**The first draft.** Two reviewers read the first draft beside the code, two without it. All four recommended the change. They asked for these things, and
all but the last are done:

- *Finding* and *writing* apart at every level, with only the second in the theorems.
- Each call and each relocation matched one to one, and texts matched by hash instead of by position.
- Programs too, and not only objects, before the claim is made.
- Tests that compare the Rust verifier with the one in Lean on changed files.
- The parameter for read-only data taken out of the theorems. It is always empty now. This is a change of its own, and comes next.

**The code.** Four more reviews of the proposal, and eight of the code in parts, found no file that is accepted and should not be. They
led to these changes, each with a test:

- The Lean verifier passed over a line `piece …` in a proof section, and the Rust one refused it. Both refuse it now.
- Each verifier decides by the name that a file exports whether it is a program. The Lean one had looked for a word in the contract.
- `requires` is followed by the hash of the text that was given, computed anew, and not by a part of a name.
- The relocations of an object stand in the order of the code, and none twice. Functions that cover each other are refused before
  their code is copied: a file of 1 MB, with 2,000 of them, had made `odeverify` use 6 GB.
- A receipt for a function also says what its result may depend on, if its contract does.
- `ode link` took a definition without parameters for a constant, and wrote a proof that both verifiers refused.

**Errors planted in the Rust reader.** It has no theorem, so its tests have to be good. Several hundred small errors were put into it, one at
a time. Most of those that no test noticed were in how it *looks for* the parts, where an error can only make it refuse a good file. The
others led to tests: that an object exports the name of its own contract, that a proof does not define again what the contract defines, that
there is less than 128 MiB of code, and every bit of an instance of each instruction form. They also showed that the tests beside the Rust
code were no longer built. They run with the others now.

Asked for, and left: that a verifier's answer name the processor (a file for another one neither links nor runs); and that no function
end in instructions that do nothing (a symbol may then say that a function ends a little later than it does, and nothing else depends on
that).
