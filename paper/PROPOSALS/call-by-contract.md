# Proposal: Call a Function by Its Contract, Before It Exists

- **Date:** 2026-12-24
- **Status:** Accepted on 2026-12-24, on one condition: that only its hash names the contract, and never a path (section 9).
- **What was asked:** may `extern "C" fn NAME = STRING` become part of the language, where STRING is the path of a
  contract or its ID? The verifiers, the theorems, `--requires` and `ode link` do not depend on the answer.

## 1. What it is for

Alice will sell Bob a function. They have agreed on its contract, and she has not written it. Bob wants to
write the function that calls hers, have it proved, and deliver it. Carol buys from both. She wants to verify
each delivery by itself, and to know that the two together do what Bob's contract says.

Ode's verifiers, `odeverify` in Lean and `ode-verify2` in Rust, could do nearly all of this. The language could not
say it. A call needed a body. So Bob had to write a stand-in for Alice's function, and `ode pack` put the stand-in
into his object.

## 2. What Bob writes

This is what they agreed on:

```ode
extern "C" fn answer(x: vartime u64 in 0..100) -> vartime u64
    ensures result == 42
    stack(0)
```

`ode canon` makes the contract of it, the file `answer.acc`. The hash of that text is the contract's ID,
`em5gufx4…`. Bob writes:

```ode
extern "C" fn answer = "em5gufx4cjqtq4nlk35l4xj3sfuz6be5ooz3ijyopqd4ctho5eka"

extern "C" fn bob(x: vartime u64 in 0..50) -> vartime u64
    ensures result == 42
    stack(16)
{
    return answer(x + 50)
}
```

**The one new rule: after `extern "C" fn NAME = "ID"`, NAME is the function that will be linked under that
contract's ID.** A call of it is verified on the assumption that the function keeps the contract. The grammar grows by that one
line. Three things are kept apart:

- **`answer` is Bob's own name.** It belongs to the file it stands in, and never leaves it. Any module may have such a declaration.
- **The ID is what decides.** It fits one contract, and no other. Calls in different files that name one contract go to one
  function. What is declared and not called is not required.
- **A folder only offers texts.** Ode looks in that of the source and in the stores for a file with this hash, whatever it is
  called. A text with another hash is not taken, so it cannot change what Bob's line means.

Bob does not copy her contract, so he cannot get it wrong. A call to her is checked like any other: that
`x + 50` is in the range that she allows, that her stack fits into his, that his contract names what her code
needs of the processor, and that her trace shows nothing that his may not.

## 3. From Bob to Carol

```sh
ode pack bob.ode --out bob.o                        # CONDITIONAL, REQUIRES em5gufx4…
ode audit bob.o --requires answer.acc               # Carol's audit: succeeds if that is all he requires
ode link bob.o answer.o --out both.o                # when Alice has delivered: shown
ode audit both.o                                    # one ordinary object, which requires nothing
```

Bob's object names her contract by an undefined symbol, `accord_` and the 52 characters of the ID. It has nothing else
of hers. (`./ode-verify`, the small verifier that is written in Ode, defined such objects before `ode pack` could make
them, and accepts these.)

`ode link` takes the objects apart, puts them together as `ode pack` would have, and writes the result only if it
passes a full audit. So nobody relies on how it was put together. It searches for no proof, and refuses contracts that
rely on each other.

## 4. What a verdict means

`odeverify` reads the text of each contract itself, Alice's as well as Bob's. Then it answers
`requires accord_em5gufx4…` where it used to say `shown`. Four theorems say what that is worth. They need only
Lean's three standard axioms, and their statements are protected in `proof-core/test_sound.py`.

- **`verifyAssuming_sound`**: in every program in which the functions are where they are named, and each
  function that is assumed to keep a contract keeps it, Bob's function keeps his, in result and in trace.
- **`add_up`**: verdicts that were given one by one add up. Take objects without read-only data, each of which relies
  only on contracts of those before it. In every program that has them all, each keeps its contract, and nothing is
  assumed any more.
- **`verifyProgram_sound`** says the first of a whole program, which reads its input and writes its output, and
  **`program_adds_up`** the second. Carol can buy the program from Bob, and the functions that it calls from Alice.

The first answers "can Bob go first?", and `add_up` "do two audits say something about the whole?". None of them
needs a word about who made the objects. `ode-verify2` does the same in Rust, where tests have to do the work of the
theorems.

**Definitions.** A contract can define functions of its own (`spec fn`), which are called `f0`, `f1`, and so on in every
contract. So Bob's `f0` and Alice's may mean different things, or one thing may be `f0` in his and `f3` in hers. The front
end proposes which are the same. The verifiers check it: a pair has to say the same word for word, apart from the names of
what it binds. Lean proves that her contract then keeps its meaning (`SoundAssumed.lean`).

## 5. What it costs, and what it takes away

Lines added and removed against `main`, without tests and documents. Two thirds of the growth is proofs:

| Part | Added | Removed | Net |
|---|---:|---:|---:|
| Front end, in Python | 596 | 492 | +104 |
| `odeverify` | 248 | 121 | +127 |
| `ode-verify2` | 196 | 91 | +105 |
| Lean proofs | 769 | 83 | +686 |
| **All** | 1,809 | 787 | +1,022 |

Three older ways of doing something similar are gone:

- **Compiled libraries imported by a source.** `use lib = "<contract's digest>"` could find a proved object in
  a store and build it in. Only tests used it. `ode link` does this now, after the fact.
- **`--runner` of both verifiers.** Bob's program for `examples/b3stdin` was verified in a mode of its own,
  with declarations in place of the contracts' texts. Programs and functions now rely on contracts in one way. The
  old theorem asked for one verdict on all that the program calls. `program_adds_up` takes them one by one.
- **Copies of contracts in statements**, which came with those declarations.

## 6. A real case

`test_blake3` takes the BLAKE3 of `examples/b3stdin` apart. Bob writes the hash of up to 1,024 bytes, with its
loop over blocks and its recursion, and buys the compression function by its contract. His 95 instructions
for x86-64 are proved in 0.4 seconds before that function exists. Hers has 469. `ode link` makes one object
of both in 0.3 seconds. The result is run, and gives the right hashes.

## 7. Limits

- The call uses the C convention: at most 6 arguments in registers on x86-64, and 8 on AArch64.
- If her stack grows with an argument, Bob has to declare his own.
- `add_up` and `program_adds_up` speak of objects without read-only data. No function that is written in Ode has any.
- `./ode-verify` takes callers of one other function, not of two. `odeverify` and `ode-verify2` have no such limit.
- That a symbol's name is the hash of a text is checked by the Python front end, as for every contract today.

## 8. How it was tested

- `lang/test_call_by_contract.py`: callers with one contract, two, and calls from a private helper; bounds,
  bytes, words, facts and trace policies of hers that use her definitions; for both machines and both
  verifiers, before and after `ode link`. Two different functions by Alice serve one object by Bob.
- 2,004 changed texts of random definitions: each verifier takes exactly those that still say the same.
- 162 changes to the new lines of the Rust verifier, one at a time: 60 made by hand, such as a check that is
  gone, and 102 by a program that turns `==` into `!=`, 1 into 2, and so on. 18 do not compile. The tests
  notice 131 of the others. We read the remaining 13: they change a message, or nothing, or refuse more.
- These changes and the tests found a serious fault. With a statement written by hand,
  `ode-verify2` could be told that her function returns its second argument when her contract says the first.
  `odeverify` refused it, as its theorem says. Both now refuse a definition with two parameters of one name.
- The theorem about programs showed that `add_up` had said nothing of many real deliveries. `ode pack` calls the
  private functions of every object `h0`, `h1`, and so on, and no program has two different functions `h0`. The
  verifier now gives them names that no other object has, before it decides. `linked` proves that there is then a
  program with all of them.
- The circle that a reviewer described: two functions that jump to each other for ever, each conditional on
  the other. `ode link` refuses it.

## 9. What was considered, and the decision

How to write it:

- **`extern "C" fn answer = "answer.acc"`**, a path. This branch took one until the day it was accepted. But then the line
  accepts every contract that stands at that path and with which Bob's proof goes through. Whoever can write there chooses, and
  his caller would accept functions that he never meant to accept. A path brings the names of a file system, or of a package manager,
  into Bob's reliance set. The rule for this and every later case: what is meant to be one object that never changes is named by its
  secure hash. Modules follow it too: `use d = "HASH"` no longer takes a path either.
- **`use answer = "answer.acc"`**, the first version of this branch. It needs no grammar. But then the ending
  of a string decides whether `use` binds a namespace or a function. Five of the eight reviews objected.
- **`answer.call(x)`**, so that the alias stays a namespace. Two reviewers of the first round wanted it. All
  four of the second reject it: it invents a member that no file has, and Ode's other calls look different.
- **`assume fn answer = "ID"`**, from one reviewer. A new keyword, where `extern "C" fn` already says what this
  is: a function with the C convention, that others can write.
- **A declaration with clauses**, `extern "C" fn answer(…) ensures …`. Bob would write her contract a second
  time, and find out at the link that one clause differs.

How to do it:

- **Names for definitions made from what they say**, so that equal definitions have equal names in every
  contract and nothing needs comparing. That is an idea with a future. It would give every contract a new ID,
  and texts full of names with 52 letters. It deserves a proposal of its own.
- **Comparing her definitions with ours word for word**, and the names of what they bind too. We built it: 150
  lines fewer in the verifiers and their proof than what we have. It fails in `examples/b3stdin`. There Carol wrote the contract
  of the program, with names that people can read, and Alice's contracts have the canonical ones.
- **Her definitions kept apart**, each contract with its own, and none compared. Then Bob's `f0` and hers are two
  functions, even where they say the same. A proof would have to unfold both, and that fails as soon as one is
  recursive, as the hash of a message is.
- **Her definitions by reference**, `HASH.f0`, inside Bob's contract. His contract would no longer say by
  itself what it promises, and would tell his customers where he buys.
- **Her text inside his object.** Two places for one text, and Carol would read a contract that Bob delivered.
- **Verdicts on sets of objects**, `ode audit bob.o --with alice.o`. `ode link` answers the same question with
  no new kind of verdict, and its answer is about the actual composition.

**The decision:** adopt the rule of section 2, or leave the language alone. In that case the verifiers, the
theorems, `--requires` and `ode link` still stand by themselves, for objects whose callers were written in some
other way.

## Dual-Wirth Review

Each round had four reviews: two with the language report and the recent changes, and two with a fresh eye. All
eight accepted the core: call a contract, join by its hash, verify each object by itself.

**First round**, on a draft that nobody had built yet. What they objected to, and what became of it:

| Finding | Seen by | What was done |
|---|---:|---|
| Both verifiers would *search* for definitions that match | 4 | The front end proposes, the verifiers check. No search in a verifier |
| The compiler would count 0 bytes for her stack, and forget her `needs` | 4 | Both count. If her stack grows with an argument, Bob has to declare his |
| A bare digest does not say if it names a module or a contract | 4 | Now the word before it says so: `use` names a module, `extern "C" fn` a contract |
| Lean says nothing of the Rust verifier, so change its new lines one at a time | 4 | Done, and it found a fault (section 8) |
| The estimates of size were guesses, and left out part of the work | 4 | Section 5 has counts |
| Circles are left to Carol to notice (the fourth: they harm nobody who reads `CONDITIONAL`) | 3 | `ode link` refuses them, `add_up` asks for an order, and a test has the pair that one of them described |
| One name for two things, `answer(x)` and `answer.f0` | 3 | `answer` is the function and nothing else |
| A function that is assumed must not be there too, or have a proof | 3 | Both verifiers refuse it; tested with one that is there and proved |
| Give verdicts on sets of objects | 3 | `ode link` answers the same question, about the actual composition |
| Test a value that has to stay out of the trace, given to her `vartime` parameter | 3 | Refused at the call, with the reason |
| Contracts only in the root file (1), or in any module (2) | 3 | In any module. The object lists every contract that it relies on, whoever named it |
| `use` should always give a namespace: `answer.call(x)` | 2 | It does now, in another way: see the second round |
| The theorem should speak of the text, and not of its hash | 2 | It does |

**Second round**, on the branch as it worked then, with its code:

| Finding | Seen by | What was done |
|---|---:|---|
| Lean and Rust differ in small checks: names of the language's own functions, bounds of parts, records | 4 | Each has a test now, or both readers refuse such a text. Rust renames the bounds as well |
| "A linker may join the objects" needs its condition, or has to go | 4 | The report states it: no read-only data |
| A `use` should not bind a function. Declare it: `extern "C" fn answer = "answer.acc"` (2), `assume fn` (1) | 3 | The first of these |
| The comparison of definitions is the heaviest part of the verifiers. Remove it or make it smaller | 3 | We tried the smallest form, and it fails in a real case (section 9). It stays, with its proof |
| Test two that rely on a third; a call in a module's template; what is declared and not called | 3 | Tested |
| Definitions are matched in two places of the front end | 2 | One of them was not needed, and is gone |
| `ode link` should leave no file when its audit fails (1), and has no rule for read-only data (1) | 2 | It writes only what has passed. It audits the whole object, so that read-only data needs no rule |
| The Quickstart's table of verdicts has no `CONDITIONAL` | 2 | It has |
| A helper whose declared stack grows is passed on to its callers as a fixed number | 1 | Fixed. The caller is asked for its own `stack(…)` |
| Let the source give the contract's ID, and not only a path | 1 | It is the only way now |
| Another exit status than 0 for `CONDITIONAL` | 1 | No. `--requires` asks for just that answer, and without it the audit fails |
| `assume NAME f0=g …` can name a definition twice, or one that is not there | 1 | The line now gives one name for each of her definitions, in their order. Nothing else can be written |
| What does `return answer(x)` compile to? | 1 | To a jump, as with every other function |
