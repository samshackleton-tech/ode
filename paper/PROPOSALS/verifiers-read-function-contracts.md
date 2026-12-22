# Proposal: Each Verifier Reads the Contract of a Function Itself

*Status: implemented (December 2026).* Section 6 says what differs from the plan.

## 1. Motivation

Carol chooses a contract as text. When she audits an executable, each verifier reads that text itself.
When she audits a function, neither does. Python turns the text into lines, and both verifiers are
given the same lines:

```
contract (mut a0: [2]u32) {                        arg a0 inout 8
    ensures a0 == [old(a0)[0] +% old(a0)[1],       align a0 4
                   old(a0)[1]]                -->  hidden a0
    stack(0)                                       ensuresw a0 (call bytes_of (list (bin + ...
}                                                  stack 0
```

About 1,750 lines of Python do this (the functions of `lang/ode2_ocl.py`, `lang/ode2_type.py` and
`proof-core/statement.py` that turn a contract and its definitions into lines). A second verifier does
not help Carol there: a mistake in the lines reaches both. This has happened. Until `84b19c36`, both
verifiers could say `shown` of a program that returns zero, under a contract for the upper half of a
sum (`contract-meaning.md`).

There is a second reason. Python translates Carol's definitions together with the helper contracts that
Alice delivers. A helper's contract can decide in which form one of Carol's definitions is held. Since
`84b19c36` a form never changes a value, so this does no harm today. It is still one more thing for
Carol to rely on, and it comes from the producer.

The aim, in one sentence: Alice's evidence may decide whether an audit succeeds, but never what a
successful audit says.

## 2. Design

### 2.1 Only the delivered contract has to be read

A delivered object holds one exported function and perhaps local helpers. Carol chose the contract of
the exported function. Alice chose those of the helpers, and nobody relies on them: whatever the lines
of a helper say is proved of its code, and its callers use those same lines. If they say something odd,
the proof of the exported function fails or does not need them. So each verifier reads one contract
from its text, and the lines of helpers stay as they are.

### 2.2 One way to verify a function

```
odeverify   --function TABLE CHOSEN.acc NAME STATEMENT PROOF
ode-verify2 --function TABLE CHOSEN.acc NAME STATEMENT PROOF
```

`ode check`, `ode pack` and `ode audit` all end with this command, so none of them can say `shown`
where another refuses. The verifiers' present form for functions goes. The verifier refuses unless:

- exactly one function of `STATEMENT` is called `NAME`, it is the last one, and it has instructions;
- that function has no contract line at all, not even one that repeats a default;
- every other function has instructions: no contract is assumed;
- the machine of every function is that of `TABLE`;
- the definitions of `CHOSEN.acc` and all of its clauses use only its own definitions and the
  language's, and `STATEMENT` defines none of those names again.

The contract and the forms of its definitions are settled from `CHOSEN.acc` alone, before a line of
`STATEMENT` or `PROOF` is read. Nothing in either can change them.

### 2.3 One reader of contracts in each verifier

`ExecRead.lean` and `exec_read.rs` read definitions, expressions and `executable { ... }` today. They
learn `contract (...) { ... }`, and share everything else. The table counts, for the 750 published
function contracts, how many need each kind of line.

| Kind of line | Contracts | From |
|---|---:|---|
| `stack`; `stacklin`; `stackbits` | 750; 28; 2 | `stack(...)` |
| `arg` of a number; `below`; `atleast` | 692; 563; 44 | `x: u32`, `x: u64 in lo..hi` |
| `arg` of bytes, by length; of a fixed number | 382; 158 | `a: []u8`, `a: [N]u8` |
| `arg` that is written: `out`; `inout`; read words: `fixed` | 203; 185; 21 | `out a: [N]T`, `mut a: [N]T`, `a: [N]u32` |
| `returns`; `retbelow`; `retfrom` | 374; 335; 1 | `ensures result == E`, `-> u64 in lo..hi` |
| `ensures`; `ensuresw` | 307; 81 | `ensures a == E` |
| `linpre`; `disjoint`; `align` | 298; 245; 140 | `requires` |
| `hidden`; `traceexpr` | 121; 0 | parameters without `vartime`; `reveal` |
| `needs`; `fndecreases`; `outbelow` | 72; 30; 9 | `needs`, `decreases`, bounds of fields |

A slice `a: []u8` takes two registers, its address and its length; that is part of what the reader has
to know. Anything it does not know is refused by name. A caller's duty that is lost only makes the claim
harder to prove. A promise that is lost makes it weaker, so the tests watch promises most.

### 2.4 What is proved

All checks of 2.2 are one function without input or output, `verifyFunctionBytes`. The new theorem says
that if it accepts, the function called `NAME` meets (`Meets`) the contract that was read from the bytes
of `CHOSEN.acc`, and the theorem about traces holds for the same contract. The statements of the
existing theorems do not change. The theorem covers the Lean verifier, not the one in Rust.

### 2.5 What Carol still relies on

- One verifier: its reader and its core. Nobody has proved that a reader understands the text as the
  Language Report does. `lang/test_meaning.py` compares both with `lang/meaning.py`, and with each other.
  They were written by one team from one set of rules, so they can share a misunderstanding.
- The Python that takes sections, symbols and instructions from the object, checks that the text in the
  object is the text she chose (or has the ID she chose), and says which symbol is the exported one.
- The instruction table, and her own reading: types, definedness and termination of the definitions.

The translation in Python remains for the prover, for helpers, for tests and for counterexamples. A
mistake in it can then cost a proof, but it cannot make a wrong one pass.

## 3. Alternatives

1. **Keep the translation and test it.** Both verifiers would still be given the same lines, so a
   mistake that the tests miss reaches both.
2. **Let the verifiers compare instead of read:** they would make the lines from the text and refuse if
   Python's differ. That is the same reader and one more way to fail.
3. **Prove the Python translation correct.** That needs a model of Python, and helps no other producer.
4. **Let the verifiers read the contracts of helpers too.** It adds `calling { ... }` with its registers
   to both readers and gives Carol nothing (2.1).

## 4. Size

Two functions build the lines of a contract today, 273 lines in `ode2_ocl.py` and 390 in
`statement.py`. My estimate is 300 to 450 lines for each reader. `Core.lean` does not grow. For someone
who runs one verifier, about 1,750 lines of Python leave what she relies on and at most 450 come in. For
someone who runs both, the gain is that no translation is common to them any more.

## 5. Tests

1. **The two readers:** for the 750 published contracts and for random ones, both make the same
   contract, field by field, or both refuse. Random ones include contracts to refuse.
2. **Meaning:** both are held against `meaning.py`. **Forms:** against Python, because existing proofs
   follow the forms it chose. A difference of form may cost a proof and nothing else.
3. **A contract is Carol's alone:** 100 different sets of helpers leave what is read from her text the
   same. A clause that names something only the statement defines is refused.
4. **Refusals:** a contract line on the exported function; another name, none, or two; a function
   without instructions; a table for the other machine; a definition of one of her names.
5. **The mistake of `84b19c36`:** with the old translation put back, the program that returns zero gets a
   proof for the wrong lines. Both verifiers refuse it through `ode audit`. With the export's
   translation in Python switched off, a right program still passes.
6. **Each kind of promise** in the table, dropped or weakened in one reader, makes a test fail.
7. **Existing proofs** of the published objects are accepted as they are. The time of an audit is
   measured before and after.

## 6. What was built

- **Readers:** `proof-core/FnRead.lean` (525 lines) and `proof-core/verify2-rs/src/fn_read.rs` (822 lines), on top of
  the readers of definitions and expressions that were there. `Core.lean` did not grow for it.
  That is more than the 300 to 450 lines estimated above. About 1,750 lines of Python leave what Carol relies on.
- **Theorem:** `verifyFunctionBytes_sound` in `SoundFn.lean`. It is stronger than planned: the contract means what its
  own definitions say, whatever definitions the statement adds for helpers.
- **The old form of the command stays for authors.** `ode check` may ask about a private helper, which has no chosen
  text and may use registers of its own. `ode pack` ends with an audit, and `ode audit` always uses `--function`.
- **Agreement:** for 1,238 contracts (623 from the repository, 615 more that the tests make) and 4,000 random ones,
  both readers and the translation for the prover come to the same lines. One contract was refused by both readers and
  accepted by Python: `-> u8 in 0..300`. The comparison found five mistakes or needless limits in Python, now fixed:
  a returned number, or a promise of bytes, beside an array of words was refused; `reveal a[1]` of an array of words
  meant a byte; `&&` in `{x: T | P}` was refused; a constant in a linear condition stopped it; and a rule about words
  that its comment described never took effect (the comment is gone).
- **Two refusals are new:** in a promise, a `mut` array without `old(...)` (Python takes it for what the array held), and
  anything about what an `out` array held.

## Dual-Wirth Review

Four reviewers with no history read the draft ($0.86: `openai/gpt-6.2-sol` and
`anthropic/claude-sonnet-5.5`, each once with the recent changes and once without). All four recommend
the idea and that only the delivered contract be read. What changed:

1. **Which function is the exported one (4 of 4).** The draft went by its place in the list. The command
   now names it. Its lines may hold no contract, no contract may be assumed, and the machine comes from
   the table.
2. **Nothing of Alice's in Carol's contract (4 of 4).** The draft checked only that names do not clash.
   Now every clause must stand on her text alone, and it is settled before anything of Alice's is read.
3. **One way (3 of 4).** The draft kept the old form of the verifiers for the prover. It goes, and there
   is one reader in each verifier, not a second one beside that for executables.
4. **The number of lines (3 of 4).** The draft gave the sizes of two whole files. It now counts the
   functions that do the work.
5. **What the table leaves out (4 of 4).** `reveal` is in the language and in no published contract; it
   is now in the table. Four kinds of line that the verifiers know (`lanes`, `valarray`, `needsif`, `mbelow`)
   could no longer be written in the language at all. They have left in a change of their own, with
   `valspec`.
6. **What judges the readers (3 of 4).** The draft took Python as the judge. Now `meaning.py` judges the
   meaning and Python only the forms. The readers are compared with each other directly.
7. **The second copy of the text (1 of 4).** The verifier needs only the text that was chosen. The
   comparison with the copy in the object stays where it is, in `ode audit`.
8. **Bytes written out (4 of 4, two ways).** The draft also dropped the rule that an array of wider
   elements given to a definition stands for its bytes. No published contract uses it. It is a change of
   the language and leaves this proposal.
