# Two bits separate two promises

On both x86-64 and AArch64 we built two libraries for Bob's
[frozen caller](results-session-caller.md). Each complete object is
2,320 bytes long. Compare all 18,560 bits, including headers, padding
and evidence. **Exactly two differ.**

Both meet Carol's order: take three bytes and give their bitwise XOR.
Only one implements the agreement Bob needs for a running checksum.

## How to be right on every triple and wrong on every pair

[Mask](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_mask.ode) and [Drift](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/session_drift.ode) use the same
encoding. To store a checksum, XOR it with 90. To read it, XOR it with
90 again. Their only operational difference is the last constant `k`
in the feed:

    start(a)     = a XOR 90
    feed(s, b)   = (s XOR b) XOR k
    readout(s)   = s XOR 90

**Mask** uses zero. **Drift** uses one. We kept the final XOR even for
zero so the two instruction sequences would differ only in an operand.

After a single feed the reply is `a XOR b XOR k`. After two feeds the
two copies of `k` cancel. The application always feeds twice. Testing
it on more triples could never distinguish the promises.

One bit differs in the feed instruction sequence. One differs in the
corresponding mathematical definition in `.ode.proof`. The 185 bytes
of proof records, including every deduction, are identical. So are the
caller, the exported jump, the external contract and its identifier.
The identifier names the promise about **three** bytes. If Bob needs
the running agreement, he must ask for it too.

## What Carol sees

The [reader and its soundness proof](results-answer-receipt.md) were
published before we wrote either supplier. We checked all 22 files in
each reader installation against that earlier run. The reader gets a
target, the ID Carol chose and one object. Neither supplier received
Bob's instructions or proof. The assembler got five objects.

These are the results on both targets. The first two columns give the
constant in the instructions and the constant in the definition. The
application column requires both ordinary verifiers. Only after that
audit can the reader ask about the whole agreement.

| Code | Definition | Application | Running checksum |
|---:|---:|---|---|
| 0 | 0 | shown | shown |
| 0 | 1 | no proof found at feed | not asked |
| 1 | 0 | no proof found at feed | not asked |
| 1 | 1 | shown | refused with a proof |

In the last row the additional expression gives one. The
[theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/ExtraAnswer.lean) rules out **every** common interpretation
of storage that would meet the running agreement. The three-byte
application remains correct. In the middle rows a failed replay alone
makes no claim about the instructions' behavior.

## Why two bits are necessary here

Could Carol get a different completed answer without changing the
code? Perhaps the same machine instructions can support two different
mathematical accounts of their operations.

Consider one triple. Use the model to get one execution of the caller.
Write down the actual storage values:

    start(a) → x     feed(x, b) → y     feed(y, c) → z     readout(z) → r

If the operations meet both accounts, the **same execution** witnesses
both. Each account must explain all four calls, with exactly the same
`x`, `y` and `z`. We need no assumption that the machine has only one
possible execution. And this logical record adds nothing to the trace
of instruction and memory addresses.

Now keep only the steps on which the two mathematical accounts agree.
There is still a complete conversation giving the right XOR on every
triple. By the [byte theorem](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/OneAnswer.lean), the steps we kept
already cover **every argument of every operation**. Since each
operation is deterministic where defined, there is no room for the
two accounts to disagree on any byte input. They may still have
different source text.

That is the [intersection argument](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CommonSteps.lean). Its
[machine version](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CommonWorld.lean) applies to the reports the reader
actually returns. Different completed answers require different programs
*and* different mathematical operations. For this fixed layout:

* Equal code bits give the same model programs, with symbols, positions,
  relocations and target held fixed.
* Equal definition bits give the same mathematics, with the other
  declarations held fixed.

The fields are disjoint. A different answer therefore costs at least
one bit in each. Mask and Drift attain this bound. The correspondence
between the fields and their decoded meanings is a premise of the
proof. This is not a distance bound for arbitrary ELF files, a change
of layout, or a comparison with a missing answer.

## Where the argument stops

Give storage just one extra value. Pick a first byte `f` and let
`start(f)` use that value. All feeds read it as `f` and produce an
ordinary byte. Two readouts can now disagree about the extra state.
One returns `f` and the other `f XOR 1`. Their complete conversations
on triples are identical: neither reads the extra state at the end
of a triple. Only one meets the law. [The proof](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/CommonSteps.lean)
works for every choice of `f`.

We [independently enumerated](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/common_steps.py) deterministic partial
tables for a one-bit checksum. With two storage states the four tables
that pass the triples have four different conversation records. With
three storage states, 792 such tables have only 180 different records.
There are 13,608 pairs of distinct tables with the same record. Of
those, 24 differ on whether the running law holds. Not one of the
13,608 pairs differs on the extra two-zero answer.

These counts are for bits. The claim for 257 states above is a
separate proof about bytes.

## Evidence and limits

We [predicted the two bits](prereg-two-bits.md) before writing either
supplier. Both hosts produced identical objects. We compared the actual
reader inputs and tried the changes singly in both directions. No
supplied machine code ran. The claims about executions are in the model,
subject to the [same limits](results-answer-receipt.md) on applying it
to object bytes.

One additional control found a disagreement outside this comparison.
On a shorter proof, Rust inferred a transfer of equality for which
Lean required an explicit deduction. The dual audit stopped. This is
a blocker for agreement of the two readers on proof records, not an
example of the application computing a wrong answer. We kept both
verifiers fixed throughout the experiment. None of the results above
uses the shorter proof or a single-verifier verdict.

## Reproduction

With the tools from the [receipt study](results-answer-receipt.md#reproduction)
and the original [caller objects](results-session-caller.md#reproduction)
in `callers`, run the [controlled pair](https://github.com/samshackleton-tech/ode/blob/4e81fba673ae49d1d0df91141efe0d987a7b0c45/paper/EXPERIMENTS/two_bits.py) from the repository
root. Use a fresh output directory.

```sh
ODE_PROOF_CACHE=0 python3 -B paper/EXPERIMENTS/two_bits.py callers pairs
```

To check the lower bound and repeat the bit calculation:

```sh
set -e
(
  cd proof-core
  x=../paper/EXPERIMENTS
  lake -d "$x/receipt" build
  for m in AnswerLimits CommonSteps CommonWorld; do
    lake -d "$x/receipt" env lean -R "$x" \
      -o "$x/receipt/.lake/build/lib/lean/$m.olean" "$x/$m.lean"
  done
)
python3 -B paper/EXPERIMENTS/common_steps.py
```
