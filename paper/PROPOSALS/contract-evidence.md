# One contract vocabulary, two uses of evidence?

Status: tested design hypothesis. No language change. See the [experiment and counterexamples](../EXPERIMENTS/results-contract-evidence.md).

## Problem

A cOder is designing a computation, its instructions and its proof. Can a cOder write the mathematical part of the argument once and use it in more than one implementation? Can the same idea let a reader extract a mathematical fact from an existing machine proof? We want the compiler to lower explicit decisions, and the prover to carry out predictable deductions. Neither should silently manufacture a missing implementation or premise.

Consider two bodies for this current Ode function:

```ode
extern "C" fn limb(x: u64<0..2251799813685248>, c: u64<0..8>) -> u64<0..2251799813685381>
    ensures result == x + c * 19
    stack(0)
{
    return x + c * 19
}
```

The other body returns `x + c + (c << 1) + (c << 4)`. The arithmetic insight is independent of the body: put `B = 2^51`; add `x ≤ B-1` to 19 times `c ≤ 7`. The result is `x+19c ≤ B+132`. The exact expression is part of the contract: `x+11c` also satisfies the upper bound, but fails the equality.

## Alternatives to try to falsify

**A. One ID, one satisfaction flag.** Allow either a purely mathematical proof or an audited implementation to mark a contract fulfilled. A caller can use any fulfilled contract. This is the smallest-looking model. A serious objection is that a valid bound does not put a value in a register. A mathematical proof of a function's value says nothing about a particular store or trace. A machine theorem, conversely, may have no admissible entry. Is there any useful fragment in which this collapse is safe?

**B. One vocabulary, two explicit judgments.** A contract has premises and guarantees. For pure scalar expressions the mathematical judgment is that given the value premises, a specified expression denotes a value satisfying the promised facts. A use on a value in hand must establish that it is the specified value. Existence alone is insufficient. A machine judgment binds the entire contract to actual instructions, entry state, effects, termination, trace requirements and resources. A code call requires executable evidence; a deduction consumes no machine register, instructions, stack, trace events or permissions. Evidence can accumulate without editing a declaration. A mathematical result alone never changes a program's capabilities.

The two judgments are not symmetric. Given `Meets`, an exact scalar return and a bound, one can obtain a bounded mathematical result for a loaded, admissible entry. An export over all mathematical inputs would need to prove representation for every input in the advertised domain. Dropping machine premises is not projection. In particular, `Meets` is not the separate two-run trace theorem. Do not infer the existence of a callable object from a logical witness, even a constructive one.

Keep the existing contract ID for all machine obligations. A deduction must identify its actual proposition and all premises. It cannot be looked up by the procedure's spelling, a bare expression, or a digest of an implementation with a different domain. If separate theorem objects ever become useful, how would we bind statements, substitutions, dependencies and acyclicity without a second module system? Do not add a theorem store for this test.

**C. Share only derivations.** Make a proof piece an author-side procedure for producing ordinary verification steps from actual arguments and local facts. For the example above, place columns `x,c` at the current entry-register indices, emit the premise rows and the negated goal, and replay the same two arithmetic steps at each site. The verifier checks every step every time. Bob relies on no new rule for the conclusion. There is no new syntax, identifier, evidence flag or rewrite rule. This is not a theorem checked once and imported. It may cost certificate space. Can it provide most of the value of B while preserving the distinction between a recipe and a statement?

## Evidence and limits

The accompanying Lean file proves the scalar projection, supplies countermodels, and emits the arithmetic steps of the bound. The driver compiles two bodies on two ISAs, writes complete proofs without a search, and compares against automatic controls. The alternative proofs for each body produce byte-identical objects. The two different bodies on a target use equal code sizes and instruction counts, but one needs 10 arithmetic steps and the other 14 in this experiment. No measurement of optimality or speed follows. The obligation schedule was supplied by hand and depends on the instruction sequence. Text-to-semantics binding remains a separate reliance of the reader. No theorem has been imported by a production verifier.

## Questions for review

1. Attack the conclusion. Are the claimed distinctions real? Which controls fail to distinguish two options? What does the experiment not test?
2. How much can a cOder express by using existing mechanisms? Prefer deleting a concept to adding a flag. What is the next smallest discriminating test, including a case where explicit proof design might beat automatic search?
3. What would a cOder need to see about a finished proof, separately from a search trace? Consider placing assembly and actual proof obligations side by side. Do not report a heuristic explanation as a verifier fact.
4. Preserve both ISA targets, exact contracts, both verifiers and the existing soundness statements. Identify any new reliance for Bob and any obligations that cannot be discharged by the current rules. No production changes to grammar, semantics or verifier size are authorized here.

## Dual-Wirth Review

Two reviewers (GPT-6.2 Sol and Claude Sonnet 5.5) each read the draft twice in separate contexts: once with the recent diff and once with only the draft, code and manuals. All four reviews rejected A, retained B's distinction in meaning, and favored testing C as a tool for the cOder before introducing syntax or verifier rules.

- **Agreement.** A result relation does not supply code. Conversely, a machine proof implies a scalar result at a represented entry, not on an arbitrary mathematical domain. `Value.unique` connects an existing value to that result. Output guarantees conditional on `preVals` and two-run trace obligations are outside this projection. No reviewer found a reason to give a proof recipe authority to add an assumption.
- **Difference in emphasis.** The reviews ranged from recommending a single generator of ordinary rows to recommending just one more experiment before even committing to such a tool. None supported a theorem registry now. The fresh reviews emphasized deriving the correspondence between variables and columns from the actual obligation rather than guessing it from an ABI. The delta reviews emphasized replaying proof steps in order: some goals close directly and consume no certificate item. An inspection tool must distinguish replay observations from search guesses.
- **What was not established.** Our example needed a schedule supplied by hand. Its automatic control also succeeded. Reuse here is of a derivation, not of a theorem verified just once. Agreement on these fixtures does not prove Lean and Rust equivalent. Rust supplies extra rows on one side or the other of its fact list; both callers currently use only one side. Test both ordinary entailment and dead branches before relying on a broader generator.
- **Acceptance test for a next experiment.** Freeze code, contract and ordinary search budgets. Compare a particular cOder decision with the automatic attempt. Derive the relevant columns from replay; try an incorrect mapping, a changed premise, repeated use and a missing proof. Compare bytes, step counts and proof discovery separately. If there is no gain, do not promote the mechanism. Both verifiers must still check the same ordinary proof after removing the author tool.

This investigation adds zero grammar productions and zero lines to `Core.lean`. The verifier still checks every use. The only production fix concerned the packaging API's choice of certificate, not an inference rule. The next test asks what the cOder should say while leaving Bob's reliance set for `shown` alone.
