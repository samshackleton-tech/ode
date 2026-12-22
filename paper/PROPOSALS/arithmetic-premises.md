# How should an arithmetic proof name its premises?

Status: accepted, choice 2 with the row spelling rule below. Experimental base `bb14724`.

## Problem

Bob wants two independent verifiers to answer the same question about the same certificate. Today they can disagree on which facts it cites. The proof of a dead branch in `either` starts like this on x86-64:

```text
p 17 0
s 0 1 1 1 1
q
```

The producer means to add `v8 ≥ 0` and `-1 - v8 ≥ 0`, deriving `-1 ≥ 0`. The first line uses positions in the verifier's whole context. Lean puts branch facts first; Rust puts them last. Both of the following explicit premises are already in each verifier's context. With them the same addition works in both:

```text
r 0 0 0 0 0 0 0 0 0 1
r -1 0 0 0 0 0 0 0 0 -1
s 0 1 1 1 1
q
```

The `s` indices are different in kind: they name rows in this local derivation, whose order the certificate itself supplies. A coefficient column likewise names a symbolic value, not a place in the collection of facts. Neither is at issue. Agreement on variable numbering and availability of facts still matters.

## Evidence and scope

At `4e81fba6`, run `proof_choice.py` and its separate `--positional` diagnostic as in [the case experiment](../EXPERIMENTS/results-proof-choice.md). Changing just one refutation at a time leads to 17 disagreements in 21 variants on x86-64 and 18 in 21 on AArch64. The first ordinary entailment fails even when the preceding dead branch cites explicit rows. Matching just one insertion site will not solve this.

Here are byte counts for full certificates from the same directed producer, using the ordinary setting and then its experimental `ODE_INDEX_PROOF=1` setting. For the second run use the same frozen statements and `direct` call as in `positional`, but emit the whole result of `certificate` instead of substituting one block. Both verifiers accept the explicit forms. Lean accepts all six positional forms and Rust rejects all six. These smaller files are not substitutes for dual verification.

| Fixture | x86-64 explicit / positional | AArch64 explicit / positional |
|---|---:|---:|
| adjust | 820 / 384 | 578 / 369 |
| either | 1572 / 808 | 1494 / 797 |
| changed | 2204 / 914 | 2192 / 874 |

At the base revision the Ode tree tracks no `.proof` files. None of the eight BLAKE3-Servil `.proof` files at `e20c31d` or the two [saved X25519 proofs](../EXPERIMENTS/replay-pilot-c335-ode2-x25519-unlock.md) use `p`. This is an inventory of file contents, not a claim that the older BLAKE3 objects satisfy today's contract format. We cannot inventory all outside users. Production proof generation already emits `r` unless explicitly asked for indices. No speed conclusion follows from these byte counts.

## Choices

1. **Specify and implement an order.** Preserve `p` certificates by specifying the full Lean order as part of every transition, including entry, joins, calls, return splits, speculative cases and branch facts. Rust would need to reproduce it independently. Specify missing indices, duplicate facts and mixed records too. This retains compact certificates but makes many changes in bookkeeping visible at the file boundary. Sorting now would assign different meanings to old indices.
2. **Use only explicit premises.** Make one refutation `r+ s* q` over records. Each `r` must be present in the actual premises, including the local extra rows for this obligation. Keep local `s` indices, the existing arithmetic rule, and all machine, contract and trace rules. A premise that is itself a contradiction can require zero steps. No item, section change or end of file may interrupt a refutation. Reject `p` as a certificate record even if empty or followed by valid rows. No reinterpretation, proof regeneration during audit, or special cases for stored artifacts. Existing positional proofs must be produced again by their authors from the original inputs and checked against the intended object and contract. This is a compatibility break, not a transparent conversion.
3. **Keep a compact external encoding.** A separate author tool could expand positions using the original context to write explicit rows. Bob would verify the result, not the positional file. Does this solve a demonstrated need large enough to warrant a second tool? Consider ordinary file compression for transport before adding a dictionary or another accepted proof form.

## Boundary cases that any solution must address

There is a separate disagreement even without `p`. In the directed `changed` certificate the first arithmetic block contains three rows and two steps. Exchange the third `r` with the first `s`, keeping the order within each group. Lean collects the two groups independently and accepts; Rust rejects a row after a step. On both targets Lean also accepts inserting `p 999999` before the first `r`, or appending a bare `p` at the end of the file. Rust rejects both. In the all-index case `pick` drops missing indices while Rust fails the lookup. These are acceptance differences, not demonstrations of false mathematical conclusions.

For choice 2, enforce the same grammar at both file readers and the interactive reader. Remove `Item.proof` with index starts, `pick`, its two verification paths, the parallel Rust variant and the producer switch. Adjust soundness proofs without changing their statements. Keep the `p` line of the **specification request protocol**: it reports candidate pairs of calls, not arithmetic evidence. Keep arithmetic step references and machine register numbering. Inventory tests, minimization, session prefix handling, caches and experimental scripts. Retire the historical positional producer from the live experiment driver; preserve reproduction instructions pinned to the base revision rather than keeping a second format alive. No changes to `.ode`, `.ocl`, object bytes or contract IDs.

## Acceptance and review questions

- Preserve all six ordinary certificates byte for byte, both X25519 replays and both targets' reference controls. Exercise ordinary entailment and dead branches, one-row contradictions, duplicate premises, a missing premise, a false arithmetic step, split cases, adjacent refutations and section boundaries. Check malformed inputs at the reader as well as in the full audit. Never count a crash as rejection.
- Require causal mutations for both readers, including the row-after-step gap. Preserve the eleven soundness statements and standard axioms. Record verifier size and verification work on fixed certificates; separate parsing and verification costs from discovery. No timing claim without the benchmark protocol.
- Is there a way to preserve the useful compactness without coupling independent implementations? Does deleting positions lose a valid derivation rather than an encoding? Identify any other protocol, artifact, test or proof dependency at risk. Is the grammar change sufficiently narrow? Which obligations should remain outside Bob's verifier?

## Dual-Wirth Review

At `6ad30bf`, GPT-6.2 Sol and Claude Sonnet 5.5 each reviewed the proposal twice, once with the recent experiment diff and once from the proposal, code excerpts and manuals alone. All four recommended choice 2, with no second tool. Ordering the whole context would couple independent implementations. A converter would need the original context at each use, not just a file full of indices. Compression for transport belongs outside verification.

**What survives deletion?** For any successful positional derivation in its original context, take the rows actually selected there, in order and including duplicates. Emit those `r` rows and the same `s` steps. Premise membership holds by construction and the local derivation is identical. This is a mathematical argument about the rule, not a promise that an old file can be converted without replay. In particular, Lean's `pick` can omit indices. Bob must still check every explicit premise and step, including the final contradiction.

**What the reviews caught.** Fact membership must mean the same thing on both sides. Appending a zero coefficient to the first `r` of `changed` on each ISA reproduced the opposite direction of disagreement: Lean rejected the altered proof and Rust accepted it. Lean compares coefficient lists; Rust omits zero terms. Both rejected a fabricated `r -1` and an incomplete final `r 0` group. Neither a ban on `p` nor ordering the records fixes coefficient spelling by itself.

**Recommended refinement.** Require no trailing zero coefficient on an `r` record; a constant row has no coefficients. Test this before conversion to sparse form. Keep internal and leading zeros, repeated premises, and zero-step contradictions. Confirm the verifiers actually supply the same rows, including after branch tightening. Inventory the separate `k` and `clear` paths before making any broader claim. Do not silently revise other record types. In Rust replace prefix and suffix with one slice of extra facts and exercise the production membership test directly. In Lean use a single arithmetic item; keep the eleven theorem statements verbatim. Test the spec advice `p` round trip, partial input, stale cached proofs, the last row of a zero-step contradiction and the first step of each adjacent refutation. Preserve the ordinary proof bytes, not just the verdicts.

**Decision.** Use explicit premises only. Reject positional certificates and trailing zero coefficients on `r` records. Require a complete refutation in each interactive batch as well as at file boundaries. Historical reproduction of the positional experiment uses `bb14724`. No verification speed comparison was made: the smaller positional files in the table do not pass both verifiers.
