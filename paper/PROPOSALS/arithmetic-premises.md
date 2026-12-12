# How should an arithmetic proof name its premises?

Status: review draft. Base `bb14724`. No change to a production tool.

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

Run `proof_choice.py` and its separate `--positional` diagnostic as in [the case experiment](../EXPERIMENTS/results-proof-choice.md). Changing just one refutation at a time leads to 17 disagreements in 21 variants on x86-64 and 18 in 21 on AArch64. The first ordinary entailment fails even when the preceding dead branch cites explicit rows. Matching just one insertion site will not solve this.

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
