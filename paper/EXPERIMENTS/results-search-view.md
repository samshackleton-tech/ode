# The last guess was not the question

The [proof view](results-proof-view.md) explains the evidence that survived. What did the prover try before it found that argument, or before it stopped? `ode pack --show-search` reports discovery during that invocation. The measurements and listing here are from `3ecaa77`. The [follow-up](results-each-probes.md) removed requests 5–7 from each pass of this example. The report is optional and is not part of the proof. Here is a reproducible example after building the tools. Use a new directory for `results`.

```sh
python3 paper/EXPERIMENTS/proof_choice.py results
f=results/changed/arm64/changed
ODE_PROOF_CACHE=0 python3 lang/ode_tool.py pack "$f.ode" --c-abi --target arm64 \
    --out "$f.search.o" --verifier both --show-search
```

Expect **no proof found** from that `pack` command. The [case experiment](results-proof-choice.md) supplies a directed proof for the same instructions in `changed.direct.o`. Here are the seven requests of the automatic quick pass:

```text
#1  0 items, start -> need entail: v0 + v1 >= 0; 24 units after
#2  1 item, arithmetic -> need entail: v0 + v1 <= 2^64 - 1; 29 units after
#3  2 items, arithmetic -> need spec: `f0(...) == <computed value>`
#4  3 items, t open 0 -> need compare: v0 - v1 versus 0; 1467 units after
#5  3 items, t each -> probe stopped: open, carry, or same is expected (while unfolding f0)
#6  2 items, t each -> probe stopped: a proof of arithmetic is expected
#7  1 item, t each -> probe stopped: a proof of arithmetic is expected
```

The prover opened the definition and reached the comparison on request 4. It then tried a different operation, `t each`, at three positions, backing up each time. The final reply describes why that last guess failed. **The useful question for the cOder is still the one at request 4.** The diagnostic selects that comparison at return, offset +12, not the final speculative reply. The full pass repeated the seven requests. Neither pass tried a return split.

For two independent input bits no single order holds throughout the domain. For example `(0,1)` and `(1,0)` require opposite strict orders. The missing ingredient here was a case distinction in the argument, not a branch in the computation. That explanation uses the mathematics of this program. The search report alone cannot establish that the facts are insufficient.

## Reading the numbers

A query submits a proposed proof prefix. Its item count is the depth of that prefix, not a cumulative count. The view gives the ending item and reply, including guesses later discarded. Discovery queries precede the first complete candidate accepted for trimming. Trimming asks whether the prover can remove items without losing the proof. A hit in the file-based proof cache requires a replay, but no discovery queries. Supplied evidence, cache hits and secondary probes on later functions are marked separately.

An arithmetic unit is a charge against the solver's deterministic work budget. A memoized answer costs its original charge. The interval after a reply ends at the next reply or the end of the session. Backtracking can occur in that interval: do not ascribe all its cost to the printed goal. Neither queries nor charges measure verification time. `--json` with `--show-search` includes every query, one reported goal when available, the charge after the reply, the separate fact-inspection counter and any search or trimming limit. On a proof failure it also gives the selected diagnostic. Repeated goal patterns can have different arguments.

The table separates discovery from trimming on each ISA. We counted session requests independently, compared candidate prefixes and replies, and checked the objects and successful certificates byte for byte with observation off and on.

| Program | Discovery | Trim | Arithmetic units, x86-64 / AArch64 | Result on both |
|---|---:|---:|---:|---|
| `adjust` | 33 | 2 | 309 / 309 | shown |
| `either` | 68 | 4 | 763 / 763 | shown |
| `changed` | 14 | 0 | 3084 / 3040 | no proof found |

The first two searches used splits. `changed` did not. More queries are not necessarily worse: the successful directed producer in the earlier experiment asked 29 questions per ISA.

## Three different search problems

We also reproduced the three [registered saved helper probes](prereg-search-view.md). The limit here is 256 requests to a single `solve([])` attempt, not the full budget of `pack`. Each original request sequence and saved answer or partial proof matched with the observer enabled. A completed helper is not a verified program.

| Helper | Target | Queries | Arithmetic units | Observation |
|---|---|---:|---:|---|
| `scaled` | AArch64 | 19 | 0 | Complete candidate; 14 requests for a held value. |
| `normalize` | x86-64 | 233 | 222173 | Complete candidate; 157 requests for a held value. |
| `runladder` | AArch64 | 256 | 7266 | Query limit; 232 specification requests with the pattern `start(...) == ladder(...)`. |

Replaying the deepest recorded `runladder` prefix reached offset +176 at the loop back-edge. The definition path was `ladder -> f23`. The largest charge, 2,950 units, came after a comparison at request 136. Yet the most frequent question was about how two definitions relate. Those observations point to different possible interventions. They do not establish which intervention will work.

## A measurement bug and a budget bug

The old query count for a successful function lost the quick pass if only the full pass succeeded. In the reference X25519 `mont_z2` on AArch64, 619 quick requests preceded 1,872 full requests. Reporting only the latter would omit the cost of the first attempt. The other error was in the opposite direction: a join retry could spend a tenth request after exhausting a nine-request allowance. We reproduced this on both targets with `zstd_pow2` and now stop each pass at nine. A limit during trimming retains the complete candidate.

We rebuilt the three references and the recovered X25519 implementation for each ISA. All eight original object and certificate pairs matched the [frozen set](prereg-proof-view.md), and both verifiers accepted each. The table gives totals across both ISAs, not a comparison of processor speeds.

| Function instances | Sessions | Discovery queries | Trim queries | Arithmetic units |
|---:|---:|---:|---:|---:|
| 258 | 403 | 71609 | 1244 | 308525176 |

For an example of why we show both measures, in the recovered AArch64 X25519 the most requests went to `product` (2,134), while the largest arithmetic charge went to `carry` (13,142,300). A single ranking would obscure one of them.

[Regression tests](../../lang/test_search_view.py) cover the cache, recovery after a quick stop, secondary diagnostics, a concrete counterexample before search, and charges after the final reply. No proof rule, search strategy, machine instruction or contract was added to obtain these results.
