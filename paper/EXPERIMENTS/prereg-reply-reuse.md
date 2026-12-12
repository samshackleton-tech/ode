# Can a repeated question cost a proof?

Base `91cea00`. In the [small producer comparison](results-smaller-producer.md) the ordinary prover requested the same split prefix twice, six times. The session could repeat its answer locally. The prover still charged the request and the facts. Test a correction independently of *which* questions to ask, *where* to divide and *when* to allow divisions.

## Treatment

When a successful probe hands the **same prefix** directly to its continuation, pass its answer along too. Use the existing `_solve_from` or the loop’s `next_rep`. Inspect division, pointwise output, wrapping, supplied facts, congruence and inner definition continuations separately. Do not install a cache, infer sameness from a common last line, reuse across different prefixes or change the charges for requests actually made. Do not alter a verifier, adviser, search order, arithmetic method, depth limit or budget. Exclude delayed alternatives, restarts and trimming from this change.

Measure the existing producer first. Separate requests within a session from new sessions. Record the paths with actual repeated probes and compare full prefixes and replies. Require a discriminating test for each path changed, including the two pointwise output controls from [the range study](results-each-probes.md). Restore each changed handoff separately and require a corresponding loss. Account for remaining repetitions rather than claiming a general elimination.

## Predictions and controls

* Use the [eighteen frozen small inputs](prereg-smaller-producer.md). At ordinary limits keep the four automatic proofs, the other fourteen failures at the same selected questions and all original object bytes. Predict 27 instead of 28 discovery requests for `adjust` and 60 instead of 62 for `either`, per architecture. At `ODE_PROVE_MAX_ASKS` of 27 and 60 respectively predict that the original producer stops and the new one completes. Test one fewer, the original threshold and the intervening count too. Require the same proof at the new threshold and a real stop at one fewer. Count quick and full attempts and distinguish trimming after success.
* Compare the eight [larger controls](results-each-probes.md), including the earlier recovered X25519 source (SHA-256 `b81456994e6a1b463b0222d4c8109f26f3510530f0f56fcf9d6a5d9e27d9fbb5`). These are the historical X25519 identities, not the separate corrected module. Require all successes, exact expected IDs, objects and certificates, and inspect changed histories at the level of functions and individual requests. Predict fewer requests but equal arithmetic charges. Keep differences and investigate, even if all files pass. Recheck the fourteen frozen object and proof pairs against manifest SHA-256 `976582e2aadfb17bbe28bc21b5ee41a70b09bb493078b6d2bfa2dfe0fd449623`.
* Use both ordinary verifiers on complete successes and turn off proof caching. Test actual selected diagnostics, `--show-search` totals, per-attempt charges and evidence with observation off. Keep the full regression suite. Require the ordinary reference preflight and matching hardware tests before landing a correction. No live model trial or speed claim.

The earlier producer experiments pin their source revisions. Keep those comparisons reproducible at those revisions. No experimental guidance policy is part of this correction.
