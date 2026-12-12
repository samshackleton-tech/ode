# Stop asking about absent ranges

Base `3ecaa77`. Offline follow-up to the [search view](results-search-view.md), not a live cOder trial. The eight larger runs contained 812 requests with `t each` as the last item of the prefix. All 812 stopped on those guesses. This tells us where to look; it does not show that the rule is dispensable.

## Hypothesis

`Core.lean` reads the `each` proof tag only in `symEnsureRangeEquiv`, reached via `symEnsure` on a written range. A function with no such obligation in its own contract cannot use this step. Decline to propose it there. Keep proof splits, comparisons, budgets, verifier rules and pointwise proofs on functions with eligible outputs. Do not decide by function names or an instruction pattern.

## Test

- Rebuild the original three references and the recovered X25519 implementation on both targets with proof cache off and `--show-search --json`. Compare the count of prefixes ending at `t each`, total queries and arithmetic charges against the base. Predict that at least half the 812 probes disappear. Require the same object bytes, certificate bytes, expected contract matches and both verifiers. If some other proof choices or work counts change, account for them. No timing prediction.
- Keep the six small `adjust`, `either`, `changed` controls separate. In the automatic `changed` failure expect no `t each`, the same comparison diagnostic and still no proof. Do not count fewer queries on a failed proof as a success.
- Positive controls: exercise the pointwise structured-output cases in `lang/test_ode2.py` test 15. Establish that an actual `t each` survives in an accepted proof, and try disabling it as a causal mutation. Remove the new restriction separately on a scalar function. If the restriction interferes with any valid control, investigate before landing.
- The commit also registers two fresh bug reviews of the search report and budget repair. No new proof instructions or language decisions.
