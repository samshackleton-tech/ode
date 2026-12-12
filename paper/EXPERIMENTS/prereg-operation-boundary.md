# Who chooses where to stop expanding?

Base `600f7da`. The [hand argument](results-ladder-continuation.md) for AArch64 X25519 tells the producer which result wrappers to open, when to keep an intermediate value and which numbered result to use. The choice of a mathematical operation seems much more important than any of these numbers. But do we even have to name the operations?

This is an offline experiment about one part of proof design. No new language construct, production search policy, verifier rule, live trial or task migration. The [typing issue](../PROPOSALS/spec-formal-carriers.md) remains separate. The commit also registers two independent bug reviews of the preceding experiments.

## Inputs held fixed

Use the exact shared AArch64 statement, contract `bprjuvl3lxzuqtvenldipgttwryihhwyq7njebabag36ppinmspq`, object `7r3i5shpa2t2o2ozmkgmryhwwqydxbssene3c2n4xhg3szb7xglq` and 196-line start of the previous continuation. Keep all declarations including marks. Keep the existing case and induction scaffold: follow the branches, identify the current state, advance by one, expose the successor. Test the remaining 11 cases of eight equalities each, including the idle interval. The case and word numbers used by the scaffold must not be inputs to the new helper policy.

Replace **only** the two fixture schedules `prepare` and `match_results`. Do not read the reference continuation to choose moves. The input to the policy is the actual reply, definitions, permitted names and prior decisions of this attempt. No special cases for a numbered call, phase, word, helper name, function digest or symbol prefix. The experiment does not yet remove the numbers from the induction scaffold, return, inversion or export.

## Competitors

1. **Named boundary.** Let the cOder give just these names from the imported module: `spec.cswap_w`, `spec.fe_add_w`, `spec.fe_sub_w`, `spec.fe_mul_w`, `spec.fe_a24_w`. Resolve each through the actual glossary. Open a held helper result to expose the named operation; keep that operation intact. Keep intermediate helper results when necessary and expose their operations too.
2. **No names.** Treat the first direct call returned by a held wrapper as the boundary. Same producer otherwise. This is a serious competitor, not a negative control. If the same argument works, prefer the version with less for the cOder to say on these inputs.

The producer may preview local expansions using ordinary sessions, including trying to hold a result to see which definition it exposes. It may test actual candidate equalities with the ordinary rules, use local arithmetic and stop on ambiguity. Charge every request, including previews and failed matches. A possible candidate in the advice is not evidence that its arguments agree. Do not search the space of different induction steps. Set a limit of 8,192 requests per attempt, including the final ladder return. Count each control separately.

## Predictions and tests

Predict a complete result with the named boundary. Expect the name-free version to tie on simple swaps but to need help in phase 7, where one product depends on several intermediate operations. Count how many choices and attempts were needed; compare with the previous directed ladder's 2,083 requests. Do not compare different starting points as if they measured the same work. Report any failures and refinements, even if a later procedure works.

- Remove the swap and, separately, the scale operation from the named set. Test an absent name. Distinguish a real necessity from a preference of the producer.
- Perturb a call table with a legitimate extra opening. Require evidence that an old choice of number breaks or changes meaning, not merely that one line moved. Check that the policy still finds the mathematical operation.
- Replay complete ladder proofs through `h16` with both verifiers. For a program claim, reuse the fixed remaining functions only after producing the ladder argument, check the resulting full certificate on the same object and expected ID with both verifiers, and try a wrong selection. Record certificate changes and keep verification, discovery and hardware measurements distinct. No speed or general productivity claim.
