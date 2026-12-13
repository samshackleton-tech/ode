# Can a reader tell what goes into a library?

Read the draft Language Report and Quickstart for the one-file delivery
rule. A release library carries its contract in `.ode.ocl` and its
complete proof in `.ode.proof`. Look for confusion between the library,
the records the engines receive, the contract the recipient chooses and
the final linked program. Check the figures and the audit examples.

Use [cold_edit.py](../cold_edit.py) at `0884f5f57a2f54774d08e5c0908fec53bd05e016`.
Run one fresh paired reading per PDF with `anthropic/claude-sonnet-5.5`,
medium effort and at most 16,000 tokens per reply. Pair each rendered
PNG page at 100 dpi with its text. No source or conversation accompanies
the pages. No cOder trial.

The dry run fixes these SHA-256 digests in reading order:

- Language Report, 16 pages: `cf0233d833cb454f0ef4dfdefceda62e9c5c0f7a9a6c02fc6cfff0260a4b2793`.
- Quickstart, five pages: `2e3e55193d81a2a4662802e08196c5a78151d71262ff8b01af23e488ed0ea700`.
- Both `build_review_plan` jobs as a compact JSON list with sorted keys: `a5c63b8102b77836d22f4348bc258f56f46977172b9a7efef929eeda1c3b742d`.
- Resource limits: `1b703fc1050093c903c904ee7b665bfc54f24283e78830fc988a1ea417545672`.
