# Can a reader tell which bytes each verifier receives?

Read the draft report and the changed passages of the two guides for the [record delivery study](prereg-record-delivery.md). Look for any confusion between helper source, raw records and proof items, or between a test of the readers and a theorem about the verifier. Check the layout of the audit example and the table of outcomes.

Use [cold_edit.py](../cold_edit.py) at `22479a58cb2ba987f9ec48d058146ee2b126ff46`. Run one fresh reading per PDF with `anthropic/claude-sonnet-5.5`, medium effort, at most 16,000 tokens per reply. Pair the rendered PNG pages at 100 dpi with their text. Supply neither source nor conversation. No cOder trial.

The dry run fixes these SHA-256 digests in reading order:

- Language Report, 16 pages: `fd42c3e83e8461829010a6f6111b6fbe58203deb8fcbc0f344b707965d30e53a`.
- Excerpts from the [auditor’s guide](../../docs/ACCORD-FOR-AUDITORS.md) and [proof guide](../../proof-core/README.md), two pages: `34332737d2d678cd5a9c6827f23127ee0a451c2c5d74c13ffced5928460269e5`.
- Both `build_review_plan` jobs as one compact JSON list: `1f7d2d0f1e9cce8b926d8d1f9c63104f48267f7dbe4b91a0458c4a108ef7425b`.
- Resource limits: `536b62d08175e6166de5486cdc4311c277346b1940dabf2b683c2b340b4c9381`.
