#!/usr/bin/env pypy3
"""Bucket-6 feedback tests: spec-constant refuter probes, head+tail lane trace,
early-return and missing-spec-link loop diagnostics."""
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for _d in (str(HERE), str(ROOT / "proof-core"), str(ROOT / "core"), str(ROOT / "kcheck")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import ode_tool
import refute_conc


class TestBucket6Feedback(unittest.TestCase):
    def test_01_spec_byte_constants_and_probe_cases(self):
        spec_text = (
            "def oid_ok(buf, i, end, at_start) {\n"
            "    if at_start == 1 && buf[i] == 128 then 0\n"
            "    else if buf[i] >= 128 then oid_ok(buf, i + 1, end, 0)\n"
            "    else 1\n"
            "}\n"
        )
        consts = refute_conc._spec_byte_constants(spec_text)
        self.assertIn(128, consts)
        contract = {
            "args": (("buf", "n bytes"), ("n", "number")),
            "leaves": (),
            "asks": ((("bin", ">=", ("name", "n"), ("num", 0)), ("bin", "<=", ("name", "n"), ("num", 8))),),
        }
        cases, kinds = refute_conc._make_cases(contract, n_cases=16, byte_consts=consts)
        self.assertIsNotNone(cases)
        bufs = [c["buf"] for c in cases]
        self.assertTrue(
            any(len(b) >= 3 and b[1] == 128 and b[2] < 128 for b in bufs),
            f"no spec-constant probe like [0, 128, 1] in {bufs}",
        )

    def test_02_lane_trace_shows_head_and_tail(self):
        events = [f"  line {i} event" for i in range(100)]
        out = refute_conc._lane_events_output(events, "f", "x86_64", max_events=48)
        self.assertIn("line 0 event", out[1])
        self.assertIn("line 99 event", out[-1])
        self.assertTrue(any("middle" in ln for ln in out))

    def test_03_early_return_and_missing_spec_link_notes(self):
        info = {"hl_meta": {"loops": [{
            "kind": "while", "line": 10, "end_line": 20,
            "maintains": ["t <= ns"], "decreases": "ns - t", "head_lbl": "@while_1",
        }]}}
        row = {"line": 15, "asm": "ret", "hl_src": "return 4294967296"}
        contract = {"returns": "spec.verify_sub(rows, steps, t)"}
        notes = ode_tool._obligation_site_notes(
            "need compare", "x86_64", info, row, {"kind": "compare", "goals": [], "raw_goals": []},
            contract=contract,
        )
        joined = "\n".join(notes)
        self.assertIn("specification may step onward", joined)
        self.assertIn("no specification equation", joined)


if __name__ == "__main__":
    unittest.main()
