#!/usr/bin/env python3
"""Offline unit tests for self-loadable experience files & Audit 37B harness fixes in run_suite.py."""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_suite


class SelfLoadExperienceTests(unittest.TestCase):
    def test_01_load_experience_packs_builds_files_and_index(self):
        v3 = HERE / "experience" / "v3"
        task = json.loads((HERE / "tasks" / "chacha20_poly1305.json").read_text(encoding="utf-8"))
        packs = run_suite.load_experience_packs(v3, ["openai/gpt-6.2-sol", "qwen/qwen4-max"], [task])
        for m, info in packs.items():
            self.assertIn("field_notes.md", info["files"], m)
            self.assertGreaterEqual(len(info["files"]), 2, f"{m}: expected field_notes + verified examples")
            self.assertIn("LOAD field_notes.md", info["self_load_section"])
            # Compact index should be far smaller than monolithic prompt dump
            self.assertLess(len(info["self_load_section"]), len(info["prompt_section"]) // 3)

    def test_02_parse_experience_load_requests(self):
        self.assertEqual(
            run_suite.parse_experience_load_requests(
                "Let me inspect my notes first.\nLOAD field_notes.md\n`LOAD examples/utf8_valid__x86_64.ode`\nLOAD field_notes.md\n",
                "aead_seal",
            ),
            ["field_notes.md", "examples/utf8_valid__x86_64.ode"],
        )
        # Replies that already contain `fn <entry_fn>` are treated as code submissions, not load turns
        self.assertEqual(
            run_suite.parse_experience_load_requests(
                "LOAD field_notes.md\n```ode\nfn aead_seal(x: u64) -> u64 { return x }\n```\n",
                "aead_seal",
            ),
            [],
        )

    def test_03_extract_ode_source_exact_entry_word_boundary_and_canonical_unroll(self):
        reply = (
            "```ode\nfn seal(x: u64) -> u64 { return x }\n```\n"
            "```ode\nfn seal_helper(x: u64) -> u64 { return x + 1 }\n```\n"
        )
        got = run_suite.extract_ode_source(reply, "seal")
        self.assertIn("fn seal(", got)
        self.assertNotIn("fn seal_helper(", got)
        self.assertIn("unroll k in 0..N", run_suite.SYSTEM_PROMPT)
        self.assertNotIn("for k in 0..N unroll", run_suite.SYSTEM_PROMPT)


if __name__ == "__main__":
    unittest.main()
