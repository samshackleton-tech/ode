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
        with tempfile.TemporaryDirectory() as td:
            exp_dir = Path(td)
            for slug, model in (("gpt-6.2-sol", "openai/gpt-6.2-sol"), ("qwen4-max", "qwen/qwen4-max")):
                (exp_dir / f"{slug}.json").write_text(json.dumps({
                    "model": model,
                    "warmup_tasks": ["all_zero", "xxh64"],
                    "field_notes": "Use Ode 2.0 `spec fn`, `invariant`, and `frame(x86_64)`.\n" * 40,
                    "verified_examples": [
                        {"task": "all_zero", "target": "x86_64", "code": "fn all_zero() -> u64 { return 1 }\n" * 60},
                    ],
                }), encoding="utf-8")
            task = {"id": "new_task", "entry_fn": "new_fn", "spec_file": "std/xxh64.ode", "spec_basename": "xxh64.ode"}
            packs = run_suite.load_experience_packs(exp_dir, ["openai/gpt-6.2-sol", "qwen/qwen4-max"], [task])
            for m, info in packs.items():
                self.assertIn("field_notes.md", info["files"], m)
                self.assertGreaterEqual(len(info["files"]), 2, f"{m}: expected field_notes + verified examples")
                self.assertIn("LOAD field_notes.md", info["self_load_section"])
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

        self.assertEqual(
            run_suite.parse_experience_load_requests(
                "Before writing `fn solve`, I need the notes.\nLOAD field_notes.md\n",
                "solve",
            ),
            ["field_notes.md"],
        )

    def test_code_always_takes_precedence_over_note_commands(self):
        for source in ('fn solve', 'extern "C" fn solve', 'inline fn helper', 'spec fn partial',
                       'extern "C" fn solve(x: u64) {}', 'inline fn helper(x: u64) {}',
                       '```ode\nextern "C" fn solve\n(\n', '```ode\nstruct Pair { x: u64, }'):
            self.assertEqual(run_suite.parse_experience_load_requests(
                'LOAD field_notes.md\n' + source, 'solve'), [])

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

    def test_04_transient_stream_error_detection_and_effort_by_model(self):
        self.assertTrue(run_suite._is_transient_stream_error(
            {"message": "The server had an error while processing your request. Sorry about that!"}
        ))
        self.assertTrue(run_suite._is_transient_stream_error({"code": 503, "message": "upstream"}))
        self.assertTrue(run_suite._is_transient_stream_error({"code": 429, "message": "rate limit"}))
        self.assertFalse(run_suite._is_transient_stream_error({"code": 400, "message": "invalid parameter"}))
        self.assertEqual(
            run_suite._resolve_effort_for_model("qwen/qwen4-max", "medium", {"qwen/qwen4-max": "low"}),
            "low",
        )
        self.assertEqual(
            run_suite._resolve_effort_for_model("openai/gpt-6.2-sol", "medium", {"qwen/qwen4-max": "low"}),
            "medium",
        )


if __name__ == "__main__":
    unittest.main()
