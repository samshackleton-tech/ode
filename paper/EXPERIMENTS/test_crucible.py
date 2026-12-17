#!/usr/bin/env python3
"""Offline unit tests for `paper/EXPERIMENTS/crucible.py`."""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import crucible


class CrucibleCliTests(unittest.TestCase):
    def test_01_hygiene_accepts_clean_and_rejects_banned_and_long_commit_lines(self):
        with tempfile.TemporaryDirectory() as td:
            clean = os.path.join(td, "clean.md")
            bad = os.path.join(td, "bad.md")
            long_msg = os.path.join(td, "long.msg")
            with open(clean, "w") as f:
                f.write("Bob verifies the native instructions directly with a small reliance set.\n")
            with open(bad, "w") as f:
                f.write("The checker relies on a secret key.\n")
            with open(long_msg, "w") as f:
                f.write("A" * 75 + "\n")
            self.assertEqual(crucible.cmd_hygiene([clean]), 0)
            self.assertEqual(crucible.cmd_hygiene([bad]), 1)
            self.assertEqual(crucible.cmd_hygiene([clean], commit_msg=long_msg), 1)

    def test_02_triage_detects_smells_uses_and_parity_mismatches(self):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td)
            (p / "cell1.json").write_text(json.dumps({
                "strict_pass": False,
                "cost_usd": 0.42,
                "rounds": [
                    {"round": 1, "failure_kind": "stack_budget_exceeded", "api_s": 10.0, "tool_s": 2.0,
                     "odeverify_ok": True, "verify2_ok": False},
                ],
            }), encoding="utf-8")
            (p / "cell1.r1.ode").write_text(
                'use cc = "24yyo5fjzzn5ysgcjqi657ngrneqwmksb7strghbztbeharly4qa"\nfn f() {}\n',
                encoding="utf-8",
            )
            (p / "cell1.r1.diag.txt").write_text(
                "cannot show: -44 >= 0\nhint: call/bl stack budget exhausted\n",
                encoding="utf-8",
            )
            # Local edits and final copies are not additional submissions.
            for name in ('cell1.w1.ode', 'cell1.ode', 'cell1.last.ode'):
                (p/name).write_bytes((p/'cell1.r1.ode').read_bytes())
            (p/'cell1.w1.diag.txt').write_bytes((p/'cell1.r1.diag.txt').read_bytes())
            (p/'cell2.json').write_text(json.dumps({'strict_pass': True, 'rounds': [
                {'round': 1, 'stage': 'passed', 'category': 'passed'}]}))
            s = crucible.triage_run(p)
            self.assertNotIn('passed', s['fail_kinds'])
            self.assertEqual(s['smell_hits']['false_stack_budget_hint'], ['cell1.r1.diag.txt'])
            self.assertEqual(s["use_hashes"]["24yyo5fjzzn5ysgcjqi657ngrneqwmksb7strghbztbeharly4qa"], 1)
            self.assertIn("false_stack_budget_hint", s["smell_hits"])
            self.assertEqual(len(s["parity_mismatches"]), 1)
            md = crucible.format_triage_markdown(s)
            self.assertIn("false_stack_budget_hint", md)
            self.assertIn("MISMATCH", md)

    def test_03_prereg_and_report_scaffold(self):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td)
            suite_p = p / "demo-suite.json"
            suite_p.write_text(json.dumps({
                "name": "demo-suite",
                "models": ["openai/gpt-6.2-sol"],
                "tasks": ["xxh64"],
                "targets": ["x86_64", "arm64"],
                "max_rounds": 8,
            }), encoding="utf-8")
            md = crucible.build_prereg_markdown(suite_p)
            self.assertIn("demo-suite", md)
            self.assertIn("docs/QUICKSTART.md", md)
            res_p = p / "results-demo-suite.json"
            res_p.write_text(json.dumps({
                "run_id": "demo-suite",
                "cells": [
                    {"task": "xxh64", "model": "openai/gpt-6.2-sol", "target": "x86_64",
                     "strict_pass": True, "verify2_ok": True, "native_status": "pass",
                     "rounds_used": 1, "total_cost_usd": 0.1, "total_api_s": 5.0, "total_tool_s": 1.0},
                ],
            }), encoding="utf-8")
            rep = crucible.build_report_scaffold("demo-suite", res_p)
            self.assertIn("## 1. Meta", rep)
            self.assertIn("## 2. Ode Toolchain Behavior", rep)
            self.assertIn("## 3. Ode Language Learnings", rep)

    def test_04_summary_per_task_dollars_api_tool_and_emoji(self):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td)
            r1 = p / "results-crucible1-demo.json"
            r1.write_text(json.dumps({
                "run_id": "crucible1-demo",
                "cells": [
                    {"task": "t1", "model": "openai/gpt-6.2-sol", "target": "x86_64", "arm": "exp_prompt",
                     "strict_pass": True, "rounds_used": 3, "total_cost_usd": 0.60, "total_api_s": 90.0, "total_tool_s": 30.0},
                    {"task": "t1", "model": "openai/gpt-6.2-sol", "target": "arm64", "arm": "exp_prompt",
                     "strict_pass": False, "rounds_used": 5, "total_cost_usd": 0.40, "total_api_s": 110.0, "total_tool_s": 10.0},
                    {"task": "t2", "model": "openai/gpt-6.2-sol", "target": "x86_64", "arm": "exp_prompt",
                     "strict_pass": True, "rounds_used": 1, "total_cost_usd": 0.20, "total_api_s": 20.0, "total_tool_s": 4.0},
                    {"task": "t2", "model": "openai/gpt-6.2-sol", "target": "arm64", "arm": "exp_prompt",
                     "strict_pass": True, "rounds_used": 2, "total_cost_usd": 0.20, "total_api_s": 24.0, "total_tool_s": 6.0},
                ],
            }), encoding="utf-8")
            md = crucible.build_summary_markdown(
                crucible_paths=[("Run 1", r1)],
                suite_specs=[("Demo Suite", [r1])],
            )
            # Per-task dollars (NOT per-round): total $1.40 / 4 tasks = $0.350/task
            self.assertIn("$0.350", md)
            # API wait + Tool time broken out: API (90+110+20+24)/4 = 61.0s, Tool (30+10+4+6)/4 = 12.5s, Total 73.5s
            self.assertIn("61.0 s", md)
            self.assertIn("12.5 s", md)
            self.assertIn("73.5 s", md)
            # Colored emoji + success percentage (3/4 = 75.0%)
            self.assertIn("🟩🟥", md)
            self.assertIn("🟩🟩", md)
            self.assertIn("3/4 (75.0%)", md)

    def test_05_proposal_dual_wirth_mode_and_code_slices(self):
        """`--mode proposal` builds 2 Delta + 2 Fresh Wirth jobs with proposal + cited code slices, keeping Fresh diff-free."""
        # A source archive need not have .git. Use two real trees so that
        # the test can see a difference even in an exported source tree.
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = pathlib.Path(temp.name)
        prop = HERE.parent / "PROPOSALS" / "word-stores-to-byte-ensures.md"
        core = 'proof-core/Core.lean'
        for name in (core, 'docs/QUICKSTART.md', 'paper/ode.typ'):
            (root/name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(crucible.ROOT/name, root/name)
        use_fixture = patch.object(crucible, 'ROOT', root)
        use_fixture.start()
        self.addCleanup(use_fixture.stop)

        def git(*args):
            return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()

        git('init', '-q')
        empty = git('write-tree')
        git('add', '--', core)
        current = git('write-tree')
        with (root/'paper/ode.typ').open() as source:
            report = source.read()
        with (root/core).open() as source:
            lines = source.read().splitlines()
        line, = [i for i,s in enumerate(lines,1) if s.startswith('def storeByteMode ')]
        excerpt = f'{core}:{line}-{line+45}'
        marker = 'delta-only fixture'
        with (root/core).open('a') as out:
            out.write(f'\n-- {marker}\n')
        git('add', '--', core)
        revs = git('write-tree') + '..' + current
        shutil.copyfile(HERE.parents[1]/core, root/core)
        jobs = crucible._build_audit_jobs(revs, mode='proposal', proposal=prop, code_slices=[excerpt])
        # A proposal can name an excerpt, not a prefix cut off mid-proof.
        with self.assertRaisesRegex(ValueError, 'diff'):
            crucible._build_audit_jobs(empty+'..'+current, mode='proposal', proposal=prop, code_slices=[excerpt])
        with self.assertRaisesRegex(ValueError, 'proposal text'):
            crucible._build_audit_jobs(revs, mode='proposal', proposal=root/'paper/ode.typ', code_slices=[excerpt])
        self.assertEqual(len(jobs), 4)
        tags = {t for t, _, _, _ in jobs}
        self.assertEqual(tags, {
            "wirth_prop_delta_sonnet55", "wirth_prop_delta_gpt62sol",
            "wirth_prop_fresh_sonnet55", "wirth_prop_fresh_gpt62sol",
        })
        for tag, _model, _sys_p, usr_p in jobs:
            self.assertIn(prop.name, usr_p)
            self.assertIn(excerpt, usr_p)
            # The proposal itself quotes an older version of this definition.
            # Check the numbered source, including the last requested line.
            expected = '\n'.join(f'{i}: {lines[i-1]}' for i in range(line, line+46))
            self.assertIn('def storeByteMode', expected)
            self.assertIn(expected, usr_p.split('## Live Code Excerpts')[1])
            if "delta" in tag:
                self.assertIn("## Recent Git Diff", usr_p)
                self.assertIn(marker, usr_p)
            else:
                self.assertNotIn("## Recent Git Diff", usr_p)
                self.assertNotIn(marker, usr_p)
                self.assertIn("## Current `paper/ode.typ`", usr_p)
                self.assertIn(report, usr_p)
        # Path-escape guard on --code (real file outside ROOT must raise ValueError, not be read!)
        with tempfile.NamedTemporaryFile("w", delete=False) as tf:
            tf.write("outside private line\n")
            ext_path = tf.name
        try:
            rel_ext = os.path.relpath(ext_path, crucible.ROOT)
            with self.assertRaises(ValueError):
                crucible._load_code_slices([f"{rel_ext}:1-1"])
        finally:
            os.unlink(ext_path)
        # Missing proposal rejected cleanly
        with self.assertRaises(ValueError):
            crucible._build_audit_jobs(revs, mode="proposal", proposal=None)
        for limits in ('0-1', '3-1', f'1-{len(lines)+1}'):
            with self.subTest(limits=limits), self.assertRaisesRegex(ValueError, 'range'):
                crucible._load_code_slices([core+':'+limits])
        with self.assertRaisesRegex(ValueError, 'code excerpts'):
            crucible._build_audit_jobs(revs, mode='proposal', proposal=prop,
                                       code_slices=[f'{core}:1-{len(lines)}'])
        # Existing Step 2 whole-language --mode wirth Arm 2B remains proposal-free
        w_jobs = crucible._build_audit_jobs(revs, mode="wirth", proposal=prop)
        self.assertTrue(all(report in u for _, _, _, u in w_jobs))
        cold_jobs = [u for t, _, _, u in w_jobs if "2b_cold" in t]
        self.assertEqual(len(cold_jobs), 2)
        for u in cold_jobs:
            self.assertNotIn(prop.name, u)
            self.assertNotIn(marker, u)

    def test_prereg_auto_embeds_exact_baseline_counts(self):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td)
            base_res = p / "results-base.json"
            base_res.write_text(json.dumps({
                "run_id": "base",
                "strict_passes": 1, "verify2_passes": 1, "native_passes": 1,
                "total_rounds": 3, "total_cost_usd": 0.25,
                "cells": [
                    {"task": "t1", "model": "m", "target": "x86_64", "strict_pass": True, "verify2_ok": True, "native_status": "pass"},
                    {"task": "t2", "model": "m", "target": "x86_64", "strict_pass": False, "verify2_ok": False, "native_status": "fail"},
                ],
            }), encoding="utf-8")
            suite_p = p / "next.json"
            suite_p.write_text(json.dumps({
                "name": "next",
                "baseline": str(base_res),
                "models": ["m"], "tasks": ["t1", "t2"], "targets": ["x86_64"],
            }), encoding="utf-8")
            md = crucible.build_prereg_markdown(suite_p)
            self.assertIn("results-base.json", md)
            self.assertIn("strict=`1/2`", md)
            self.assertIn("verify2=`1/2`", md)
            self.assertIn("native=`1/2`", md)


if __name__ == "__main__":
    unittest.main()
