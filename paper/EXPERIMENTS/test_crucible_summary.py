#!/usr/bin/env python3
"""Causal tests for automated 2D Models x Tasks matrix in paper/EXPERIMENTS/crucible.py."""
import json
import pathlib
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import crucible


class TestCrucibleSummaryMatrix(unittest.TestCase):
    def _sample_crucible_files(self, td: pathlib.Path):
        c1 = td / "results-crucible1-demo.json"
        c1.write_text(json.dumps({
            "run_id": "crucible1-demo",
            "cells": [
                {"task": "chacha20_poly1305", "model": "openai/gpt-6.2-sol", "target": "x86_64", "arm": "exp_prompt",
                 "strict_pass": False, "total_cost_usd": 0.40, "total_api_s": 100.0, "total_tool_s": 20.0, "rounds_used": 5},
                {"task": "chacha20_poly1305", "model": "openai/gpt-6.2-sol", "target": "arm64", "arm": "exp_prompt",
                 "strict_pass": True, "total_cost_usd": 0.60, "total_api_s": 80.0, "total_tool_s": 10.0, "rounds_used": 2},
            ],
        }), encoding="utf-8")

        c2 = td / "results-crucible2-demo.json"
        c2.write_text(json.dumps({
            "run_id": "crucible2-demo",
            "cells": [
                {"task": "chacha20_poly1305", "model": "openai/gpt-6.2-astra", "target": "x86_64", "arm": "exp_prompt",
                 "strict_pass": True, "total_cost_usd": 1.20, "total_api_s": 150.0, "total_tool_s": 50.0, "rounds_used": 3},
                {"task": "chacha20_poly1305", "model": "openai/gpt-6.2-sol", "target": "x86_64", "arm": "exp_prompt",
                 "strict_pass": False, "total_cost_usd": 0.50, "total_api_s": 200.0, "total_tool_s": 40.0, "rounds_used": 5},
                {"task": "zstd_frame_decode", "model": "openai/gpt-6.2-astra", "target": "x86_64", "arm": "exp_prompt",
                 "strict_pass": False, "total_cost_usd": 1.40, "total_api_s": 120.0, "total_tool_s": 30.0, "rounds_used": 5},
                {"task": "zstd_frame_decode", "model": "openai/gpt-6.2-sol", "target": "x86_64", "arm": "exp_prompt",
                 "strict_pass": False, "total_cost_usd": 0.30, "total_api_s": 180.0, "total_tool_s": 15.0, "rounds_used": 5},
            ],
        }), encoding="utf-8")
        return c1, c2

    def test_1_crucible_2d_matrix_has_per_model_per_task_cells(self):
        with tempfile.TemporaryDirectory(prefix="t_cmat_") as td:
            c1, c2 = self._sample_crucible_files(pathlib.Path(td))
            md = crucible.build_summary_markdown(crucible_paths=[("C1", c1), ("C2", c2)])
            # Must emit a 2D (Crucible, Task) x Model matrix with per-cell $, api s, ode s (per task, not per round)
            self.assertIn("2D Matrix: Crucible × Task × Model", md)
            self.assertIn("| Crucible | Task | `gpt-6.2-astra` | `gpt-6.2-sol` | All models |", md)
            # C1 has sol only (mean of $0.40/$0.60 = $0.500, api 90.0s, ode 15.0s, marks: x86=fail, arm=pass -> 🟩🟥 or 🟥🟩)
            self.assertIn("| C1 | `chacha20_poly1305` | — |", md)
            self.assertIn("$0.500 · 90.0s api · 15.0s ode", md)
            # C2 splits chacha20_poly1305 and zstd_frame_decode into separate rows with distinct per-model metrics
            self.assertIn("| C2 | `chacha20_poly1305` | 🟩 ($1.200 · 150.0s api · 50.0s ode) | 🟥 ($0.500 · 200.0s api · 40.0s ode) |", md)
            self.assertIn("| C2 | `zstd_frame_decode` | 🟥 ($1.400 · 120.0s api · 30.0s ode) | 🟥 ($0.300 · 180.0s api · 15.0s ode) |", md)

    def test_2_suite_2d_matrix_has_per_model_per_task_cells(self):
        with tempfile.TemporaryDirectory(prefix="t_smat_") as td:
            _, c2 = self._sample_crucible_files(pathlib.Path(td))
            md = crucible.build_summary_markdown(suite_specs=[("Demo Suite", [c2])])
            self.assertIn("🟩⬜ ($1.200 · 150.0s api · 50.0s ode)", md)
            self.assertIn("🟥⬜ ($0.300 · 180.0s api · 15.0s ode)", md)

    def test_suite_marks_each_arm_and_wave_that_contributed_to_the_mean(self):
        def cell(target, arm, passed, cost):
            return dict(task='line_end', model='demo', target=target, arm=arm, strict_pass=passed,
                        total_cost_usd=cost, total_api_s=cost*10, total_tool_s=cost*2)
        base = [cell('arm64','forecast_w2',True,4), cell('x86_64','listing_w1',True,5),
                cell('x86_64','forecast_w2',False,2), cell('arm64','forecast_w1',False,3),
                cell('x86_64','forecast_w1',True,1)]
        # Replace one slot, not an entire target. Arm has no listing here.
        replacement = cell('x86_64','listing_w1',False,0)
        with tempfile.TemporaryDirectory() as td:
            first, second = (pathlib.Path(td)/p for p in ('base.json','overlay.json'))
            second.write_text(json.dumps({'cells':[replacement]}))
            for order in (base, base[::-1]):
                first.write_text(json.dumps({'cells':order}))
                md = crucible.build_summary_markdown(suite_specs=[('Waves',[first,second])])
                self.assertIn('🟩🟥🟥🟥🟩⬜ ($2.000 · 20.0s api · 4.0s ode)', md)
                self.assertIn('2/5 (40.0%)', md)
                self.assertIn('`forecast_w1`, `forecast_w2`, `listing_w1`', md)

    def test_legend_reports_the_stored_grade_not_a_new_native_verdict(self):
        # In older results a native test can fail after a recorded pass.
        row = dict(task='demo', model='one', target='arm64', arm='a',
                   strict_pass=True, verify2_pass=True, native_status='fail')
        with tempfile.TemporaryDirectory() as td:
            path = pathlib.Path(td)/'older.json'
            path.write_text(json.dumps({'cells':[row]}))
            md = crucible.build_summary_markdown(crucible_paths=[('A',path)], suite_specs=[('B',[path])])
            self.assertIn('**1/1**', md)
            self.assertIn('⬜🟩', md)
            self.assertNotIn('strict dual-verified + native pass', md)
            self.assertGreaterEqual(md.count('`strict_pass`'), 2)

    def test_3_discover_crucible_results_natural_order(self):
        with tempfile.TemporaryDirectory(prefix="t_disc_") as td:
            p = pathlib.Path(td)
            for n in (10, 2, 1, 7):
                (p / f"results-crucible{n}-foo-c{160+n}.json").write_text("{}", encoding="utf-8")
            got = crucible.discover_crucible_results(p)
            labels = [lbl for lbl, _ in got]
            self.assertEqual(labels, [
                "Crucible 1 (c161)",
                "Crucible 2 (c162)",
                "Crucible 7 (c167)",
                "Crucible 10 (c170)",
            ])


if __name__ == "__main__":
    unittest.main()
