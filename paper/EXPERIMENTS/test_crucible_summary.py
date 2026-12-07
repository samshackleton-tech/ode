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
