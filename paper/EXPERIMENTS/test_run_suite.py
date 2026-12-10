#!/usr/bin/env pypy3
"""Unit tests for the automated pre-registered experiment harness (`run_suite.py`)."""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_suite


class TestRunSuite(unittest.TestCase):
    def test_01_quickstart_leakage_guard_refuses_ct_count_and_allows_unseen(self):
        with (HERE / "tasks" / "ct_count.json").open("r", encoding="utf-8") as f:
            ct_count = json.load(f)
        with self.assertRaises(SystemExit) as ctx:
            run_suite.check_quickstart_leakage([ct_count])
        self.assertIn("overlaps docs/QUICKSTART.md", str(ctx.exception))

        for tid in ("ebpf", "aes128_gcm", "verifier_x86_decode"):
            with (HERE / "tasks" / f"{tid}.json").open("r", encoding="utf-8") as f:
                task = json.load(f)
            run_suite.check_quickstart_leakage([task])

    def test_02_progressive_results_writes_in_progress_then_complete(self):
        orig_exp = run_suite.EXP_DIR
        try:
            with tempfile.TemporaryDirectory() as td:
                run_suite.EXP_DIR = Path(td)
                tasks = [{"id": "t1"}]
                models = ["m1"]
                targets = ["x86_64", "arm64"]
                c1 = {
                    "task": "t1", "model": "m1", "target": "x86_64", "strict_pass": True,
                    "rounds_to_pass": 1, "stopped_reason": None, "total_cost_usd": 0.1,
                    "verify2_pass": True, "native_status": "pass", "native_detail": "NATIVE_PASS 5/5",
                    "final_metrics": {"functions": 1, "instructions": 10, "code_bytes": 40},
                    "rounds": [{"category": "passed"}],
                }
                c2 = {
                    "task": "t1", "model": "m1", "target": "arm64", "strict_pass": False,
                    "rounds_to_pass": None, "stopped_reason": "consecutive_truncations_2",
                    "total_cost_usd": 0.2, "verify2_pass": None, "native_status": "not_run",
                    "native_detail": None, "final_metrics": {},
                    "rounds": [{"category": "output_token_limit"}, {"category": "output_token_limit"}],
                }
                jp, mp = run_suite.write_results("utest", "0" * 40, tasks, models, targets, [c1], None, expected_total=2)
                d1 = json.loads(jp.read_text(encoding="utf-8"))
                self.assertEqual(d1["status"], "in_progress")
                self.assertEqual(d1["completed_cells"], 1)
                self.assertEqual(d1["total_cells"], 2)
                self.assertIn("in progress: 1/2 cells finished", mp.read_text(encoding="utf-8"))

                jp, mp = run_suite.write_results("utest", "0" * 40, tasks, models, targets, [c1, c2], None, expected_total=2)
                d2 = json.loads(jp.read_text(encoding="utf-8"))
                self.assertEqual(d2["status"], "complete")
                self.assertEqual(d2["completed_cells"], 2)
                self.assertEqual(d2["cells"][0]["stopped_reason"], "consecutive_truncations_2")
                self.assertNotIn("in progress:", mp.read_text(encoding="utf-8"))
        finally:
            run_suite.EXP_DIR = orig_exp

    def test_03_parse_advise_excludes_callees_and_arm_baseline(self):
        adv = (
            "  loop 0: +0x10..+0x50 lines 10..20 — 12 ins, 48 B, 1 i-cache line(s), >= 3.0 cyc/iter (ports) | "
            "pipeline sim ~4.50 cyc/iter (ports:ALU0, 2 fused, across 4 load(s)/4 B, excludes 4 callee(s))\n"
            "      zen5    : ~ 4.50 cyc/iter [ports:ALU0]\n"
        )
        m = run_suite.parse_advise_metrics(adv, "x86_64")
        self.assertIsNone(m["cyc_per_b"])
        self.assertEqual(m["loops"][0]["excludes_callees"], 4)

        # Even if an older advise string printed a bogus `cyc/B` alongside `excludes 4 callee(s)`,
        # `parse_advise_metrics` refuses to report `cyc/B` for a callee-calling loop.
        adv_legacy = (
            "  loop 0: +0x10..+0x50 lines 10..20 — 12 ins, 48 B, 1 i-cache line(s), >= 3.0 cyc/iter (ports) | "
            "pipeline sim ~4.50 cyc/iter (ports:ALU0, 2 fused, 1.12 cyc/B across 4 load(s)/4 B, excludes 4 callee(s))\n"
            "      zen5    : ~ 4.50 cyc/iter, 1.12 cyc/B [ports:ALU0]\n"
        )
        m_leg = run_suite.parse_advise_metrics(adv_legacy, "x86_64")
        self.assertIsNone(m_leg["cyc_per_b"])

        adv_multi = (
            "  loop 0: +0x34..+0x74 lines 68..84 — 16 ins, 64 B, 1 i-cache line(s), >= 6.0 cyc/iter (critical_path) | "
            "pipeline sim ~3.50 cyc/iter (ports:I4, 6 fused, 3.50 cyc/B across 1 load(s)/1 B)\n"
            "  loop 1: +0x34..+0x188 lines 68..157 — 85 ins, 340 B, 4 i-cache line(s), >= 22.0 cyc/iter (branch_throughput) | "
            "pipeline sim ~22.00 cyc/iter (ports:I4, 22 fused, 1.00 cyc/B across 8 load(s)/22 B, excludes 4 callee(s)) "
            "[secondary back-edge to +0x34; slice spans multiple paths]\n"
        )
        m2 = run_suite.parse_advise_metrics(adv_multi, "arm64")
        self.assertEqual(m2["hot_loop"], 0)
        self.assertEqual(m2["load_bytes"], 1)
        self.assertAlmostEqual(m2["cyc_per_b"], 3.50)

        orig_exp = run_suite.EXP_DIR
        try:
            with tempfile.TemporaryDirectory() as td:
                run_suite.EXP_DIR = Path(td)
                base_cells = [
                    {"task": "t1", "model": "m1", "target": "x86_64", "arm": "blind", "strict_pass": True,
                     "rounds_to_pass": 1, "total_cost_usd": 0.5, "rounds_used": 2, "round_categories": ["passed", "passed"]},
                    {"task": "t1", "model": "m1", "target": "x86_64", "arm": "advised", "strict_pass": False,
                     "rounds_to_pass": None, "total_cost_usd": 0.8, "rounds_used": 4, "round_categories": ["other"] * 4},
                ]
                bp = Path(td) / "base.json"
                bp.write_text(json.dumps({"run_id": "v1", "cells": base_cells}), encoding="utf-8")
                cur_cells = [
                    {"task": "t1", "model": "m1", "target": "x86_64", "arm": "blind", "strict_pass": True,
                     "rounds_to_pass": 1, "total_cost_usd": 0.4, "verify2_pass": True, "native_status": "pass",
                     "native_detail": "NATIVE_PASS 1/1", "final_metrics": {}, "rounds": [{"category": "passed"}]},
                    {"task": "t1", "model": "m1", "target": "x86_64", "arm": "advised", "strict_pass": True,
                     "rounds_to_pass": 2, "total_cost_usd": 0.6, "verify2_pass": True, "native_status": "pass",
                     "native_detail": "NATIVE_PASS 1/1", "final_metrics": {}, "rounds": [{"category": "other"}, {"category": "passed"}]},
                ]
                _, mp = run_suite.write_results("v2", "0" * 40, [{"id": "t1"}], ["m1"], ["x86_64"], cur_cells, bp, expected_total=2)
                md = mp.read_text(encoding="utf-8")
                self.assertIn("| Strict passes | 1/2 | 2/2 | +1 |", md)
                self.assertIn("| `t1` | `m1` | `x86_64` | `advised` | FAIL ($0.80) | PASS (R2, $0.60) |", md)
        finally:
            run_suite.EXP_DIR = orig_exp

    def test_04_regression_presets_valid_and_no_quickstart_overlap(self):
        for preset_name, want_tasks, want_models in [
            ("regression-v1", 4, 9),
            ("regression-v1-efficient", 4, 6),
        ]:
            path, data = run_suite.load_preset(preset_name)
            self.assertTrue(path.exists())
            self.assertEqual(len(data["tasks"]), want_tasks)
            self.assertEqual(len(data["models"]), want_models)
            tasks = []
            for tid in data["tasks"]:
                tp = run_suite.TASKS_DIR / f"{tid}.json"
                self.assertTrue(tp.exists(), f"missing task {tid}")
                with tp.open("r", encoding="utf-8") as f:
                    t = json.load(f)
                self.assertTrue((run_suite.ROOT / t["spec_file"]).exists())
                self.assertTrue((run_suite.ROOT / t["reference_solution"]).exists())
                self.assertTrue((run_suite.ROOT / t["native_harness"]).exists())
                tasks.append(t)
            run_suite.check_quickstart_leakage(tasks)

        with self.assertRaises(SystemExit):
            run_suite.load_preset("does-not-exist-preset")

    def test_05_lpt_schedule_provider_sort_and_ref_cache(self):
        jobs = [
            ({"id": "ipv4_valid"}, "anthropic/claude-haiku-5.5", "x86_64", "advised"),
            ({"id": "chacha20_4way"}, "anthropic/claude-fable-5.2", "arm64", "advised"),
            ({"id": "der_valid"}, "openai/gpt-6.2-astra-pro", "x86_64", "advised"),
        ]
        ordered = run_suite.schedule_jobs_lpt(jobs)
        self.assertEqual(ordered[0][0]["id"], "chacha20_4way")
        self.assertEqual(ordered[0][1], "anthropic/claude-fable-5.2")
        self.assertEqual(ordered[-1][0]["id"], "ipv4_valid")
        # Cache key changes when task/target changes and stays deterministic across repeated calls
        with (run_suite.TASKS_DIR / "ipv4_valid.json").open("r", encoding="utf-8") as f:
            t_ip = json.load(f)
        k1 = run_suite._ref_cache_key(t_ip, "x86_64")
        k2 = run_suite._ref_cache_key(t_ip, "x86_64")
        k3 = run_suite._ref_cache_key(t_ip, "arm64")
        self.assertEqual(k1, k2)
        self.assertNotEqual(k1, k3)

    def test_06_opt_rounds_cap_and_non_loop_skip(self):
        """Post-pass opt rounds stop immediately when `cyc/B` is None, and failed opt rounds consume `opt_rounds`."""
        import threading, types
        with (run_suite.TASKS_DIR / "der_valid.json").open("r", encoding="utf-8") as f:
            task = json.load(f)

        orig_api = run_suite.call_openrouter
        orig_tool = run_suite.run_tool
        orig_adv = run_suite.run_static_advise
        orig_v2 = run_suite.run_verify2_on_bundle
        orig_nat = run_suite.run_native_test
        orig_exp = run_suite.expected_contract_id_for
        try:
            run_suite.expected_contract_id_for = lambda t, tgt: "a" * 52
            run_suite.run_verify2_on_bundle = lambda o, p, tgt: (True, "shown", 0.01)
            run_suite.run_native_test = lambda o, t, tgt, x, a=None: ("pass", "NATIVE_PASS")
            args = types.SimpleNamespace(
                run_id="t6", max_rounds=8, opt_rounds=2, max_usd=10.0, cell_timeout=0,
                temperature=0.2, max_tokens=2048, effort="medium", api_timeout=30,
                x86_exec_script=None, arm64_exec_script=None, provider_sort="throughput",
            )
            # Case A: non-loop task (`cpb is None`) stops immediately on R1 (0 wasted opt rounds!)
            calls = [0]
            def fake_api_a(*a, **kw):
                calls[0] += 1
                return "```ode\nfn der_valid() { return 0 }\n```", {"cost": 0.01}, 0.1
            def fake_tool_a(cmd, work, extra_env=None):
                if "pack" in cmd:
                    (work / "out.o").write_bytes(b"o")
                    (work / "out.proof").write_bytes(b"p")
                return 0, "VERDICT:           shown\nFUNCTIONS: 1\nINSTRUCTIONS: 10\nCODE_BYTES: 40\n", 0.01
            run_suite.call_openrouter = fake_api_a
            run_suite.run_tool = fake_tool_a
            run_suite.run_static_advise = lambda *a, **kw: ("fn der_valid: no loops\n", {"cyc_per_b": None})
            with tempfile.TemporaryDirectory() as td:
                c = run_suite.run_cell(
                    task, "m1", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2), arm="advised",
                )
            self.assertTrue(c["strict_pass"])
            self.assertEqual(len(c["rounds"]), 1)
            self.assertEqual(calls[0], 1)

            # Case B: loop task (`cpb = 1.50`) where R2 & R3 opt attempts FAIL stops after exactly 2 opt rounds (3 total!)
            calls[0] = 0
            def fake_tool_b(cmd, work, extra_env=None):
                if "pack" in cmd:
                    if calls[0] == 1:
                        (work / "out.o").write_bytes(b"o")
                        (work / "out.proof").write_bytes(b"p")
                        return 0, "VERDICT:           shown\nFUNCTIONS: 1\nINSTRUCTIONS: 10\nCODE_BYTES: 40\n", 0.01
                    return 1, "refused in opt attempt", 0.01
                return 0, "VERDICT:           shown\nFUNCTIONS: 1\nINSTRUCTIONS: 10\nCODE_BYTES: 40\n", 0.01
            run_suite.run_tool = fake_tool_b
            run_suite.run_static_advise = lambda *a, **kw: ("loop 0: 1.50 cyc/B\n", {"cyc_per_b": 1.5, "load_bytes": 1})
            with tempfile.TemporaryDirectory() as td:
                c = run_suite.run_cell(
                    task, "m1", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2), arm="advised",
                )
            self.assertTrue(c["strict_pass"])
            self.assertEqual(len(c["rounds"]), 3)
            self.assertEqual(calls[0], 3)
        finally:
            run_suite.call_openrouter = orig_api
            run_suite.run_tool = orig_tool
            run_suite.run_static_advise = orig_adv
            run_suite.run_verify2_on_bundle = orig_v2
            run_suite.run_native_test = orig_nat
            run_suite.expected_contract_id_for = orig_exp

    def test_07_ab_arm_env_and_advise_stack_spills(self):
        """ARM_ENV maps A/B arms to env flags; parse_advise_metrics extracts stack_bytes and spills."""
        self.assertEqual(run_suite.ARM_ENV["auto"], {"ODE_HL_NO_SPILL": "0"})
        self.assertEqual(run_suite.ARM_ENV["no_spill"], {"ODE_HL_NO_SPILL": "1"})
        self.assertEqual(run_suite.ARM_ENV["ode"], {})
        sample = (
            "High-Level Ode lowering (f, x86_64): stack 32 B, callee-saved: rbx, spills: 2\n"
            "  sim: pipeline sim ~128.0 cyc/call (bottleneck: vec, 0 fused)\n"
        )
        m = run_suite.parse_advise_metrics(sample, "x86_64", input_bytes_per_call=64)
        self.assertEqual(m["stack_bytes"], 32)
        self.assertEqual(m["spills"], 2)
        self.assertEqual(m["callee_saved_regs"], 1)
        self.assertEqual(m["stack_vars"], 0)
        self.assertAlmostEqual(m["cyc_per_b"], 2.0)

    def test_08_regalloc_arms_and_stack_vars(self):
        """Verify `legacy`/`ode_reg`/`ode` envs (with zero effort/TRY_HARDER knobs) and `stack var` + `callee-saved` parsing."""
        self.assertEqual(run_suite.ARM_ENV["legacy"]["ODE_HL_AUTO_KEEPS"], "0")
        self.assertEqual(run_suite.ARM_ENV["legacy"]["ODE_HL_RECLAIM_PARAMS"], "0")
        self.assertEqual(run_suite.ARM_ENV["legacy"]["ODE_HL_NO_SPILL"], "0")
        self.assertEqual(run_suite.ARM_ENV["ode_reg"]["ODE_HL_AUTO_KEEPS"], "1")
        self.assertEqual(run_suite.ARM_ENV["ode_reg"]["ODE_HL_RECLAIM_PARAMS"], "1")
        self.assertEqual(run_suite.ARM_ENV["ode_reg"]["ODE_HL_NO_SPILL"], "1")
        self.assertEqual(run_suite.ARM_ENV["ode"], {})
        self.assertFalse(hasattr(run_suite, "TRY_HARDER_ARMS"))
        self.assertFalse(hasattr(run_suite, "is_try_harder_reply"))

        sample = (
            "High-Level Ode lowering (f, x86_64): stack 16 B, callee-saved: rbx, rbp, spills: 0\n"
            "  variables:\n"
            "    acc            var u64            -> [sp+0]  (stack var)\n"
            "High-Level Ode lowering (g, x86_64): stack 0 B, callee-saved: none, spills: 0\n"
            "  sim: pipeline sim ~64.0 cyc/call (bottleneck: alu, 0 fused)\n"
        )
        m = run_suite.parse_advise_metrics(sample, "x86_64", input_bytes_per_call=64)
        self.assertEqual(m["callee_saved_regs"], 2)
        self.assertEqual(m["stack_vars"], 1)
        self.assertEqual(m["spills"], 0)

        import threading
        from types import SimpleNamespace
        orig_api = run_suite.call_openrouter
        orig_tool = run_suite.run_tool
        orig_adv = run_suite.run_static_advise
        orig_v2 = run_suite.run_verify2_on_bundle
        orig_nat = run_suite.run_native_test
        orig_exp = run_suite.expected_contract_id_for
        seen_pack_cmds = []
        seen_pack_envs = []
        seen_user_msgs = []
        try:
            task = {
                "id": "der_valid", "entry_fn": "der_valid",
                "spec_file": "paper/EXPERIMENTS/tasks/der_valid_spec.ode",
                "spec_basename": "der_valid_spec.ode",
                "task_summary": "test", "contract_header": "fn der_valid()\n",
            }
            args = SimpleNamespace(
                max_rounds=4, opt_rounds=0, cell_timeout=0, max_truncations=2,
                temperature=0.0, max_tokens=4000, effort="low", api_timeout=10,
                run_id="t_th", provider_sort="", max_usd=10.0, x86_exec_script="",
                arm64_exec_script="",
            )
            run_suite.expected_contract_id_for = lambda t, tgt: "a" * 52
            run_suite.run_verify2_on_bundle = lambda *a, **kw: (True, "shown", 0.01)
            run_suite.run_native_test = lambda *a, **kw: ("pass", "NATIVE_PASS")
            run_suite.run_static_advise = lambda *a, **kw: ("ok", {"cyc_per_b": None, "stack_bytes": 0, "spills": 0, "callee_saved_regs": 0, "stack_vars": 0})
            rd_no = [0]
            def tool_auto(cmd, work, extra_env=None):
                if "pack" in cmd:
                    seen_pack_cmds.append(list(cmd))
                    seen_pack_envs.append(dict(extra_env or {}))
                    if len(seen_pack_cmds) == 1:
                        return 1, "refused in der_valid (der_valid.ode:1, pc +0x0):\n  need entail\n", 0.01
                    (work / "out.o").write_bytes(b"o")
                    (work / "out.proof").write_bytes(b"p")
                    return 0, "VERDICT:           shown\n", 0.02
                return 0, "VERDICT:           shown\nCOVERAGE: 100% (1 function, 5 instructions, 20 B)\n", 0.01
            def api_auto(model, messages, key, **kw):
                rd_no[0] += 1
                seen_user_msgs.append(messages[-1]["content"])
                return "```ode\nfn der_valid() { return %d }\n```" % rd_no[0], {"cost": 0.01}, 0.1
            run_suite.run_tool = tool_auto
            run_suite.call_openrouter = api_auto
            with tempfile.TemporaryDirectory() as td:
                c = run_suite.run_cell(
                    task, "m1", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2), arm="ode",
                )
            self.assertEqual((c["strict_pass"], c["rounds_to_pass"]), (True, 2))
            self.assertEqual(seen_pack_envs, [{}, {}])
            self.assertFalse([cmd for cmd in seen_pack_cmds if "--try-harder" in cmd or "--effort" in cmd])
            self.assertNotIn("TRY_HARDER", seen_user_msgs[1])
            self.assertIn("Diagnose the root cause and return the complete updated `.ode` file", seen_user_msgs[1])
        finally:
            run_suite.call_openrouter = orig_api
            run_suite.run_tool = orig_tool
            run_suite.run_static_advise = orig_adv
            run_suite.run_verify2_on_bundle = orig_v2
            run_suite.run_native_test = orig_nat
            run_suite.expected_contract_id_for = orig_exp

    def test_10_the_suite_hl_default_v19_is_the_last_one_with_one_model_and_two_tasks_out_and_one_task_in(self):
        _, last = run_suite.load_preset("hl-default-v18")
        path, suite = run_suite.load_preset("hl-default-v19")
        self.assertEqual(suite["id"], "hl-default-v19")
        self.assertEqual(suite["models"], ["moonshotai/kimi-k3.1-pro", "meta/muse-spark-open", "anthropic/claude-haiku-5.5"])
        self.assertEqual(suite["models"], [m for m in last["models"] if m != "z-ai/glm-5.3-prime"])
        self.assertEqual(suite["tasks"], [t for t in last["tasks"] if t not in ("chacha20_4way", "blake3_compress1")] + ["verifier_arm64_decode"])
        self.assertEqual(len(suite["models"]) * len(suite["tasks"]) * len(suite["targets"]), 48)
        # what a cell may use is what it was: the rate is to be compared with the last suite's
        for key in ("targets", "perf_arms", "max_rounds", "opt_rounds", "max_truncations", "max_tokens"):
            self.assertEqual(suite[key], last[key], key)
        self.assertEqual((suite["max_rounds"], suite["opt_rounds"], suite["max_tokens"]), (7, 0, 32768))
        # the cap on what the suite may cost is below the last one's
        self.assertLessEqual(suite["max_usd"], 20)
        self.assertLess(suite["max_usd"], last["max_usd"])
        tasks = []
        for tid in suite["tasks"]:
            with (run_suite.TASKS_DIR / f"{tid}.json").open("r", encoding="utf-8") as f:
                t = json.load(f)
            for key in ("spec_file", "reference_solution", "native_harness"):
                self.assertTrue((run_suite.ROOT / t[key]).exists(), f"{tid}: {key}")
            tasks.append(t)
        run_suite.check_quickstart_leakage(tasks)
        # the new task is among the first to be started (it is long to prove)
        jobs = [(t, m, tgt, "ode") for t in tasks for m in suite["models"] for tgt in suite["targets"]]
        first = [j[0]["id"] for j in run_suite.schedule_jobs_lpt(jobs)[:16]]
        self.assertIn("verifier_arm64_decode", first)

    def test_12_the_suite_hl_default_v20_is_the_cells_of_v19_again(self):
        _, last = run_suite.load_preset("hl-default-v19")
        path, suite = run_suite.load_preset("hl-default-v20")
        self.assertEqual(suite["id"], "hl-default-v20")
        # every key but the name and what is said of it is the last suite's: the cells, and what a cell may use
        self.assertEqual(sorted(suite), sorted(last))
        for key in sorted(set(suite) - {"id", "description"}):
            self.assertEqual(suite[key], last[key], key)
        self.assertEqual(len(suite["models"]) * len(suite["tasks"]) * len(suite["targets"]), 48)
        self.assertEqual((suite["max_rounds"], suite["opt_rounds"], suite["max_tokens"], suite["max_usd"]), (7, 0, 32768, 15))
        # what is said of it names what differs, says for whom the tasks are not held out, and predicts no rate
        said = suite["description"]
        for part in ("the 48 cells of `hl-default-v19` again", "the Quickstart the coder is given says how a proof follows the specification",
                     "No tool, table, task or verifier changed.", "for it these tasks are not held out", "No rate is predicted.",
                     "In v19 these cells gave 26 of 48."):
            self.assertIn(part, said)
        with (run_suite.ROOT / "paper" / "EXPERIMENTS" / "results-hl-default-v19.json").open("r", encoding="utf-8") as f:
            v19 = json.load(f)
        cells = v19["cells"]
        self.assertEqual((sum(1 for c in cells if c.get("strict_pass")), len(cells)), (26, 48))
        # the part of the Quickstart it speaks of is there, and its example is none of the suite's tasks
        with (run_suite.ROOT / "docs" / "QUICKSTART.md").open("r", encoding="utf-8") as f:
            quickstart = f.read()
        self.assertIn("**Checked helpers vs. `inline fn`:**", quickstart)
        tasks = []
        for tid in suite["tasks"]:
            with (run_suite.TASKS_DIR / f"{tid}.json").open("r", encoding="utf-8") as f:
                tasks.append(json.load(f))
        run_suite.check_quickstart_leakage(tasks)
        for t in tasks:
            with (run_suite.ROOT / t["spec_file"]).open("r", encoding="utf-8") as f:
                spec = f.read()
            for name in ("weight", "sum_from", "weighted"):
                self.assertNotRegex(spec, rf"\bdef {name}\(", f"{t['id']}: {name}")
            self.assertNotIn(t["entry_fn"], ("weighted_sum", "weight_of"))

    def test_13_the_suite_hl_default_v21_is_the_cells_of_v20_again(self):
        _, last = run_suite.load_preset("hl-default-v20")
        path, suite = run_suite.load_preset("hl-default-v21")
        self.assertEqual(suite["id"], "hl-default-v21")
        # every key but the name and what is said of it is the last suite's: the cells, and what a cell may use
        self.assertEqual(sorted(suite), sorted(last))
        for key in sorted(set(suite) - {"id", "description"}):
            self.assertEqual(suite[key], last[key], key)
        self.assertEqual(len(suite["models"]) * len(suite["tasks"]) * len(suite["targets"]), 48)
        self.assertEqual((suite["max_rounds"], suite["opt_rounds"], suite["max_tokens"], suite["max_usd"]), (7, 0, 32768, 15))
        # what is said of it names what differs, says for whom the tasks are not held out, and predicts no rate
        said = suite["description"]
        for part in ("the 48 cells of `hl-default-v20` again", "the Quickstart, the tables, the tasks and the verifiers are as they were",
                     "(arm `ode`: `ODE_PROVE_EFFORT=auto`)", "`ode pack` also says what comes once the report's declarations are written",
                     "comes with the refusals of the other functions", "no longer points to an `inline fn`",
                     "for it these tasks are not held out", "No rate is predicted.", "In v20 these cells gave 33 of 48."):
            self.assertIn(part, said)
        with (run_suite.ROOT / "paper" / "EXPERIMENTS" / "results-hl-default-v20.json").open("r", encoding="utf-8") as f:
            v20 = json.load(f)
        cells = v20["cells"]
        self.assertEqual((sum(1 for c in cells if c.get("strict_pass")), len(cells)), (33, 48))
        # the arm `ode` uses the single unified prover with no effort env knobs
        self.assertEqual(run_suite.ARM_ENV[suite["perf_arms"]], {})
        with (run_suite.ROOT / "lang" / "ode_tool.py").open("r", encoding="utf-8") as f:
            tool = f.read()
        for words in ("with these declarations written, and nothing else changed, ", "the compiler stops next at:",
                      "a loop's `writes` clause", "is a word run"):
            self.assertIn(words, tool, words)
        with (run_suite.ROOT / "lang" / "ode_audit.py").open("r", encoding="utf-8") as f:
            self.assertIn("only `fn`s. Write a `fn` that computes it, with a contract that `returns {pretty}(...)`", f.read())

    def test_11_what_the_coder_is_told_is_true_of_the_language(self):
        told = run_suite.SYSTEM_PROMPT
        # no operator the compiler refuses (`*` is exact and takes a constant factor: there is no `*%`)
        self.assertNotIn("*%", told)
        self.assertIn("exact `+`/`-`/`*` vs wrapping\n  `+%`/`-%`", told)
        # functions may be written in any order
        self.assertNotIn("callees before callers", told)
        self.assertIn("private helper `fn`s in the same file (in any order)", told)

    def test_09_extract_inline_fence_after_commentary_tokens(self):
        """Extract ```ode blocks even when a model puts ```ode inline after `<|eom|>` / commentary tags."""
        raw = (
            "<|start|>assistant to=commentary<|message|>Let me fix the bug.<|eom|>"
            "```ode\nuse spec = \"ebpf_spec.ode\"\n\nfn ebpf_run() { return 0 }\n```\n"
        )
        got = run_suite.extract_ode_source(raw, "ebpf_run")
        self.assertTrue(got.startswith('use spec = "ebpf_spec.ode"'), f"Leaked tokens: {got!r}")
        self.assertIn("fn ebpf_run()", got)
        self.assertNotIn("<|start|>", got)

    def test_14_ergo_payload_and_v24_held_out_task(self):
        """Amazon Ergo omits unsupported `temperature`; v24 preset + held-out `dns_qname_valid` + `ct_base64_decode` stack 128 match references."""
        msgs = [{"role": "user", "content": "hi"}]
        p_ergo = run_suite._build_openrouter_payload("amazon/ergo-1.0", msgs, temperature=0.2, max_tokens=32768, effort="medium")
        self.assertNotIn("temperature", p_ergo)
        self.assertEqual(p_ergo["reasoning"], {"effort": "medium"})
        p_haiku = run_suite._build_openrouter_payload("anthropic/claude-haiku-5.5", msgs, temperature=0.2, max_tokens=32768, effort="medium")
        self.assertEqual(p_haiku["temperature"], 0.2)

        with (run_suite.ROOT / "paper/EXPERIMENTS/suites/hl-default-v24.json").open("r", encoding="utf-8") as f:
            v24 = json.load(f)
        self.assertEqual(len(v24["models"]), 4)
        self.assertIn("amazon/ergo-1.0", v24["models"])
        self.assertEqual(len(v24["tasks"]), 9)
        self.assertIn("dns_qname_valid", v24["tasks"])
        self.assertEqual(len(v24["targets"]), 2)

        import ode_audit
        for tid in ("dns_qname_valid", "ct_base64_decode"):
            with (run_suite.ROOT / f"paper/EXPERIMENTS/tasks/{tid}.json").open("r", encoding="utf-8") as f:
                t = json.load(f)
            if tid == "ct_base64_decode":
                self.assertIn("stack 128", t["contract_header"])
            with tempfile.TemporaryDirectory() as td:
                for arch in ("x86_64", "arm64"):
                    res = ode_audit.pack_verified(
                        str(run_suite.ROOT / t["reference_solution"]),
                        out_obj=os.path.join(td, f"{tid}_{arch}.o"),
                        out_proof=os.path.join(td, f"{tid}_{arch}.proof"),
                        fn_name=t["entry_fn"],
                        target=arch,
                        c_abi=True,
                        verifier="both",
                        stores=(str(run_suite.ROOT / "paper/EXPERIMENTS/tasks"),),
                    )
                    self.assertEqual(res["verdict"], "shown", (tid, arch))
                    self.assertEqual(res["contract_b32"], t["expected_contract_id"], (tid, arch))

    def test_15_ergo_low_effort_preset_and_payload(self):
        """Suite preset `effort` field overrides the default and flows into Ergo payload cleanly."""
        _, preset = run_suite.load_preset("ergo-low-v24")
        self.assertEqual(preset["models"], ["amazon/ergo-1.0"])
        self.assertEqual(len(preset["tasks"]), 9)
        self.assertEqual(preset["effort"], "low")
        self.assertEqual(run_suite._resolve_effort(None, preset), "low")
        self.assertEqual(run_suite._resolve_effort(None, {}), "medium")
        self.assertEqual(run_suite._resolve_effort("high", preset), "high")
        p = run_suite._build_openrouter_payload(
            "amazon/ergo-1.0", [{"role": "user", "content": "hi"}],
            max_tokens=32768, effort=run_suite._resolve_effort(None, preset),
        )
        self.assertNotIn("temperature", p)
        self.assertEqual(p["reasoning"], {"effort": "low"})
        self.assertEqual(p["max_tokens"], 32768)

    def test_16_ergo_128k_preset_and_api_timeout(self):
        """Raised token-cap Ergo preset loads cleanly and `_resolve_api_timeout` honors preset/CLI."""
        _, preset = run_suite.load_preset("ergo-128k-v24")
        self.assertEqual(preset["models"], ["amazon/ergo-1.0"])
        self.assertEqual(len(preset["tasks"]), 9)
        self.assertEqual(preset["max_tokens"], 128000)
        self.assertEqual(preset["api_timeout"], 600)
        self.assertEqual(run_suite._resolve_api_timeout(None, preset), 600)
        self.assertEqual(run_suite._resolve_api_timeout(None, {}), 360)
        self.assertEqual(run_suite._resolve_api_timeout(900, preset), 900)

    def test_17_max_tokens_by_model_and_v26_presets(self):
        """Per-model token caps raise Ergo to 131072 while respecting Claude Haiku's 128000 limit."""
        for sid in ("hl-default-v26", "hl-default-v26-r2"):
            _, preset = run_suite.load_preset(sid)
            self.assertEqual(len(preset["models"]), 4)
            self.assertEqual(len(preset["tasks"]), 11)
            self.assertEqual(preset["max_tokens"], 128000)
            self.assertEqual(preset["max_truncations"], 3)
            by_m = preset["max_tokens_by_model"]
            self.assertEqual(run_suite._resolve_max_tokens("amazon/ergo-1.0", 128000, by_m), 131072)
            self.assertEqual(run_suite._resolve_max_tokens("anthropic/claude-haiku-5.5", 128000, by_m), 128000)
            self.assertEqual(run_suite._resolve_max_tokens("moonshotai/kimi-k3.1-pro", 128000, by_m), 262144)
            self.assertEqual(run_suite._resolve_max_tokens("meta/muse-spark-open", 128000, by_m), 262144)
            self.assertEqual(run_suite._resolve_max_tokens("amazon/ergo-1.0", 128000, None), 128000)

    def test_18_incomplete_read_retry_and_flagship_payload(self):
        """HTTP IncompleteRead/JSONDecodeError retries; flagship reasoning models omit temperature they do not take."""
        import http.client
        import io
        from unittest import mock

        msgs = [{"role": "user", "content": "hi"}]
        for m in ("amazon/ergo-1.0", "anthropic/claude-fable-5.2", "openai/gpt-6.2-astra"):
            p = run_suite._build_openrouter_payload(m, msgs, temperature=0.2, max_tokens=32768, effort="medium")
            self.assertNotIn("temperature", p, m)
        for m in ("google/gemini-4-neon", "anthropic/claude-haiku-5.5", "moonshotai/kimi-k3.1-pro"):
            p = run_suite._build_openrouter_payload(m, msgs, temperature=0.2, max_tokens=32768, effort="medium")
            self.assertEqual(p["temperature"], 0.2, m)

        ok_body = json.dumps({
            "choices": [{"message": {"content": "OK"}, "finish_reason": "stop"}],
            "usage": {"prompt_tokens": 3, "completion_tokens": 1, "cost": 0.0001},
        }).encode("utf-8")

        class _FakeResp:
            def __init__(self, body):
                self._body = body
            def __enter__(self):
                return self
            def __exit__(self, *a):
                return False
            def read(self):
                if isinstance(self._body, Exception):
                    raise self._body
                return self._body

        # Two IncompleteRead drops + one truncated JSON body, then a clean 200 response -> must succeed!
        seq = [
            _FakeResp(http.client.IncompleteRead(b'{"choices":', 50)),
            _FakeResp(http.client.IncompleteRead(b"", 100)),
            _FakeResp(b'{"choices": [{"message":'),
            _FakeResp(ok_body),
        ]
        calls = [0]
        def _fake_urlopen(req, timeout=60):
            i = calls[0]
            calls[0] += 1
            return seq[i]

        with mock.patch.object(run_suite.urllib.request, "urlopen", side_effect=_fake_urlopen), \
             mock.patch.object(run_suite.time, "sleep", return_value=None):
            content, usage, _ = run_suite.call_openrouter("amazon/ergo-1.0", msgs, "k", max_tokens=64)
        self.assertEqual(content, "OK")
        self.assertEqual(calls[0], 4)
        self.assertEqual(usage["finish_reason"], "stop")

        # Non-retryable HTTP 400 must fail immediately on attempt 1.
        bad_calls = [0]
        def _fake_400(req, timeout=60):
            bad_calls[0] += 1
            raise run_suite.urllib.error.HTTPError(
                req.full_url, 400, "Bad Request", {}, io.BytesIO(b"bad temperature")
            )
        with mock.patch.object(run_suite.urllib.request, "urlopen", side_effect=_fake_400), \
             mock.patch.object(run_suite.time, "sleep", return_value=None):
            with self.assertRaises(RuntimeError) as cm:
                run_suite.call_openrouter("openai/gpt-6.2-astra", msgs, "k", max_tokens=64)
        self.assertIn("HTTP 400", str(cm.exception))
        self.assertEqual(bad_calls[0], 1)

    def test_19_wall_clock_speedups_and_fast_panel(self):
        """Fast 3-model panel keeps Astra, Haiku-5.5, Kimi-K3.1-Pro; drops Ergo/Muse-Wonder/Neon/Fable."""
        import http.client
        from unittest import mock

        # 1. Fast default panel keeps 4 proven fast models and drops slow/weak/non-emitting ones
        self.assertEqual(len(run_suite.DEFAULT_FAST_MODELS), 4)
        for dropped in (
            "amazon/ergo-1.0",
            "meta/muse-wonder",
            "google/gemini-4-neon",
            "anthropic/claude-fable-5.2",
            "meta/muse-spark-open",
            "x-ai/grok-4.7",
        ):
            self.assertNotIn(dropped, run_suite.DEFAULT_FAST_MODELS)
        for kept in (
            "openai/gpt-6.2-astra",
            "openai/gpt-6.2-sol",
            "qwen/qwen4-max",
            "anthropic/claude-haiku-5.5",
        ):
            self.assertIn(kept, run_suite.DEFAULT_FAST_MODELS)

        # 2. Default workers=0 launches all jobs concurrently (zero queueing)
        self.assertEqual(run_suite._resolve_workers(0, 182), 182)
        self.assertEqual(run_suite._resolve_workers(0, 40), 40)
        self.assertEqual(run_suite._resolve_workers(32, 182), 32)
        self.assertEqual(run_suite._resolve_workers(0, 0), 1)

        # 3. LPT scheduling launches slowest cells (fable + aes_sbox16) before fast cells (astra + ipv4_valid)
        jobs = [
            ({"id": "ipv4_valid"}, "openai/gpt-6.2-astra", "arm64", "ode"),
            ({"id": "aes_sbox16"}, "anthropic/claude-fable-5.2", "x86_64", "ode"),
            ({"id": "verifier_arm64_decode"}, "moonshotai/kimi-k3.1-pro", "x86_64", "ode"),
        ]
        ordered = run_suite.schedule_jobs_lpt(jobs)
        self.assertEqual(ordered[0][0]["id"], "aes_sbox16")
        self.assertEqual(ordered[0][1], "anthropic/claude-fable-5.2")
        self.assertEqual(ordered[-1][1], "openai/gpt-6.2-astra")

        # 4. Slow HTTP drops (>= slow_drop_s) retry at most once (2 total attempts), never 5x
        class _SlowDropResp:
            def __enter__(self):
                return self
            def __exit__(self, *a):
                return False
            def read(self):
                raise http.client.IncompleteRead(b"partial", 100)

        t_now = [1000.0]
        def _fake_mono():
            return t_now[0]
        slow_calls = [0]
        def _fake_slow_open(req, timeout=60):
            slow_calls[0] += 1
            t_now[0] += 150.0  # each dropped attempt burned 150s (> 120s)
            return _SlowDropResp()

        msgs = [{"role": "user", "content": "hi"}]
        with mock.patch.object(run_suite.urllib.request, "urlopen", side_effect=_fake_slow_open), \
             mock.patch.object(run_suite.time, "monotonic", side_effect=_fake_mono), \
             mock.patch.object(run_suite.time, "sleep", return_value=None):
            with self.assertRaises(RuntimeError):
                run_suite.call_openrouter("openai/gpt-6.2-astra", msgs, "k", max_tokens=64)
        self.assertEqual(slow_calls[0], 2)

        # 5. Respects explicit deadline_monotonic (stops retrying once deadline is exceeded)
        t_now2 = [2000.0]
        dl_calls = [0]
        def _fake_dl_open(req, timeout=60):
            dl_calls[0] += 1
            t_now2[0] += 30.0
            return _SlowDropResp()

        with mock.patch.object(run_suite.urllib.request, "urlopen", side_effect=_fake_dl_open), \
             mock.patch.object(run_suite.time, "monotonic", side_effect=lambda: t_now2[0]), \
             mock.patch.object(run_suite.time, "sleep", return_value=None) as m_sleep:
            with self.assertRaises(RuntimeError):
                run_suite.call_openrouter(
                    "openai/gpt-6.2-astra", msgs, "k", max_tokens=64,
                    deadline_monotonic=2020.0,
                )
        self.assertEqual(dl_calls[0], 1)
        m_sleep.assert_not_called()

    def test_20_latency_hedging_and_prompt_cache(self):
        """Anthropic prompt caching marks static prefix ephemeral, and latency hedging beats stragglers."""
        import threading
        import time as _t
        from unittest import mock

        msgs = [
            {"role": "system", "content": "sys prompt"},
            {"role": "user", "content": "giant quickstart + spec"},
            {"role": "assistant", "content": "r1"},
            {"role": "user", "content": "r2 diag"},
        ]
        # 1. Anthropic payload adds ephemeral cache_control on system + initial user message
        p_anth = run_suite._build_openrouter_payload("anthropic/claude-fable-5.2", msgs, max_tokens=64)
        self.assertIsInstance(p_anth["messages"][0]["content"], list)
        self.assertEqual(p_anth["messages"][0]["content"][0]["cache_control"], {"type": "ephemeral"})
        self.assertIsInstance(p_anth["messages"][1]["content"], list)
        self.assertEqual(p_anth["messages"][1]["content"][0]["cache_control"], {"type": "ephemeral"})
        # Later user turns stay plain strings (no excess cache breakpoints)
        self.assertIsInstance(p_anth["messages"][3]["content"], str)
        # Non-Anthropic models stay plain strings
        p_oai = run_suite._build_openrouter_payload("openai/gpt-6.2-astra", msgs, max_tokens=64)
        self.assertIsInstance(p_oai["messages"][0]["content"], str)
        self.assertIsInstance(p_oai["messages"][1]["content"], str)

        # 2. Fast response (< hedge_after_s) never fires a second request
        fast_calls = [0]
        def _fast_call(*a, **kw):
            fast_calls[0] += 1
            return "fast_ok", {"cost": 0.01}, 0.01

        with mock.patch.object(run_suite, "call_openrouter", side_effect=_fast_call):
            txt, usage, dt = run_suite.call_openrouter_hedged(
                "anthropic/claude-fable-5.2", msgs, "k", hedge_after_s=0.5
            )
        self.assertEqual(txt, "fast_ok")
        self.assertEqual(fast_calls[0], 1)

        # 3. Straggler (> hedge_after_s) triggers backup request and returns whichever finishes FIRST
        calls = [0]
        lock = threading.Lock()
        release_slow = threading.Event()
        def _hedged_call(*a, **kw):
            with lock:
                calls[0] += 1
                idx = calls[0]
            if idx == 1:
                release_slow.wait(timeout=2.0)
                return "slow_reply", {"cost": 0.05}, 1.5
            return "hedge_winner", {"cost": 0.02}, 0.02

        budget = run_suite.BudgetGuard(10.0)
        with mock.patch.object(run_suite, "call_openrouter", side_effect=_hedged_call):
            t0 = _t.monotonic()
            txt2, usage2, dt2 = run_suite.call_openrouter_hedged(
                "anthropic/claude-fable-5.2", msgs, "k", hedge_after_s=0.05, budget=budget
            )
            elapsed = _t.monotonic() - t0
            release_slow.set()
        self.assertEqual(txt2, "hedge_winner")
        self.assertEqual(calls[0], 2)
        self.assertLess(elapsed, 0.5)

    def test_21_openrouter_sse_streaming_and_cancel(self):
        """SSE streaming assembles chunks + usage/cost, aborts on cancel, and detects idle stalls."""
        import threading
        from unittest import mock

        msgs = [{"role": "user", "content": "hi"}]
        p_s = run_suite._build_openrouter_payload("openai/gpt-6.2-astra", msgs, max_tokens=64, stream=True)
        self.assertTrue(p_s["stream"])
        self.assertEqual(p_s["stream_options"], {"include_usage": True})

        sse_lines = [
            b": OPENROUTER PROCESSING\n",
            b'data: {"choices":[{"delta":{"reasoning":"thinking..."},"finish_reason":null}]}\n',
            b'data: {"choices":[{"delta":{"content":"```ode\\nfn f() {}\\n"},"finish_reason":null}]}\n',
            b'data: {"choices":[{"delta":{"content":"```"},"finish_reason":"stop"}]}\n',
            b'data: {"choices":[],"usage":{"prompt_tokens":100,"completion_tokens":20,"cost":0.0123}}\n',
            b"data: [DONE]\n",
        ]

        class _FakeSSEResp:
            def __init__(self, lines):
                self._lines = list(lines)
                self.closed = False
            def __enter__(self):
                return self
            def __exit__(self, *a):
                self.closed = True
                return False
            def readline(self):
                return self._lines.pop(0) if self._lines else b""
            def close(self):
                self.closed = True

        with mock.patch.object(run_suite.urllib.request, "urlopen", return_value=_FakeSSEResp(sse_lines)):
            content, usage, dt = run_suite.call_openrouter(
                "openai/gpt-6.2-astra", msgs, "k", max_tokens=64, stream=True
            )
        self.assertEqual(content, "```ode\nfn f() {}\n```")
        self.assertEqual(usage["finish_reason"], "stop")
        self.assertAlmostEqual(usage["cost"], 0.0123, places=6)
        self.assertEqual(usage["completion_tokens"], 20)

        # Cancel event aborts losing SSE stream immediately
        cancel = threading.Event()
        cancel.set()
        resp_c = _FakeSSEResp(sse_lines)
        with self.assertRaises(run_suite._HedgeCancelled):
            run_suite._read_sse_response(resp_c, cancel_event=cancel, stall_timeout_s=5.0)
        self.assertTrue(resp_c.closed)

        # Real TCP socket tests against real CPython `http.client.HTTPResponse` / `SocketIO`
        import http.client as _hc
        import socket as _sock
        import time
        import urllib.request as _ur

        def _serve_sse(handler_fn):
            srv = _sock.socket(_sock.AF_INET, _sock.SOCK_STREAM)
            srv.setsockopt(_sock.SOL_SOCKET, _sock.SO_REUSEADDR, 1)
            srv.bind(("127.0.0.1", 0))
            port = srv.getsockname()[1]
            srv.listen(2)
            def _run():
                try:
                    conn, _ = srv.accept()
                    try:
                        conn.settimeout(2.0)
                        try:
                            conn.recv(4096)
                        except OSError:
                            pass
                        handler_fn(conn)
                    finally:
                        try:
                            conn.close()
                        except OSError:
                            pass
                finally:
                    srv.close()
            t = threading.Thread(target=_run, daemon=True)
            t.start()
            return f"http://127.0.0.1:{port}/sse", t

        sse_hdr = b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n"

        # 1. Slow TTFT > 5.0s (5.4s silence after headers) MUST succeed without poisoning SocketIO!
        def _slow_ttft(conn):
            conn.sendall(sse_hdr)
            time.sleep(5.4)
            conn.sendall(
                b'data: {"choices":[{"delta":{"content":"survived_ttft"},"finish_reason":"stop"}]}\n'
                b'data: {"usage":{"prompt_tokens":5,"completion_tokens":3,"cost":0.002}}\n'
                b"data: [DONE]\n"
            )
        url1, th1 = _serve_sse(_slow_ttft)
        with _ur.urlopen(url1, timeout=15.0) as r1:
            c1, u1 = run_suite._read_sse_response(r1, max_wait_s=15.0, stall_timeout_s=0.0)
        th1.join(timeout=2.0)
        self.assertEqual(c1, "survived_ttft")
        self.assertEqual(u1["finish_reason"], "stop")
        self.assertAlmostEqual(u1["cost"], 0.002, places=6)

        # 2. Mid-line cancellation aborts a blocked real socket immediately (< 0.8s)
        stop_srv2 = threading.Event()
        def _mid_line_hang(conn):
            conn.sendall(sse_hdr)
            conn.sendall(b'data: {"choices":[{"delta":{"content":"partial')  # no newline!
            stop_srv2.wait(5.0)
        url2, th2 = _serve_sse(_mid_line_hang)
        cancel2 = threading.Event()
        threading.Timer(0.15, cancel2.set).start()
        t_c0 = time.monotonic()
        with _ur.urlopen(url2, timeout=10.0) as r2:
            with self.assertRaises(run_suite._HedgeCancelled):
                run_suite._read_sse_response(r2, cancel_event=cancel2, max_wait_s=10.0)
        dt_cancel = time.monotonic() - t_c0
        stop_srv2.set()
        th2.join(timeout=2.0)
        self.assertLess(dt_cancel, 1.0, f"mid-line cancel took too long: {dt_cancel:.2f}s")

        # 3. Mid-line byte trickle exceeding `max_wait_s` aborts promptly on absolute deadline
        stop_srv3 = threading.Event()
        def _slow_trickle(conn):
            conn.sendall(sse_hdr)
            for b in b'data: {"choices":[{"delta":{"content":"slow_trickle"}}]}\n':
                if stop_srv3.is_set():
                    return
                try:
                    conn.sendall(bytes([b]))
                except OSError:
                    return
                time.sleep(0.10)
        url3, th3 = _serve_sse(_slow_trickle)
        t_d0 = time.monotonic()
        with _ur.urlopen(url3, timeout=10.0) as r3:
            with self.assertRaises(TimeoutError):
                run_suite._read_sse_response(r3, max_wait_s=0.45, stall_timeout_s=0.0)
        dt_dead = time.monotonic() - t_d0
        stop_srv3.set()
        th3.join(timeout=2.0)
        self.assertLess(dt_dead, 1.2, f"mid-line deadline took too long: {dt_dead:.2f}s")

        # 4. Truncated stream with partial content (complete line OR unterminated JSON) is rejected
        def _truncated_partial(conn):
            conn.sendall(sse_hdr)
            conn.sendall(b'data: {"choices":[{"delta":{"content":"half"}}]}\n')
        url4, th4 = _serve_sse(_truncated_partial)
        with _ur.urlopen(url4, timeout=10.0) as r4:
            with self.assertRaises(_hc.IncompleteRead):
                run_suite._read_sse_response(r4, max_wait_s=10.0)
        th4.join(timeout=2.0)

        def _truncated_mid_json(conn):
            conn.sendall(sse_hdr)
            conn.sendall(b'data: {"choices":[{"delta":{"content":"cut')  # EOF without newline
        url4b, th4b = _serve_sse(_truncated_mid_json)
        with _ur.urlopen(url4b, timeout=10.0) as r4b:
            with self.assertRaises(_hc.IncompleteRead):
                run_suite._read_sse_response(r4b, max_wait_s=10.0)
        th4b.join(timeout=2.0)

        # 4c. TLS shutdown ValueError race during cancellation translates cleanly to _HedgeCancelled
        tls_cancel = threading.Event()
        resp_tls = _FakeSSEResp([])
        def _tls_race_readline():
            tls_cancel.set()
            raise ValueError("Read on closed or unwrapped SSL socket.")
        resp_tls.readline = _tls_race_readline
        with self.assertRaises(run_suite._HedgeCancelled):
            run_suite._read_sse_response(resp_tls, cancel_event=tls_cancel, max_wait_s=10.0)

        # 5. Explicit stall_timeout_s > 0 aborts keepalive-only stalls on a real socket
        stop_srv5 = threading.Event()
        def _keepalive_only(conn):
            conn.sendall(sse_hdr)
            for _ in range(30):
                if stop_srv5.is_set():
                    return
                try:
                    conn.sendall(b": OPENROUTER PROCESSING\n")
                except OSError:
                    return
                time.sleep(0.10)
        url5, th5 = _serve_sse(_keepalive_only)
        t_s0 = time.monotonic()
        with _ur.urlopen(url5, timeout=10.0) as r5:
            with self.assertRaises(TimeoutError):
                run_suite._read_sse_response(r5, stall_timeout_s=0.35, max_wait_s=10.0)
        dt_stall = time.monotonic() - t_s0
        stop_srv5.set()
        th5.join(timeout=2.0)
        self.assertLess(dt_stall, 1.2, f"explicit stall_timeout_s took too long: {dt_stall:.2f}s")

    def test_22_aes128_ctr64_v30_fast_and_kcheck_memo(self):
        """aes128_ctr64 matches NIST SP 800-38A F.5.1, kcheck pure-int memo speeds evaluation, and v30-fast loads cleanly."""
        import json
        repo_root = HERE.parent.parent
        sys.path.insert(0, str(repo_root / "kcheck"))
        sys.path.insert(0, str(repo_root / "lang"))
        import ode as kcheck_ode
        import ode_canon

        # 1. Task JSON + spec hash + NIST SP 800-38A Appendix F.5.1 concrete match + kcheck fn_cache
        task_path = run_suite.TASKS_DIR / "aes128_ctr64.json"
        with task_path.open("r", encoding="utf-8") as f:
            task = json.load(f)
        self.assertEqual(task["id"], "aes128_ctr64")
        self.assertEqual(task["entry_fn"], "aes128_ctr64")
        self.assertEqual(task["expected_contract_id"], "lmb4wi67pavbdlfp4buoulzluadwnysckpcjd33cozxr6fea2v6a")
        spec_bytes = (repo_root / task["spec_file"]).read_bytes()
        spec_hash = ode_canon.blake3_b32(spec_bytes)
        self.assertIn(spec_hash, task["contract_header"])

        sp = kcheck_ode.Spec(spec_bytes.decode("utf-8"))
        nist_kiv = bytes.fromhex(
            "2b7e151628aed2a6abf7158809cf4f3c"
            "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"
        )
        nist_pt = bytes.fromhex(
            "6bc1bee22e409f96e93d7e117393172a"
            "ae2d8a571e03ac9c9eb76fac45af8e51"
            "30c81c46a35ce411e5fbc1191a0a52ef"
            "f69f2445df4f9b17ad2b417be66c3710"
        )
        nist_ct = bytes.fromhex(
            "874d6191b620e3261bef6864990db6ce"
            "9806f66b7970fdff8617187bb9fffdff"
            "5ae4df3edbd5d35e5b4f09020db03eab"
            "1e031dda2fbe03d1792170a0f3009cee"
        )
        got = bytes(sp.call(kcheck_ode.Numbers(), "aes128_ctr64_spec", list(nist_pt), list(nist_kiv)))
        self.assertEqual(got, nist_ct)
        # Memo cache populated with pure int->int helper entries and skips recomputation on repeat call
        self.assertGreater(len(sp.fn_cache), 100)
        run_calls = [0]
        orig_run = sp.run
        def _count_run(*a, **kw):
            run_calls[0] += 1
            return orig_run(*a, **kw)
        sp.run = _count_run
        got_cached = bytes(sp.call(kcheck_ode.Numbers(), "aes128_ctr64_spec", list(nist_pt), list(nist_kiv)))
        self.assertEqual(got_cached, nist_ct)
        cached_steps = run_calls[0]
        sp.fn_cache.clear()
        run_calls[0] = 0
        got_cold = bytes(sp.call(kcheck_ode.Numbers(), "aes128_ctr64_spec", list(nist_pt), list(nist_kiv)))
        self.assertEqual(got_cold, nist_ct)
        self.assertLess(cached_steps, run_calls[0])

        # 2. v30-fast preset: 9 tasks (incl. aes128_ctr64 + ct_base64_decode), 4 models, 2 targets = 72 cells
        _, suite = run_suite.load_preset("hl-default-v30-fast")
        self.assertEqual(len(suite["models"]), 4)
        self.assertIn("aes128_ctr64", suite["tasks"])
        self.assertIn("ct_base64_decode", suite["tasks"])
        self.assertEqual(len(suite["tasks"]), 9)
        self.assertEqual(len(suite["models"]) * len(suite["tasks"]) * len(suite["targets"]), 72)

        # 3. LPT schedules aes128_ctr64 before aes128_encrypt for same model; Muse-Wonder keeps temperature
        jobs = [
            ({"id": "aes128_encrypt"}, "meta/muse-wonder", "x86_64", "ode"),
            ({"id": "aes128_ctr64"}, "meta/muse-wonder", "x86_64", "ode"),
        ]
        ordered = run_suite.schedule_jobs_lpt(jobs)
        self.assertEqual(ordered[0][0]["id"], "aes128_ctr64")
        p_mw = run_suite._build_openrouter_payload(
            "meta/muse-wonder", [{"role": "user", "content": "hi"}],
            temperature=0.2, max_tokens=64, effort="medium", stream=True,
        )
        self.assertEqual(p_mw["temperature"], 0.2)
        self.assertEqual(p_mw["reasoning"], {"effort": "medium"})
        self.assertTrue(p_mw["stream"])

        # 4. aes_sbox16 and aes128_encrypt specs use native scalar `^` (no legacy `xor8` bit-loop)
        #    and match FIPS 197 S-Box + Appendix B concretely with consistent task JSON hashes.
        for tid, cid in (
            ("aes_sbox16", "oibdhx7go7ny7toxk3elnvhm644j6desox4vm7wdioep2qtpo2oa"),
            ("aes128_encrypt", "ne7wrwn5nsub7xjm6nvutp3jrwb6x5u3p343rwmtr7mci4ux2byq"),
        ):
            with (run_suite.TASKS_DIR / f"{tid}.json").open("r", encoding="utf-8") as f:
                tcfg = json.load(f)
            self.assertEqual(tcfg["expected_contract_id"], cid)
            sb = (repo_root / tcfg["spec_file"]).read_bytes()
            stxt = sb.decode("utf-8")
            self.assertIn("^", stxt)
            self.assertNotIn("xorb_acc", stxt)
            self.assertNotIn("def xor8(", stxt)
            self.assertIn(ode_canon.blake3_b32(sb), tcfg["contract_header"])
        sp_sb = kcheck_ode.Spec((run_suite.TASKS_DIR / "aes_sbox16_spec.ode").read_text(encoding="utf-8"))
        self.assertEqual(sp_sb.call(kcheck_ode.Numbers(), "sbox", 0x53), 0xED)
        self.assertEqual(sp_sb.call(kcheck_ode.Numbers(), "sbox", 0x00), 0x63)
        # Execute full FIPS 197 Appendix B encryption concretely on `aes128_encrypt_spec.ode`
        sp_enc = kcheck_ode.Spec((run_suite.TASKS_DIR / "aes128_encrypt_spec.ode").read_text(encoding="utf-8"))
        app_b_pt = list(bytes.fromhex("3243f6a8885a308d313198a2e0370734"))
        app_b_rk = list(bytes.fromhex(
            "2b7e151628aed2a6abf7158809cf4f3c"
            "a0fafe1788542cb123a339392a6c7605"
            "f2c295f27a96b9435935807a7359f67f"
            "3d80477d4716fe3e1e237e446d7a883b"
            "ef44a541a8525b7fb671253bdb0bad00"
            "d4d1c6f87c839d87caf2b8bc11f915bc"
            "6d88a37a110b3efddbf98641ca0093fd"
            "4e54f70e5f5fc9f384a64fb24ea6dc4f"
            "ead27321b58dbad2312bf5607f8d292f"
            "ac7766f319fadc2128d12941575c006e"
            "d014f9a8c9ee2589e13f0cc8b6630ca6"
        ))
        app_b_ct = bytes.fromhex("3925841d02dc09fbdc118597196a0b32")
        got_app_b = bytes(sp_enc.call(kcheck_ode.Numbers(), "aes128_enc", app_b_pt, app_b_rk))
        self.assertEqual(got_app_b, app_b_ct)

    def test_25_parse_audit_metrics_dot_text_and_legacy(self):
        """parse_audit_metrics handles both Commit 87 `100% of .text (... code/total B)`
        and legacy `100% of executable code (... code B)` COVERAGE lines."""
        cid = "z74xjc4lqrzekgn5yikozjgtl5urlqasjamy3vm2r4la7avk3mla"
        new_report = (
            f"  BLAKE3(contract):  {cid}  (embedded .ode.ocl)\n"
            "  COVERAGE:          100% of .text (18 functions (1 exported, 17 local), "
            "1116 instructions, 3521/3521 B; 1 exported symbol, 0 extra exec sections, 0 hooks, 0 external undefs)\n"
            "  VERDICT:           shown\n"
        )
        m_new = run_suite.parse_audit_metrics(new_report)
        self.assertEqual(m_new["functions"], 18)
        self.assertEqual(m_new["instructions"], 1116)
        self.assertEqual(m_new["code_bytes"], 3521)
        self.assertEqual(m_new["contract_id"], cid)
        self.assertEqual(m_new["verdict"], "shown")

        legacy_report = (
            f"  BLAKE3(contract):  {cid}\n"
            "  COVERAGE:          100% of executable code (1 function, 25 instructions, 100 B; 0 hooks)\n"
            "  VERDICT:           shown\n"
        )
        m_old = run_suite.parse_audit_metrics(legacy_report)
        self.assertEqual(m_old["functions"], 1)
        self.assertEqual(m_old["instructions"], 25)
        self.assertEqual(m_old["code_bytes"], 100)

    def test_26_metrics_classifier_stopped_reason_and_fast_models(self):
        """Kick amazon/ergo-1.0 from DEFAULT_FAST_MODELS; classify fact-cap, compile-before-lookahead,
        need-spec, and populate `stopped_reason` cleanly."""
        self.assertNotIn("amazon/ergo-1.0", run_suite.DEFAULT_FAST_MODELS)
        self.assertNotIn("x-ai/grok-4.7", run_suite.DEFAULT_FAST_MODELS)
        self.assertIn("openai/gpt-6.2-astra", run_suite.DEFAULT_FAST_MODELS)
        self.assertIn("openai/gpt-6.2-sol", run_suite.DEFAULT_FAST_MODELS)
        self.assertIn("qwen/qwen4-max", run_suite.DEFAULT_FAST_MODELS)
        self.assertIn("anthropic/claude-haiku-5.5", run_suite.DEFAULT_FAST_MODELS)

        # 1. Fact cap must classify as `prover_fact_cap` (never `compile_or_parse_error`)
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in aes128_encrypt:\n  prove: no proof of aes128_encrypt found. The verifier's last word:\n"
                "  prover resource limit reached (2048 > 2000; ODE_PROVE_MAX_FACTS)",
                1,
            ),
            "prover_fact_cap",
        )
        # 2. Compile-time `reg_alloc_no_free_reg` must win over appended speculative lookahead proof text
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "ode: t.ode: line 106: parameter `split_b` (in `r8`) is live across call(s) (verify_block) "
                "in fn `check_both` on x86_64, which clobber `r8`, and no free call-preserved register remains "
                "(silent stack spilling is disabled)\n"
                "  with these declarations written, the proof stops here:\n"
                "  statement: the contract of h0 has a `requires` the verifier in Lean does not read yet",
                2,
            ),
            "reg_alloc_no_free_reg",
        )
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "ode: t.ode: line 40: `var x: u64` has no free register in fn `f` on x86_64\n"
                "  with these declarations written, the proof stops here:\n"
                "  refused with a proof in f: output disagrees",
                2,
            ),
            "reg_alloc_no_free_reg",
        )
        # 3. `stack_budget_exceeded` must win even if `has no free register` appears elsewhere
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "ode: t.ode: line 20: fn `f` uses 128 B of stack, exceeding explicit `stack 64`\n"
                "also, in fn `g`: `var y` has no free register",
                2,
            ),
            "stack_budget_exceeded",
        )
        # 4. `need spec` must classify as `spec_need_open` (never `arith_need_entail`)
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in rounds (t.ode:50, pc +0x58):\n  need spec\n  unproved specification goal: `f7(...) == f7(...)`",
                1,
            ),
            "spec_need_open",
        )
        # 5. `need compare` must classify as `arith_need_compare`
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in f (t.ode:12, pc +0x10):\n  need compare\n  cannot decide: is a equal to b, below it, or above it?",
                1,
            ),
            "arith_need_compare",
        )
        # 6. `run_cell` sets `stopped_reason` to `"passed"` on pass and `"max_rounds"` on exhaustion
        import threading
        from types import SimpleNamespace
        task = {
            "id": "t_sr", "entry_fn": "f", "spec_file": "paper/EXPERIMENTS/tasks/ct_count_spec.ode",
            "spec_basename": "ct_count_spec.ode", "task_summary": "s", "contract_header": "fn f()\n",
            "expected_contract_id": "a" * 52, "native_c": None,
        }
        orig_api, orig_tool, orig_v2, orig_nat, orig_adv, orig_cid = (
            run_suite.call_openrouter_hedged, run_suite.run_tool, run_suite.run_verify2_on_bundle,
            run_suite.run_native_test, run_suite.run_static_advise, run_suite.expected_contract_id_for,
        )
        try:
            args = SimpleNamespace(
                max_rounds=2, opt_rounds=0, max_usd=10.0, cell_timeout=0, max_tokens=4000,
                max_tokens_by_model={}, temperature=0.0, effort="low", api_timeout=30,
                provider_sort="throughput", slow_drop=0.0, stream=False, stall_timeout=0.0,
                hedge_after=0.0, max_truncations=2, run_id="ut_sr", x86_exec_script="", arm64_exec_script="",
            )
            run_suite.call_openrouter_hedged = lambda *a, **kw: ("```ode\nfn f() { return 0 }\n```", {"cost": 0.01, "finish_reason": "stop"}, 0.01)
            run_suite.expected_contract_id_for = lambda t, tgt: "a" * 52
            run_suite.run_verify2_on_bundle = lambda *a, **kw: (True, "shown", 0.01)
            run_suite.run_native_test = lambda *a, **kw: ("pass", "NATIVE_PASS")
            run_suite.run_static_advise = lambda *a, **kw: ("ok", {"cyc_per_b": None})

            # Exhaustion -> stopped_reason == "max_rounds"
            run_suite.run_tool = lambda cmd, work, extra_env=None: (1, "refused in f:\n  need spec", 0.01)
            with tempfile.TemporaryDirectory() as td:
                c_fail = run_suite.run_cell(
                    task, "m1", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2), arm="ode",
                )
            self.assertFalse(c_fail["strict_pass"])
            self.assertEqual(c_fail["stopped_reason"], "max_rounds")

            # Pass -> stopped_reason == "passed"
            def fake_pass(cmd, work, extra_env=None):
                if "pack" in cmd:
                    (work / "out.o").write_bytes(b"o")
                    (work / "out.proof").write_bytes(b"p")
                return 0, "VERDICT:           shown\nFUNCTIONS: 1\nINSTRUCTIONS: 10\nCODE_BYTES: 40\n", 0.01
            run_suite.run_tool = fake_pass
            with tempfile.TemporaryDirectory() as td:
                c_pass = run_suite.run_cell(
                    task, "m1", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2), arm="ode",
                )
            self.assertTrue(c_pass["strict_pass"])
            self.assertEqual(c_pass["stopped_reason"], "passed")
        finally:
            run_suite.call_openrouter_hedged = orig_api
            run_suite.run_tool = orig_tool
            run_suite.run_verify2_on_bundle = orig_v2
            run_suite.run_native_test = orig_nat
            run_suite.run_static_advise = orig_adv
            run_suite.expected_contract_id_for = orig_cid

    def test_25_experience_dir_loads_per_model_context_and_injects_prompt(self):
        with tempfile.TemporaryDirectory() as td:
            exp_dir = Path(td)
            pack = {
                "model": "openai/gpt-6.2-astra",
                "warmup_tasks": ["utf8_valid", "der_valid"],
                "field_notes": "Keep loop invariants tight; use `aligned(x, 4)` in `requires`.",
                "verified_examples": [
                    {"task": "utf8_valid", "target": "x86_64", "code": "fn utf8_valid() { return 1 }\n"},
                ],
            }
            (exp_dir / "gpt-6.2-astra.json").write_text(json.dumps(pack), encoding="utf-8")
            task = {
                "id": "ebpf", "entry_fn": "ebpf_run",
                "spec_file": "paper/EXPERIMENTS/tasks/ebpf_reference.ode",
                "spec_basename": "ebpf_spec.ode",
                "expected_contract_id": "a" * 52,
                "task_summary": "test ebpf", "contract_header": "fn ebpf_run()\n",
            }
            loaded = run_suite.load_experience_packs(exp_dir, ["openai/gpt-6.2-astra"], [task])
            self.assertIn("openai/gpt-6.2-astra", loaded)
            prompt = run_suite.build_initial_user_prompt(
                task, "x86_64", experience_text=loaded["openai/gpt-6.2-astra"]["prompt_section"]
            )
            self.assertIn("Prior Ode Experience", prompt)
            self.assertIn("Keep loop invariants tight", prompt)
            self.assertIn("fn utf8_valid()", prompt)

    def test_26_experience_dir_refuses_task_or_spec_leakage(self):
        task = {
            "id": "poly1305_mac", "entry_fn": "poly1305_mac",
            "spec_file": "paper/EXPERIMENTS/tasks/poly1305_mac_spec.ode",
            "spec_basename": "poly1305_mac_spec.ode",
            "task_summary": "poly", "contract_header": "fn poly1305_mac()\n",
        }
        with tempfile.TemporaryDirectory() as td:
            exp_dir = Path(td)
            # Case A: warmup task overlaps eval task id
            bad_a = {
                "model": "openai/gpt-6.2-astra",
                "warmup_tasks": ["utf8_valid", "poly1305_mac"],
                "field_notes": "notes",
                "verified_examples": [],
            }
            (exp_dir / "gpt-6.2-astra.json").write_text(json.dumps(bad_a), encoding="utf-8")
            with self.assertRaises(SystemExit) as ctx_a:
                run_suite.load_experience_packs(exp_dir, ["openai/gpt-6.2-astra"], [task])
            self.assertIn("leakage", str(ctx_a.exception).lower())

            # Case B: eval entry_fn or spec_basename leaked into field notes
            bad_b = {
                "model": "openai/gpt-6.2-astra",
                "warmup_tasks": ["utf8_valid"],
                "field_notes": "When implementing poly1305_mac_spec.ode do X.",
                "verified_examples": [],
            }
            (exp_dir / "gpt-6.2-astra.json").write_text(json.dumps(bad_b), encoding="utf-8")
            with self.assertRaises(SystemExit) as ctx_b:
                run_suite.load_experience_packs(exp_dir, ["openai/gpt-6.2-astra"], [task])
            self.assertIn("leakage", str(ctx_b.exception).lower())

    def test_27_v37_fast_and_warmup_presets_are_disjoint_and_valid(self):
        _, v37 = run_suite.load_preset("hl-default-v37-fast")
        _, warm = run_suite.load_preset("hl-experienced-warmup-v1")
        self.assertEqual(len(v37["models"]), 3)
        self.assertEqual(v37["models"], warm["models"])
        self.assertEqual(len(v37["tasks"]), 13)
        self.assertEqual(len(warm["tasks"]), 4)
        self.assertEqual(set(v37["tasks"]) & set(warm["tasks"]), set())
        self.assertNotIn("amazon/ergo-1.0", v37["models"])
        _, ev3 = run_suite.load_preset("hl-experienced-v3-fast")
        _, wv3 = run_suite.load_preset("hl-experienced-warmup-v3")
        self.assertEqual(ev3["models"], ["openai/gpt-6.2-sol", "qwen/qwen4-max", "anthropic/claude-haiku-5.5"])
        self.assertEqual(len(ev3["tasks"]), 14)
        self.assertIn("siphash24", ev3["tasks"])
        self.assertEqual(wv3["models"], ["openai/gpt-6.2-sol", "qwen/qwen4-max"])
        self.assertEqual(set(ev3["tasks"]) & set(wv3["tasks"]), set())

    def test_28_straight_line_cyc_per_b_suppresses_callees_and_multi_fn(self):
        """Straight-line `whole_sim / input_bytes_per_call` must NEVER be emitted when:
        (a) `whole_sim` excludes callees, (b) `advise` reports multiple functions (a tiny helper
        must never be divided by the entry function's input bytes), or (c) loops existed but were
        filtered out because they call helpers."""
        # Case A: single-fn whole_sim that excludes callees -> cyc_per_b must be None
        adv_excl = (
            "  code:   18 instructions, 72 bytes, 2 i-cache line(s) (64 B/line)\n"
            "  sim:    pipeline sim ~10.3 cyc/call (bottleneck: alu, 18 fe uops, 0 elim, excludes 4 callee(s))\n"
        )
        m_a = run_suite.parse_advise_metrics(adv_excl, "arm64", input_bytes_per_call=16)
        self.assertIsNone(m_a["cyc_per_b"])
        self.assertIsNone(m_a["hot_loop"])

        # Case B: multi-function advise report where a 2-insn helper has whole_sim (~0.7 cyc/call)
        # and the entry function has a loop calling helpers -> must NOT produce 0.0027 cyc/B!
        adv_multi = (
            "  code:   2 instructions, 8 bytes, 1 i-cache line(s) (64 B/line)\n"
            "  sim:    pipeline sim ~0.7 cyc/call (bottleneck: frontend, 2 fe uops, 0 elim)\n"
            "  code:   80 instructions, 320 bytes, 5 i-cache line(s) (64 B/line)\n"
            "  loop 0: +0x10..+0x90 — 40 ins, 160 B, 3 i-cache line(s), >= 12.0 cyc/iter (alu) | "
            "pipeline sim ~15.00 cyc/iter (alu, 0 fused, across 1 load(s)/1 B, excludes 3 callee(s))\n"
        )
        m_b = run_suite.parse_advise_metrics(adv_multi, "arm64", input_bytes_per_call=256)
        self.assertIsNone(m_b["cyc_per_b"])
        self.assertIsNone(m_b["hot_loop"])

        # Case C: advice.estimate.format_report prints `excludes N callee(s)` on whole_sim when calls exist
        sys.path.insert(0, str(run_suite.ROOT / "advice"))
        import estimate
        rep = {
            "target": "arm64", "arch": "apple_m", "arch_name": "Apple M", "line_bytes": 64,
            "page_bytes": 16384, "code_bytes": 16, "icache_lines": 1, "frame_bytes": 0,
            "memory_footprint": None,
            "whole": {"instructions": 4, "compute_lower_bound": 2.0, "limiting": "alu",
                      "critical_path": 2.0, "frontend_issue": 1.0, "uops": 4.0, "distinct_gpr": 2, "distinct_vec": 0},
            "whole_sim": {"cycles_per_iter": 3.0, "bottleneck": "alu", "fe_uops": 4, "eliminated_moves": 0, "port_utilization": {}},
            "whole_call_count": 2,
            "whole_all_archs": None, "hints": [], "paths": None, "loops": [],
        }
        txt = estimate.format_report("wrapper", rep)
        self.assertIn("excludes 2 callee(s)", txt)

    def test_29_classify_failure_v38_forensic_buckets(self):
        """`classify_failure` routes v38 forensic diagnostics out of `other` into exact buckets."""
        self.assertEqual(
            run_suite.classify_failure("pack", "refused in f (t.ode:10):\n  need shift\n  cannot show ...", 1),
            "arith_need_entail",
        )
        self.assertEqual(
            run_suite.classify_failure("pack", "refused in f (t.ode:10):\n  need same\n  cannot show ...", 1),
            "arith_need_entail",
        )
        self.assertEqual(
            run_suite.classify_failure("pack", "refused: a place: a byte of the run is not known written", 1),
            "place_error",
        )
        self.assertEqual(
            run_suite.classify_failure("pack", "refused: definitions opened one inside another, too many deep", 1),
            "spec_depth_limit",
        )
        self.assertEqual(
            run_suite.classify_failure("pack", "ode: t.ode: line 5: calls `spec.foo`, which is a specification `def`", 2),
            "compile_or_parse_error",
        )

    def test_30_qwen_payload_honors_effort(self):
        """`qwen/*` honors `effort` / `effort_by_model` (including `"none"`) instead of hardcoding `max_tokens: 8192`."""
        msgs = [{"role": "user", "content": "hi"}]
        p_none = run_suite._build_openrouter_payload("qwen/qwen4-max", msgs, max_tokens=32768, effort="none")
        self.assertEqual(p_none["reasoning"], {"effort": "none"})
        p_low = run_suite._build_openrouter_payload("qwen/qwen4-max", msgs, max_tokens=32768, effort="low")
        self.assertEqual(p_low["reasoning"], {"effort": "low"})

    def test_31_crucible10_step45_classifiers_gate_workers_and_history(self):
        """Crucible 10 Steps 4-5 fixes: classifiers, strict native gate, worker preset, LPT, and compact history."""
        cf = run_suite.classify_failure
        self.assertEqual(cf("pack", "ode: function `x25519` not found in x.ode", 2), "entry_missing")
        self.assertEqual(cf("pack", "refused in f (a.ode:10):\n  a list is expected", 1), "spec_fact_form")
        self.assertEqual(cf("pack", "refused in f (a.ode:10):\n  lt or ge is expected", 1), "proof_step_mismatch")
        self.assertEqual(cf("pack", "refused in f (a.ode:10):\n  no rule for >>", 1), "spec_unsupported_op")
        self.assertEqual(cf("pack", "refused in f (a.ode:10):\n  a place says what is written, not ...", 1), "place_error")
        self.assertEqual(cf("pack", "refused in f (a.ode:10):\n  local buffer store at non-const idx", 1), "place_error")
        self.assertEqual(cf("pack", "refused in f (a.ode:10):\n  writes dst is not one run", 1), "call_write_contract")
        self.assertEqual(cf("pack", "refused in f (a.ode:10):\n  what a called function ensures...", 1), "call_contract_args")
        # Proof refusal containing `line N:` MUST NOT fall through to compile_or_parse_error!
        self.assertNotEqual(
            cf("pack", "refused in validate_frame (f.ode:434, line 434: bl payload_checksum):\n  a called function is given a run", 1),
            "compile_or_parse_error",
        )
        # Worker preset resolution & LPT weights
        self.assertEqual(run_suite._resolve_workers_arg(None, {"workers": 12}), 12)
        self.assertEqual(run_suite._resolve_workers_arg(0, {"workers": 12}), 0)
        self.assertEqual(run_suite._resolve_workers_arg(4, {"workers": 12}), 4)
        self.assertEqual(run_suite._resolve_workers_arg(None, {}), 0)
        self.assertGreater(run_suite._LPT_TASK_WEIGHT["zstd_huffman_literals"], 80)
        self.assertGreater(run_suite._LPT_TASK_WEIGHT["x25519"], 80)
        # Usage details & transport error classifier
        self.assertEqual(
            run_suite._extract_usage_details({
                "completion_tokens_details": {"reasoning_tokens": 1234},
                "prompt_tokens_details": {"cached_tokens": 9000},
            }),
            (1234, 9000),
        )
        self.assertTrue(run_suite._is_native_transport_error("relay timed out after 10 attempts"))
        self.assertFalse(run_suite._is_native_transport_error("NATIVE_FAIL vector 3 mismatch"))

        import threading, time, types
        # Strict native gate: dual-verified + transport_error MUST NOT set strict_pass, MUST persist .o/.proof,
        # and MUST release gen_sem before waiting on slow native execution!
        orig_api, orig_tool = run_suite.call_openrouter, run_suite.run_tool
        orig_v2, orig_nat = run_suite.run_verify2_on_bundle, run_suite.run_native_test
        orig_exp, orig_adv = run_suite.expected_contract_id_for, run_suite.run_static_advise
        adv_calls = [0]
        sem_released_before_native = [False]
        gen_sem = threading.BoundedSemaphore(1)
        try:
            task = json.loads((run_suite.TASKS_DIR / "der_valid.json").read_text(encoding="utf-8"))
            args = types.SimpleNamespace(
                run_id="t31", max_rounds=3, opt_rounds=0, max_truncations=2, cell_timeout=0,
                max_tokens=4096, effort="medium", api_timeout=30, temperature=0.2,
                max_usd=10.0, x86_exec_script="", arm64_exec_script="",
                history_mode="latest",
            )
            run_suite.expected_contract_id_for = lambda t, tgt: "a" * 52
            run_suite.call_openrouter = lambda *a, **kw: (
                "```ode\nfn der_valid() {}\n```",
                {"cost": 0.01, "prompt_tokens": 100, "completion_tokens": 50,
                 "completion_tokens_details": {"reasoning_tokens": 10},
                 "prompt_tokens_details": {"cached_tokens": 80}},
                0.05,
            )
            def fake_tool(cmd, work, extra_env=None):
                if "pack" in cmd:
                    (work / "out.o").write_bytes(b"OBJ")
                    (work / "out.proof").write_bytes(b"PRF")
                    return 0, "ok", 0.01
                return 0, "VERDICT:           shown\nCOVERAGE: 100% (1 functions, 5 instructions, 20/20 B)\n", 0.01
            run_suite.run_tool = fake_tool
            run_suite.run_verify2_on_bundle = lambda *a, **kw: (True, "shown", 0.01)
            def fake_nat(*a, **kw):
                # Wait briefly so audit+v2 finish and release gen_sem
                time.sleep(0.05)
                if gen_sem.acquire(blocking=False):
                    sem_released_before_native[0] = True
                    gen_sem.release()
                return "transport_error", "relay timed out"
            run_suite.run_native_test = fake_nat
            def fake_adv(*a, **kw):
                adv_calls[0] += 1
                return "adv", {"cyc_per_b": 1.0}
            run_suite.run_static_advise = fake_adv
            with tempfile.TemporaryDirectory() as td:
                td_p = Path(td)
                c = run_suite.run_cell(
                    task, "m1", "arm64", args, "k",
                    run_suite.BudgetGuard(10.0), td_p, threading.BoundedSemaphore(2),
                    arm="exp_prompt", gen_sem=gen_sem,
                )
                self.assertTrue(c["dual_verified"])
                self.assertFalse(c["strict_pass"])
                self.assertEqual(c["native_status"], "transport_error")
                self.assertEqual(c["stopped_reason"], "native_transport_error")
                self.assertEqual(adv_calls[0], 0)
                self.assertTrue(sem_released_before_native[0])
                self.assertEqual(c["rounds"][0]["reasoning_tokens"], 10)
                self.assertEqual(c["rounds"][0]["cached_tokens"], 80)
                self.assertGreaterEqual(c["wall_elapsed_s"], 0.0)
                self.assertTrue((td_p / f"{c['cell_id']}.o").is_file())
                self.assertTrue((td_p / f"{c['cell_id']}.proof").is_file())
        finally:
            run_suite.call_openrouter, run_suite.run_tool = orig_api, orig_tool
            run_suite.run_verify2_on_bundle, run_suite.run_native_test = orig_v2, orig_nat
            run_suite.expected_contract_id_for, run_suite.run_static_advise = orig_exp, orig_adv

    def test_32_audit_refusal_keeps_gen_sem_and_none_verify2_not_dual_ok(self):
        """Audit refusal MUST keep gen_sem for repair rounds, and verify2=None MUST NOT count as dual_ok."""
        import threading, types
        orig_api, orig_tool = run_suite.call_openrouter, run_suite.run_tool
        orig_v2, orig_nat = run_suite.run_verify2_on_bundle, run_suite.run_native_test
        orig_exp, orig_adv = run_suite.expected_contract_id_for, run_suite.run_static_advise
        sem_held_on_round2 = [False]
        call_n = [0]
        gen_sem = threading.BoundedSemaphore(1)
        try:
            task = json.loads((run_suite.TASKS_DIR / "der_valid.json").read_text(encoding="utf-8"))
            args = types.SimpleNamespace(
                run_id="t32", max_rounds=2, opt_rounds=0, max_truncations=2, cell_timeout=0,
                max_tokens=4096, effort="medium", api_timeout=30, temperature=0.2,
                x86_exec_script="", arm64_exec_script="", no_verify2=False,
                experience_mode="none", hedge_after=0,
            )
            run_suite.expected_contract_id_for = lambda t, tgt: "a" * 52
            def fake_api(*a, **kw):
                call_n[0] += 1
                if call_n[0] == 2:
                    # Must NOT be able to acquire gen_sem because round 1 audit refused and kept the permit!
                    if not gen_sem.acquire(blocking=False):
                        sem_held_on_round2[0] = True
                    else:
                        gen_sem.release()
                return (
                    "```ode\nfn der_valid(a: n bytes, n: u64) -> u64\n  returns 0\n{\n  return 0\n}\n```",
                    {"prompt_tokens": 50, "completion_tokens": 20, "cost_usd": 0.001, "finish_reason": "stop"},
                    0.01,
                )
            run_suite.call_openrouter = fake_api
            def fake_tool(cmd, work, extra_env=None):
                if "pack" in cmd:
                    (work / "out.o").write_bytes(b"OBJ")
                    (work / "out.proof").write_bytes(b"PRF")
                    return 0, "ok", 0.01
                if call_n[0] == 1:
                    return 1, "VERDICT:           refused\ncontract mismatch\n", 0.01
                return 0, "VERDICT:           shown\nCOVERAGE: 100% (1 functions, 5 instructions, 20/20 B)\n", 0.01
            run_suite.run_tool = fake_tool
            # Return None (verify2 failed to produce True) on round 2: must NOT set dual_verified or strict_pass!
            run_suite.run_verify2_on_bundle = lambda *a, **kw: (None, "unavailable", 0.01)
            run_suite.run_native_test = lambda *a, **kw: ("pass", "NATIVE_PASS 1/1")
            run_suite.run_static_advise = lambda *a, **kw: ("", None)
            with tempfile.TemporaryDirectory() as td:
                c = run_suite.run_cell(
                    task, "m1", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2),
                    arm="exp_prompt", gen_sem=gen_sem,
                )
                self.assertTrue(sem_held_on_round2[0], "gen_sem was leaked before round-2 repair after audit refusal")
                self.assertFalse(c["dual_verified"], "verify2_pass=None must NOT count as dual_verified")
                self.assertFalse(c["strict_pass"], "verify2_pass=None must NOT pass strict gate")
        finally:
            run_suite.call_openrouter, run_suite.run_tool = orig_api, orig_tool
            run_suite.run_verify2_on_bundle, run_suite.run_native_test = orig_v2, orig_nat
            run_suite.expected_contract_id_for, run_suite.run_static_advise = orig_exp, orig_adv

    def test_33_prose_no_candidate_skipped_native_and_other_classifiers(self):
        """Prose-only replies MUST record `no_candidate` without calling pack; skipped native MUST NOT pass when harness exists; `other` classifiers cover all 4 patterns."""
        import threading, types
        self.assertEqual(run_suite.classify_failure("pack", "refused: a use of a definition can only be said to be equal to a number", 1), "spec_fact_form")
        self.assertEqual(run_suite.classify_failure("pack", "refused: a fact that is no comparison", 1), "spec_fact_form")
        self.assertEqual(run_suite.classify_failure("pack", "refused: the name scalar stands for nothing here", 1), "spec_name_scope")
        self.assertEqual(run_suite.classify_failure("pack", "statement: clear_bytes: writable byte output `dst: n bytes` must have a fixed literal byte count", 1), "compile_or_parse_error")
        self.assertFalse(run_suite.has_ode_declaration("I cannot submit valid code right now.\nHere is my diagnosis."))
        self.assertFalse(run_suite.has_ode_declaration("use a helper to simplify the loop."))
        self.assertTrue(run_suite.has_ode_declaration('use h = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"\n'))
        self.assertTrue(run_suite.has_ode_declaration("fn der_valid(a: n bytes, n: u64) -> u64\n  returns 0\n{\n  return 0\n}\n"))

        orig_api, orig_tool = run_suite.call_openrouter, run_suite.run_tool
        orig_v2, orig_nat = run_suite.run_verify2_on_bundle, run_suite.run_native_test
        orig_exp, orig_adv = run_suite.expected_contract_id_for, run_suite.run_static_advise
        pack_calls = [0]
        call_n = [0]
        try:
            task = json.loads((run_suite.TASKS_DIR / "der_valid.json").read_text(encoding="utf-8"))
            args = types.SimpleNamespace(
                run_id="t33", max_rounds=2, opt_rounds=0, max_truncations=2, cell_timeout=0,
                max_tokens=4096, effort="medium", api_timeout=30, temperature=0.2,
                x86_exec_script="", arm64_exec_script="", no_verify2=False,
                experience_mode="none", hedge_after=0,
            )
            run_suite.expected_contract_id_for = lambda t, tgt: "a" * 52
            def fake_api(*a, **kw):
                call_n[0] += 1
                if call_n[0] == 1:
                    return (
                        "I cannot fix this right now. Here is why the proof failed.",
                        {"prompt_tokens": 50, "completion_tokens": 20, "cost_usd": 0.001, "finish_reason": "stop"},
                        0.01,
                    )
                return (
                    "```ode\nfn der_valid(a: n bytes, n: u64) -> u64\n  returns 0\n{\n  return 0\n}\n```",
                    {"prompt_tokens": 50, "completion_tokens": 20, "cost_usd": 0.001, "finish_reason": "stop"},
                    0.01,
                )
            run_suite.call_openrouter = fake_api
            def fake_tool(cmd, work, extra_env=None):
                if "pack" in cmd:
                    pack_calls[0] += 1
                    (work / "out.o").write_bytes(b"OBJ")
                    (work / "out.proof").write_bytes(b"PRF")
                    return 0, "ok", 0.01
                return 0, "VERDICT:           shown\nCOVERAGE: 100% (1 functions, 5 instructions, 20/20 B)\n", 0.01
            run_suite.run_tool = fake_tool
            run_suite.run_verify2_on_bundle = lambda *a, **kw: (True, "shown", 0.01)
            run_suite.run_native_test = lambda *a, **kw: ("skipped", "no x86_64 native runner configured")
            run_suite.run_static_advise = lambda *a, **kw: ("", None)
            with tempfile.TemporaryDirectory() as td:
                c = run_suite.run_cell(
                    task, "m1", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2),
                    arm="exp_prompt",
                )
                self.assertEqual(pack_calls[0], 1, "prose-only R1 must not invoke pack")
                self.assertEqual(c["rounds"][0]["category"], "no_candidate")
                self.assertTrue((Path(td) / f"{c['cell_id']}.r1.raw.txt").is_file())
                # R2 had native_status='skipped' even though der_valid has a native_harness -> MUST NOT pass strict gate!
                self.assertTrue(c["dual_verified"])
                self.assertFalse(c["strict_pass"], "native_status='skipped' must not pass strict gate when harness exists")
        finally:
            run_suite.call_openrouter, run_suite.run_tool = orig_api, orig_tool
            run_suite.run_verify2_on_bundle, run_suite.run_native_test = orig_v2, orig_nat
            run_suite.expected_contract_id_for, run_suite.run_static_advise = orig_exp, orig_adv

    def test_34_target_filtered_experience_and_latest_history_compaction(self):
        """Target-filtered experience views must exclude opposite-ISA examples, encourage batched LOAD,
        and `history_mode='latest'` must compact R1 prose + truncation turns cleanly."""
        pack = {
            "warmup_tasks": ["der_valid", "blake3_compress_4way"],
            "notes": "Always put below N on helper returns.",
            "examples": [
                {"task": "der_valid", "target": "x86_64", "code": "fn der_x() -> u64 { return 0 }"},
                {"task": "der_valid", "target": "arm64", "code": "fn der_a() -> u64 { return 0 }"},
            ],
        }
        p_arm, sl_arm, files_arm = run_suite.build_target_experience_views(pack, "arm64")
        self.assertIn("examples/der_valid__arm64.ode", files_arm)
        self.assertNotIn("examples/der_valid__x86_64.ode", files_arm)
        self.assertIn("field_notes.md", files_arm)
        self.assertIn("der_a", p_arm)
        self.assertNotIn("der_x", p_arm)
        self.assertNotIn("You may also skip loading", sl_arm)
        self.assertIn("LOAD field_notes.md", sl_arm)

        p_x86, _sl_x86, files_x86 = run_suite.build_target_experience_views(pack, "x86_64")
        self.assertIn("examples/der_valid__x86_64.ode", files_x86)
        self.assertNotIn("examples/der_valid__arm64.ode", files_x86)
        self.assertIn("der_x", p_x86)
        self.assertNotIn("der_a", p_x86)

        # Verify history_mode='latest' compacts R1 raw prose AND keeps message count bounded across R1..R3
        import threading, types
        seen_msg_lens = []
        seen_r2_msgs = []
        orig_api, orig_tool = run_suite.call_openrouter, run_suite.run_tool
        orig_exp, orig_adv = run_suite.expected_contract_id_for, run_suite.run_static_advise
        try:
            task = json.loads((run_suite.TASKS_DIR / "der_valid.json").read_text(encoding="utf-8"))
            args = types.SimpleNamespace(
                run_id="t34", max_rounds=3, opt_rounds=0, max_truncations=2, cell_timeout=0,
                max_tokens=4096, effort="low", api_timeout=60, temperature=0.2,
                provider_sort="throughput", hedge_after=0.0, stream=False, stall_timeout=0.0,
                history_mode="latest", verifier="odeverify", x86_exec_script="", arm64_exec_script="",
                no_verify2=False, experience_mode="none", max_tokens_by_model={}, effort_by_model={},
            )
            run_suite.expected_contract_id_for = lambda *a, **kw: "a" * 52
            run_suite.run_static_advise = lambda *a, **kw: ("", None)
            def fake_api(model, messages, api_key, **kw):
                seen_msg_lens.append(len(messages))
                if len(seen_msg_lens) == 2:
                    seen_r2_msgs.extend(m["content"] for m in messages)
                prose_pad = "VERY_LONG_PROSE_FILLER " * 40
                return (
                    f"{prose_pad}\n```ode\nfn der_valid(a: n bytes, n: u64) -> u64\n  returns 0\n{{\n  return 0\n}}\n```",
                    {"prompt_tokens": 50, "completion_tokens": 20, "cost_usd": 0.001, "finish_reason": "stop"},
                    0.01,
                )
            run_suite.call_openrouter = fake_api
            run_suite.run_tool = lambda cmd, work, extra_env=None: (1, "refused: arith: need entail: 1 <= 0", 0.01)
            with tempfile.TemporaryDirectory() as td:
                run_suite.run_cell(
                    task, "m1", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2),
                    arm="exp_prompt",
                )
            # R1=2 msgs (sys+user), R2=4 msgs (sys+user+clean_ode+diag), R3=5 msgs (+1-line summary) — never grows linearly!
            self.assertEqual(seen_msg_lens, [2, 4, 5])
            self.assertFalse(any("VERY_LONG_PROSE_FILLER" in m for m in seen_r2_msgs), "R1 raw prose must be stripped in latest mode")
        finally:
            run_suite.call_openrouter, run_suite.run_tool = orig_api, orig_tool
            run_suite.expected_contract_id_for, run_suite.run_static_advise = orig_exp, orig_adv

    def test_35_c12_step45_primary_classifier_lpt_and_write_perm(self):
        """Primary `also, in fn` stripping, write-permission/local-buf split, proof_step_mismatch, and Haiku LPT weight."""
        # Primary compile error must NOT be masked by secondary `also, in fn` reg-alloc error
        mixed = (
            "t.ode: line 12: scalar multiplication requires a constant factor\n"
            "\nalso, in fn `entry`: function `entry` has no free register\n"
        )
        self.assertEqual(run_suite.classify_failure("pack", mixed, 1), "compile_or_parse_error")
        # Write-permission refusal: local buf hint -> place_error; bare refusal -> write_permission_error
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused: a write to a run given only to read, or to no run given\nhint: local buffer stores require a constant offset",
                1,
            ),
            "place_error",
        )
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused: a write to a run given only to read, or to no run given",
                1,
            ),
            "write_permission_error",
        )
        # Proof-item mismatch has its own accurate bucket (not spec_unsupported_op)
        self.assertEqual(
            run_suite.classify_failure("pack", "refused: lt or ge is expected", 1),
            "proof_step_mismatch",
        )
        # Haiku must not be scheduled dead last behind Astra/Sol
        self.assertGreater(
            run_suite._LPT_MODEL_WEIGHT["anthropic/claude-haiku-5.5"],
            run_suite._LPT_MODEL_WEIGHT["openai/gpt-6.2-astra"],
        )

    def test_36_c13_step45_classifier_effort_stepdown_and_postmortem_log(self):
        """Crucible 13 Step 4-5 fixes: call_write_contract classifier, list-form spec_fact_form, reasoning-only effort step-down, pack_queue_s telemetry, and parent run.log lookup."""
        import threading, types
        import crucible_postmortem as pm
        # 1. Sole Crucible 13 `other` diagnostic (`writes a run of bytes for its caller and does more`) -> `call_write_contract`
        c13_r3 = (
            "refused in zstd_frame_decode (zstd_frame_decode.ode:355, pc +0x80):\n"
            "  refused: a called function that writes a run of bytes for its caller and does more\n"
            "  hint: make the byte-writing helper return `void`\n"
        )
        self.assertEqual(run_suite.classify_failure("pack", c13_r3, 1), "call_write_contract")
        # 2. `a list is expected` classifies as `spec_fact_form` (not `spec_unsupported_op`)
        self.assertEqual(run_suite.classify_failure("pack", "refused: a list is expected\n", 1), "spec_fact_form")
        # 3. Reasoning-only truncation steps down `effort` (`medium -> low`) on retry and records `pack_queue_s`
        orig_api, orig_tool = run_suite.call_openrouter, run_suite.run_tool
        orig_v2, orig_nat = run_suite.run_verify2_on_bundle, run_suite.run_native_test
        orig_exp, orig_adv = run_suite.expected_contract_id_for, run_suite.run_static_advise
        seen_efforts = []
        try:
            task = json.loads((run_suite.TASKS_DIR / "der_valid.json").read_text(encoding="utf-8"))
            args = types.SimpleNamespace(
                run_id="t36", max_rounds=2, opt_rounds=0, max_truncations=2, cell_timeout=0,
                max_tokens=4096, effort="medium", effort_by_model={}, api_timeout=30, temperature=0.2,
                x86_exec_script="", arm64_exec_script="", no_verify2=False,
                experience_mode="none", hedge_after=0,
            )
            run_suite.expected_contract_id_for = lambda t, tgt: "a" * 52
            def fake_api(model, messages, api_key, **kw):
                seen_efforts.append(kw.get("effort"))
                if len(seen_efforts) == 1:
                    return (
                        "",
                        {
                            "prompt_tokens": 100, "completion_tokens": 4096,
                            "completion_tokens_details": {"reasoning_tokens": 4096},
                            "cost": 0.01, "finish_reason": "length",
                        },
                        0.05,
                    )
                return (
                    "```ode\nfn der_valid(a: n bytes, n: u64) -> u64\n  returns 0\n{\n  return 0\n}\n```",
                    {"prompt_tokens": 100, "completion_tokens": 50, "cost": 0.01, "finish_reason": "stop"},
                    0.02,
                )
            run_suite.call_openrouter = fake_api
            def fake_tool(cmd, work, extra_env=None):
                if "pack" in cmd:
                    return 1, "refused: a list is expected\n", 0.03
                return 1, "err", 0.01
            run_suite.run_tool = fake_tool
            run_suite.run_verify2_on_bundle = lambda *a, **kw: (True, "shown", 0.01)
            run_suite.run_native_test = lambda *a, **kw: ("skipped", "no runner")
            run_suite.run_static_advise = lambda *a, **kw: ("", None)
            with tempfile.TemporaryDirectory() as td:
                c = run_suite.run_cell(
                    task, "anthropic/claude-haiku-5.5", "x86_64", args, "k",
                    run_suite.BudgetGuard(10.0), Path(td), threading.BoundedSemaphore(2),
                    arm="exp_prompt",
                )
                self.assertEqual(seen_efforts, ["medium", "low"])
                self.assertEqual(c["rounds"][0]["next_effort"], "low")
                self.assertIn("pack_queue_s", c["rounds"][1])
                self.assertIn("pack_exec_s", c["rounds"][1])
        finally:
            run_suite.call_openrouter, run_suite.run_tool = orig_api, orig_tool
            run_suite.run_verify2_on_bundle, run_suite.run_native_test = orig_v2, orig_nat
            run_suite.expected_contract_id_for, run_suite.run_static_advise = orig_exp, orig_adv
        # 4. PostmortemToolset finds `run.log` in `run_dir.parent` while preserving path jail
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            out_sub = root / "out"
            out_sub.mkdir()
            (root / "run.log").write_text("[preflight] ok\n", encoding="utf-8")
            ts = pm.PostmortemToolset(run_suite.ROOT, out_sub, allow_repro=False)
            res_ok = ts._read_file("run_dir", "run.log", 1, 10)
            self.assertIn("[preflight] ok", res_ok)
            with self.assertRaises(ValueError):
                ts._safe_path("run_dir", "../run.log")

    def test_crucible14_classifier_and_prompt_rules(self):
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in foo: a read that is neither of the frame nor of a run given",
                1,
            ),
            "place_error",
        )
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "foo.ode: line 10: `fn bar`: unsupported return type `4 u64` (expected u64, u32, u8, number, or void)",
                1,
            ),
            "compile_or_parse_error",
        )
        self.assertIn("contracted helper `fn`s", run_suite.SYSTEM_PROMPT)

    def test_crucible15_classifier_prompt_lpt_and_reasoning_share(self):
        # 1. Exact C15 `other_d8a77cb4` diag -> `spec_operand_kind` (not `other`!)
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in bit_of (x25519.ode:8, pc +0x10):\n"
                "  refused: a byte of what is no run of bytes\n"
                "also, other functions in this file also fail proof:\n"
                "  - fn `x25519`: values kept out of the trace\n",
                1,
            ),
            "spec_operand_kind",
        )
        # 2. Exact C15 `calling_syntax_error_5af3b2c9` diag -> `compile_or_parse_error` (not `calling_syntax_error`!)
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "ode: cand.ode: line 104: malformed `writes` clause — expected `=` after `wt[.. k]` (got `{`)",
                1,
            ),
            "compile_or_parse_error",
        )
        # 3. SYSTEM_PROMPT tells the model the harness runs verification tools automatically
        self.assertIn("do not withhold code in prose", run_suite.SYSTEM_PROMPT)
        # 4. LPT weight schedules slower `gpt-6.2-sol` ahead of `gpt-6.2-astra`
        self.assertGreater(
            run_suite._LPT_MODEL_WEIGHT["openai/gpt-6.2-sol"],
            run_suite._LPT_MODEL_WEIGHT["openai/gpt-6.2-astra"],
        )
        # 5. Reasoning-share step-down triggers at >=85% reasoning, never at 0 reasoning tokens
        self.assertTrue(run_suite._is_heavy_reasoning(31589, 32768, 32768))
        self.assertFalse(run_suite._is_heavy_reasoning(0, 1, 32768))
        self.assertFalse(run_suite._is_heavy_reasoning(1000, 32768, 32768))

    def test_crucible16_classifier_other_eliminations_and_load_prompt(self):
        # 1. Exact C16 `other_1d00bced` -> `call_write_contract`
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in make_starts (huff.ode:238, pc +0x44):\n"
                "  refused: a called function is given to write what is not whole words of a run this function may write\n",
                1,
            ),
            "call_write_contract",
        )
        # 2. Exact C16 `other_b26baa6e` -> `word_vector_rule`
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in clear_output (zfd.ode:358, pc +0x20):\n"
                "  refused: sixteen bytes at a place of a run that is no number\n",
                1,
            ),
            "word_vector_rule",
        )
        # 3. SYSTEM_PROMPT explicitly preserves optional `LOAD` turns for self-load arms
        self.assertIn("except on an optional `LOAD` turn", run_suite.SYSTEM_PROMPT)

    def test_crucible17_sse_telemetry_wall_s_and_late_load_guard(self):
        import io
        # 1. `_read_sse_response` records `ttfb_s`, `first_reasoning_s`, `first_content_s`, `provider_name`
        sse_lines = [
            b'data: {"provider":"DeepInfra","choices":[{"delta":{"reasoning":"think"}}]}\n',
            b'data: {"provider":"DeepInfra","choices":[{"delta":{"content":"hi"},"finish_reason":"stop"}],"usage":{"prompt_tokens":5,"completion_tokens":2}}\n',
            b'data: [DONE]\n',
        ]
        class _FakeResp:
            def __init__(self, lines):
                self._it = iter(lines)
            def readline(self):
                return next(self._it, b"")
            def close(self):
                pass
        txt, usage = run_suite._read_sse_response(_FakeResp(sse_lines), max_wait_s=10.0)
        self.assertEqual(txt, "hi")
        self.assertEqual(usage.get("provider_name"), "DeepInfra")
        self.assertIsNotNone(usage.get("ttfb_s"))
        self.assertIsNotNone(usage.get("first_reasoning_s"))
        self.assertIsNotNone(usage.get("first_content_s"))

        # 2. `write_results` persists `wall_s` cleanly in summary JSON
        with tempfile.TemporaryDirectory() as td:
            old_dir = run_suite.EXP_DIR
            try:
                run_suite.EXP_DIR = Path(td)
                jp, _mp = run_suite.write_results(
                    "test_wall_s", "deadbeef",
                    [{"id": "t1", "title": "T1"}], ["openai/gpt-6.2-sol"], ["x86_64"],
                    [{
                        "task": "t1", "model": "openai/gpt-6.2-sol", "target": "x86_64", "arm": None,
                        "strict_pass": False, "dual_verified": False, "verify2_pass": None,
                        "native_status": "not_run", "native_detail": "", "final_metrics": None, "contract_id": None, "rounds_to_pass": None,
                        "total_cost_usd": 0.01, "total_api_s": 1.0, "total_tool_s": 0.5,
                        "rounds": [{"round": 1, "category": "compile_or_parse_error"}],
                    }],
                    None, expected_total=1, wall_s=123.456,
                )
                data = json.loads(jp.read_text(encoding="utf-8"))
                self.assertEqual(data["wall_s"], 123.46)
            finally:
                run_suite.EXP_DIR = old_dir

        # 3. Late `LOAD` guard: `base_prefix_len = len(messages)` is gated on `if rnum == 1:`
        src_rs = (HERE / "run_suite.py").read_text(encoding="utf-8")
        self.assertIn("if rnum == 1:\n                            base_prefix_len = len(messages)", src_rs)

    def test_crucible18_partial_trunc_stepdown_submitted_utc_and_selfload_model_id(self):
        import crucible_postmortem as pm
        # 1. `output_token_limit_partial` with heavy reasoning steps down effort (no `not has_entry` gate)
        src_rs = (HERE / "run_suite.py").read_text(encoding="utf-8")
        self.assertIn("heavy_reasoning = _is_heavy_reasoning(rtok, ctok_tot, eff_max_tokens)\n                if heavy_reasoning:", src_rs)
        self.assertNotIn("if not has_entry and heavy_reasoning:", src_rs)
        # 2. `submitted_utc` is recorded on every cell
        self.assertIn('"submitted_utc": submitted_utc or started', src_rs)
        # 3. `extract_selfload_audit` matches twins by full model ID and records `wall_s` separately
        sl = pm.extract_selfload_audit([
            (Path("a.json"), {
                "cell_id": "t__m__x86_64__exp_prompt", "task": "t", "model": "provA/m",
                "target": "x86_64", "arm": "exp_prompt", "strict_pass": True,
                "total_api_s": 100.0, "total_tool_s": 5.0, "wall_elapsed_s": 106.0,
            }),
            (Path("b.json"), {
                "cell_id": "t__m__x86_64__exp_selfload", "task": "t", "model": "provB/m",
                "target": "x86_64", "arm": "exp_selfload", "strict_pass": False,
                "total_api_s": 50.0, "total_tool_s": 2.0, "wall_elapsed_s": 53.0,
                "experience_loads": [{"files": ["field_notes.md"]}],
            }),
            (Path("c.json"), {
                "cell_id": "t__m__arm64__exp_prompt", "task": "t", "model": "provA/m",
                "target": "arm64", "arm": "exp_prompt", "strict_pass": False,
                "total_api_s": 90.0, "total_tool_s": 10.0, "wall_elapsed_s": 120.0,
            }),
            (Path("d.json"), {
                "cell_id": "t__m__arm64__exp_selfload", "task": "t", "model": "provA/m",
                "target": "arm64", "arm": "exp_selfload", "strict_pass": True,
                "total_api_s": 95.0, "total_tool_s": 10.0, "wall_elapsed_s": 106.0,
                "experience_loads": [{"files": ["field_notes.md"]}],
            }),
        ])
        # provA/m and provB/m on x86_64 must NOT cross-match; only provA/m arm64 matches!
        self.assertEqual(sl["matched_prompt_pairs"], 1)
        self.assertEqual(sl["selfload_faster_pairs"], 1)
        self.assertEqual(sl["selfload_mean_wall_s"], 106.0)
        self.assertEqual(sl["prompt_mean_wall_s"], 120.0)


if __name__ == "__main__":
    unittest.main()
