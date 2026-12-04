#!/usr/bin/env python3
"""Causal regression tests for prover sparse-row work accounting, quick refutation
bound, cross-retry work accumulation, and diagnostic demangling/hints."""
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LANG = os.path.join(ROOT, "lang")
KCHECK = os.path.join(ROOT, "kcheck")
for p in (HERE, LANG, KCHECK):
    if p not in sys.path:
        sys.path.insert(0, p)

import klin
import kprove
import ode_tool
import prove


class _FakeSession:
    """Minimal mock of `session.Session` emitting sparse `fs ` rows."""

    def __init__(self, reply_text):
        self.reply_text = reply_text
        self.calls = 0

    def ask(self, proof):
        self.calls += 1
        return self.reply_text

    def close(self):
        pass


class TestProverWorkAndDiag(unittest.TestCase):
    def test_01_sparse_fact_work_counted_and_enforced(self):
        """`Prover.ask` must count sparse `fs ` fact rows toward `fact_work` and enforce `max_fact_work`."""
        sparse_facts = "\n".join(f"fs 10 {i}:1" for i in range(500))
        reply = f"need entail\n{sparse_facts}\ngs 0 0:1\n"
        p = prove.Prover(
            "/dev/null", ["for h0"], "/dev/null",
            budget=100, max_fact_work=1200,
        )
        p.session = _FakeSession(reply)
        orig_exe = prove.session.EXE
        prove.session.EXE = __file__
        try:
            # First query: 500 sparse facts + 1 = 501 (< 1200)
            p.ask([])
            self.assertGreaterEqual(p.fact_work, 500, f"sparse `fs ` rows were not counted: fact_work={p.fact_work}")
            # Second query: >= 1002 (< 1200)
            p.ask(["r 0"])
            # Third query: >= 1503 (>= 1200) must deterministically raise GaveUp
            with self.assertRaises(prove.GaveUp) as ctx:
                p.ask(["r 0", "r 1"])
            self.assertIn("fact-inspection work steps", str(ctx.exception))
        finally:
            prove.session.EXE = orig_exe

    def test_02_quick_refutation_does_not_run_12k_fm(self):
        """`refutation(..., quick=True)` must not fall through into 12,000-step `kprove.derive`."""
        # Satisfiable 3-variable system so `kprove.derive(..., 600)` returns None and tests fallthrough.
        sys_rows = [
            klin.Lin([("v00001", 1), ("v00002", -1)], 5),
            klin.Lin([("v00002", 1), ("v00003", -1)], 5),
            klin.Lin([("v00003", 1), ("v00001", -1)], 5),
            klin.Lin([("v00001", 1)], 10),
        ]
        seen_limits = []
        orig_derive = kprove.derive

        def spy_derive(rows, limit=2000, *args, **kwargs):
            seen_limits.append(limit)
            return orig_derive(rows, limit, *args, **kwargs)

        prove.FOUND.clear()
        kprove.derive = spy_derive
        try:
            res_q = prove.refutation(sys_rows, quick=True)
            self.assertIsNone(res_q)
            self.assertTrue(seen_limits, "expected at least one kprove.derive call")
            self.assertLessEqual(
                max(seen_limits), 600,
                f"quick=True ran expensive kprove.derive(limit={max(seen_limits)})!",
            )
            # Contrast: quick=False MUST still reach the 12,000-step solver when needed.
            seen_limits.clear()
            prove.FOUND.clear()
            res_full = prove.refutation(sys_rows, quick=False)
            self.assertIsNone(res_full)
            self.assertIn(12000, seen_limits, "quick=False lost its 12000-step fallback!")
        finally:
            kprove.derive = orig_derive
            prove.FOUND.clear()

    def test_03_fact_work_accumulates_across_unkept_retries(self):
        """`_prove_one_function` must carry `fact_work` across `Unkept`/retry sessions instead of resetting to 0."""
        seen_caps = []
        orig_prover = prove.Prover

        class _RetryProver(orig_prover):
            def __init__(self, *args, **kwargs):
                seen_caps.append(kwargs.get("max_fact_work"))
                super().__init__(*args, **kwargs)

            def solve(self, proof, allow_split=False, split_depth=0, in_spec=False):
                self.runs += 5
                self.fact_work += 700
                if len(seen_caps) == 1:
                    raise prove.Unkept(0, [0])
                if self.max_fact_work is not None and self.fact_work >= self.max_fact_work:
                    raise prove.GaveUp(f"{self.fact_work} fact-inspection work steps")
                return ["q"]

        old_work = os.environ.get("ODE_PROVE_MAX_WORK")
        os.environ["ODE_PROVE_MAX_WORK"] = "1000"
        prove.Prover = _RetryProver
        try:
            with self.assertRaises(SystemExit) as ctx:
                prove._prove_one_function(
                    "demo", "place +0x0 {\n  decreases n\n}\n",
                    "/dev/null", "/tmp/test_fw_retry.proof", [], (), [False],
                    type("S", (), {"contracts": {}, "layouts": {}})(), {}, {}, prove.REGISTERS,
                )
            self.assertGreaterEqual(len(seen_caps), 2)
            self.assertEqual(seen_caps[0], 1000)
            self.assertEqual(seen_caps[1], 300, f"expected remaining cap 300 after 700 work, got {seen_caps}")
            self.assertIn("fact-inspection work steps", str(ctx.exception))
        finally:
            prove.Prover = orig_prover
            if old_work is None:
                os.environ.pop("ODE_PROVE_MAX_WORK", None)
            else:
                os.environ["ODE_PROVE_MAX_WORK"] = old_work
            if os.path.exists("/tmp/test_fw_retry.proof"):
                os.unlink("/tmp/test_fw_retry.proof")

    def test_04_demangle_module_prefixes_and_wrote_place_hint(self):
        """Diagnostics demangle internal `m1__`/`m2__` prefixes and explain the `wrote` place-start refusal."""
        info = {
            "line_map": [{"pc": 0x10, "file": "aes.ode", "line": 19, "hl_src": "return acc", "asm": "ret"}],
            "regs": {},
            "frame": {},
            "hl_meta": {
                "var_map": {},
                "loops": [],
                "pretty_names": {"m1__gf_mul": "spec.gf_mul", "m1__gfm_acc": "spec.gfm_acc"},
            },
        }
        reason_spec = (
            "need spec\n"
            "c 3\no 1\nh 1\n"
            "m goal value m1__gf_mul 0\n"
            "d 0 m1__gf_mul 1 0 1 0\n"
            "d 1 m1__gfm_acc 1 0 1 1\n"
        )
        diag, _ = ode_tool.format_source_diagnostic(
            {"gf_product": info}, 0x10, "gf_product", reason_spec, target="arm64",
        )
        self.assertIn("spec.gf_mul", diag)
        self.assertIn("spec.gfm_acc", diag)
        self.assertNotIn("m1__", diag)

        # Even without `pretty_names`, fallback strips `m<N>__` rather than leaking raw module prefixes.
        info_no_pn = {
            "line_map": [{"pc": 0x10, "file": "cc.ode", "line": 116, "hl_src": "return w", "asm": "ret"}],
            "regs": {},
            "frame": {},
            "hl_meta": {"var_map": {}, "loops": []},
        }
        reason_m2 = "need spec\nc 1\no 0\nh 0\nm goal value m2__cc_block_w 0\nd 0 m2__cc_block_w 1 0 0 0\n"
        diag2, _ = ode_tool.format_source_diagnostic(
            {"kword": info_no_pn}, 0x10, "kword", reason_m2, target="arm64",
        )
        self.assertIn("cc_block_w", diag2)
        self.assertNotIn("m2__", diag2)

        # Actionable hint for `"where the written places begin is not known by a number from where they began before"`.
        reason_wp = "refused: a place: where the written places begin is not known by a number from where they began before"
        diag3, _ = ode_tool.format_source_diagnostic(
            {"aes128_ctr64": info_no_pn}, 0x10, "aes128_ctr64", reason_wp, target="arm64",
        )
        self.assertIn("hint:", diag3)
        self.assertIn("writes", diag3)

    def test_05_deterministic_solver_work_cap(self):
        """`refutation` tracks real deterministic arithmetic solver work (not max limit room) and `Prover.ask` enforces `max_solver_work`."""
        tiny_rows = [
            klin.Lin([("v00001", 1), ("v00002", -1)], 5),
            klin.Lin([("v00002", 1), ("v00003", -1)], 5),
            klin.Lin([("v00003", 1), ("v00001", -1)], 5),
            klin.Lin([("v00001", 1)], 10),
        ]
        # Dense satisfiable cyclic system that actually executes hundreds/thousands of elimination steps.
        dense_rows = []
        for i in range(1, 10):
            vi, vj, vk = f"v{i:05d}", f"v{(i % 9) + 1:05d}", f"v{((i + 1) % 9) + 1:05d}"
            dense_rows.append(klin.Lin([(vi, 2), (vj, -1), (vk, -1)], 100))
            dense_rows.append(klin.Lin([(vi, -1), (vj, 2), (vk, -1)], 100))
            dense_rows.append(klin.Lin([(vi, 1)], 0))
            dense_rows.append(klin.Lin([(vi, -1)], 50))
        prove.FOUND.clear()
        w0 = prove.get_solver_work()
        prove.refutation(tiny_rows, quick=False)
        w1 = prove.get_solver_work()
        # Repeat on warm FOUND cache: deterministic work delta must match cold call!
        prove.refutation(tiny_rows, quick=False)
        w2 = prove.get_solver_work()
        tiny_cost = w1 - w0
        # Tiny 4-row satisfiable system must charge real elimination work (< 500), never fake limit room (12k+)!
        self.assertGreater(tiny_cost, 0)
        self.assertLess(tiny_cost, 500, f"tiny 4-row system inflated solver_work to {tiny_cost}")
        self.assertEqual(w2 - w1, tiny_cost, "solver work must be deterministic even on warm FOUND cache")

        # Direct kprove.derive limit-bailout must report real_work (> 0) via stats!
        st_bail = [0]
        self.assertIsNone(prove.kprove.derive(dense_rows, 200, stats=st_bail))
        self.assertGreater(st_bail[0], 0)
        self.assertLess(st_bail[0], 1000)

        w3 = prove.get_solver_work()
        prove.refutation(dense_rows, quick=False)
        w4 = prove.get_solver_work()
        dense_cost = w4 - w3
        self.assertGreater(dense_cost, 1000, f"dense system real solver_work too small: {dense_cost}")
        self.assertGreater(dense_cost, tiny_cost * 5)

        p = prove.Prover(
            "/dev/null", ["for h0"], "/dev/null",
            budget=100, max_solver_work=dense_cost - 1,
        )
        p.session = _FakeSession("need entail\nfs 10 0:1\ngs 0 0:1\n")
        orig_exe = prove.session.EXE
        prove.session.EXE = __file__
        try:
            p.ask([])
            prove.refutation(dense_rows, quick=False)
            with self.assertRaises(prove.GaveUp) as ctx:
                p.ask(["r 0"])
            self.assertIn("arithmetic solver steps", str(ctx.exception))
        finally:
            prove.session.EXE = orig_exe


if __name__ == "__main__":
    unittest.main()
