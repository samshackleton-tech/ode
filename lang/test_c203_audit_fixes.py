#!/usr/bin/env python3
"""Causal tests for Crucible 7 Step 1 + Step 2 audit fixes (Commit 203)."""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "advice"), os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64")):
    if d not in sys.path:
        sys.path.insert(0, d)

import estimate
import ode_tool
import ode_unified
import refute_conc


SPEC_REC = """\
def sum_down(n) {
    if n == 0 then 0 else n + sum_down(n - 1)
}

fn f_ret(n: u64) -> u64
    requires n <= 20
    returns sum_down(n)
{
    var s: u64 := 0
    for i in 0..n {
        s += i + 1
    }
    return s
}
"""


class TestC203AuditFixes(unittest.TestCase):
    def test_spec_cache_returns_isolated_instances(self):
        s1, _ = refute_conc._get_spec_cached("def g(x) { x + 1 }\n")
        s2, _ = refute_conc._get_spec_cached("def g(x) { x + 1 }\n")
        self.assertIsNot(s1, s2, "_get_spec_cached must not return the same mutable Spec instance")
        s1.fuel = 1
        s1.turns = 77
        s1.fn_cache[("g", (1,))] = 2
        self.assertIsNone(s2.fuel)
        self.assertEqual(s2.turns, 0)
        self.assertEqual(s2.fn_cache, {})

    def test_reentrant_refute_preserves_fuel_budget(self):
        with tempfile.TemporaryDirectory(prefix="c203_ref_") as td:
            src = os.path.join(td, "f_ret.ode")
            with open(src, "w", encoding="utf-8") as f:
                f.write(SPEC_REC)
            parsed = ode_unified.parse_unified(SPEC_REC, src, target="x86_64")
            _, compiled = ode_tool.compile_source(src, ["f_ret"], target="x86_64")
            spec_text = ode_unified.extract_spec(parsed, target_key="x86_64", include_calling=True)[0]
            info = compiled[0]
            sym = info["symbol"]
            op = os.path.join(td, f"{sym}.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, dec = estimate.decode_object(op, sym, "x86_64")
            progs = {sym: dec}

            orig_eval_req = refute_conc._eval_requires
            interleaved = {"done": False}

            def hook_eval_req(spec, contract, env):
                if not interleaved["done"] and spec.fuel == 1:
                    interleaved["done"] = True
                    # Nested call with huge fuel must NOT clobber outer call's `spec.fuel == 1`!
                    r_inner = refute_conc.refute_function(
                        progs, sym, spec_text, "x86_64",
                        cases=2, spec_fuel=200000,
                    )
                    self.assertEqual(r_inner["status"], "not refuted")
                    self.assertEqual(spec.fuel, 1, "inner refutation clobbered outer spec.fuel!")
                return orig_eval_req(spec, contract, env)

            refute_conc._eval_requires = hook_eval_req
            try:
                r_outer = refute_conc.refute_function(
                    progs, sym, spec_text, "x86_64",
                    cases=5, spec_fuel=1,
                )
            finally:
                refute_conc._eval_requires = orig_eval_req

            self.assertTrue(interleaved["done"])
            self.assertEqual(r_outer["status"], "skipped")
            self.assertIn("deterministic step budget", r_outer["reason"])

    def test_table5_and_quickstart_consistency(self):
        with open(os.path.join(ROOT, "paper/ode.typ"), "r", encoding="utf-8") as f:
            ode_typ = f.read()
        self.assertNotIn("marks scalar loop bounds clean only when listed", ode_typ)
        self.assertIn("automatically allowed in the instruction taint rule", ode_typ)
        with open(os.path.join(ROOT, "docs/QUICKSTART.md"), "r", encoding="utf-8") as f:
            qs = f.read()
        self.assertLessEqual(len(qs.split()), 3500)
        self.assertIn("trace-clean `ensures` bytes may drive branches", qs)


if __name__ == "__main__":
    unittest.main()
