#!/usr/bin/env python3
"""Causal regression tests for Niklaus Wirth simplicity & consistency audit fixes."""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _d in (HERE, os.path.join(ROOT, "core"), os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "proof-core")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import ode_audit  # noqa: E402
import ode_canon  # noqa: E402
import ode_tool  # noqa: E402


class TestWirthAuditFixes(unittest.TestCase):
    def test_01_audit_modes_obligations_and_front_end(self):
        """`ode audit` names the exact audit mode, prints caller obligations, and discloses the Python front end."""
        src = os.path.join(ROOT, "paper", "examples", "all_zero_hl.ode")
        with tempfile.TemporaryDirectory() as td:
            obj = os.path.join(td, "az.o")
            prf = os.path.join(td, "az.proof")
            packed = ode_audit.pack_verified(src, None, obj, prf, target="x86_64", c_abi=True, verifier="both")
            self.assertEqual(packed["verdict"], "shown")
            cid = packed["contract_b32"]

            r_match = ode_audit.audit_binary(obj, prf, expect_contract=cid, verifier="both")
            self.assertEqual(r_match["verdict"], "shown")
            self.assertEqual(r_match["audit_mode"], "match_expected")
            self.assertEqual(r_match["obligations"]["stack"], "0")
            self.assertEqual(r_match["obligations"]["needs"], [])
            txt_m = ode_audit.format_audit_report(r_match)
            self.assertIn("AUDIT MODE:        match independently expected contract", txt_m)
            self.assertIn("TARGET:            x86-64", txt_m)
            self.assertIn("OBLIGATIONS:       requires=0, needs=none, stack=0, trace=a0, a1", txt_m)
            self.assertIn("FRONT END:         ELF64 + decoder (Python)", txt_m)

            r_rev = ode_audit.audit_binary(obj, prf, verifier="verify2", review_contract=True)
            self.assertEqual(r_rev["verdict"], "shown")
            self.assertEqual(r_rev["audit_mode"], "review_embedded")
            txt_r = ode_audit.format_audit_report(r_rev, show_contract=True)
            self.assertIn("AUDIT MODE:        review embedded contract", txt_r)
            self.assertIn("VERIFIERS:         verify2 (shown)", txt_r)

            r_val = ode_audit.audit_binary(obj, prf, verifier="verify2")
            self.assertEqual(r_val["verdict"], "shown")
            self.assertEqual(r_val["audit_mode"], "validate_embedded")
            txt_v = ode_audit.format_audit_report(r_val)
            self.assertIn("AUDIT MODE:        validate embedded contract", txt_v)

    def test_02_target_obligations_hash_separately(self):
        """Different target caller obligations (`stack 8` vs `stack 16`) yield distinct canonical IDs and audit obligations."""
        src_text = """
def id8(x) { x }

fn split_stack(x: u8) -> u8
    returns id8(x)
    trace depends on nothing
{
    for x86_64 stack 8 {
        return x
    }
    for arm64 stack 16 {
        return x
    }
}
"""
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "split_stack.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_text)
            cx = ode_canon.canonicalize_file(p, contract_name="split_stack", target="x86_64")
            ca = ode_canon.canonicalize_file(p, contract_name="split_stack", target="arm64")
            self.assertNotEqual(cx["contract_id"], ca["contract_id"])
            self.assertIn("stack 8", cx["canonical"])
            self.assertIn("stack 16", ca["canonical"])

            ox, px = os.path.join(td, "x.o"), os.path.join(td, "x.p")
            oa, pa = os.path.join(td, "a.o"), os.path.join(td, "a.p")
            rx = ode_audit.pack_verified(p, None, ox, px, fn_name="split_stack", target="x86_64", c_abi=True, verifier="both")
            ra = ode_audit.pack_verified(p, None, oa, pa, fn_name="split_stack", target="arm64", c_abi=True, verifier="both")
            self.assertEqual(rx["verdict"], "shown")
            self.assertEqual(ra["verdict"], "shown")
            self.assertEqual(rx["obligations"]["stack"], "8")
            self.assertEqual(ra["obligations"]["stack"], "16")

    def test_03_prover_max_facts_resource_limit_diagnostic(self):
        """Exceeding `ODE_PROVE_MAX_FACTS` reports an explicit prover resource limit, and `=0` disables the cap."""
        src = os.path.join(ROOT, "paper", "examples", "all_zero_hl.ode")
        old = os.environ.get("ODE_PROVE_MAX_FACTS")
        try:
            os.environ["ODE_PROVE_MAX_FACTS"] = "2"
            r_cap = ode_tool.run_check(src, target="x86_64")
            self.assertNotEqual(r_cap["verdict"], "shown")
            self.assertIn("prover resource limit reached", (r_cap.get("diagnostic") or "") + (r_cap.get("raw") or ""))
            self.assertIn("ODE_PROVE_MAX_FACTS=0", (r_cap.get("diagnostic") or "") + (r_cap.get("raw") or ""))

            os.environ["ODE_PROVE_MAX_FACTS"] = "0"
            r_unbounded = ode_tool.run_check(src, target="x86_64")
            self.assertEqual(r_unbounded["verdict"], "shown")
        finally:
            if old is None:
                os.environ.pop("ODE_PROVE_MAX_FACTS", None)
            else:
                os.environ["ODE_PROVE_MAX_FACTS"] = old


if __name__ == "__main__":
    unittest.main()
