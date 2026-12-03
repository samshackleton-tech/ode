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

    def test_04_u32_locals_and_stack_vars_dual_verify(self):
        """`u32` is permitted everywhere a scalar local or `stack var` can be bound and carries `[0, 2^32 - 1]` bounds."""
        src_text = """
def sum_u32_from(a, i, acc) {
    if i >= len(a) then acc
    else sum_u32_from(a, i + 1, acc + a[i])
}
def sum_u32(a, init) { sum_u32_from(a, 0, init) }

fn u32_local_demo(a: n bytes, n: u64, init: u32) -> u32
    requires n <= 16, init <= 4000000000
    returns sum_u32(a, init)
    trace depends on n
    stack 16
{
    var acc: u32 := init
    stack var saved: u32 := init
    let check_init: u32 := saved
    for i in 0..n
        maintains acc <= check_init + 255 * i
        maintains sum_u32(a, check_init) == sum_u32_from(a, i, acc)
    {
        let b: u32 := a[i]
        acc := acc + b
    }
    return acc
}
"""
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "u32_loc.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_text)
            cids = {}
            for tgt in ("x86_64", "arm64"):
                o, pr = os.path.join(td, f"{tgt}.o"), os.path.join(td, f"{tgt}.p")
                r = ode_audit.pack_verified(p, None, o, pr, fn_name="u32_local_demo", target=tgt, c_abi=True, verifier="both")
                self.assertEqual(r["verdict"], "shown", f"{tgt}: {r}")
                cids[tgt] = r["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])

    def test_05_unroll_keyword_in_hl_and_asm(self):
        """`unroll i in lo..hi [step k] { ... }` works uniformly in both High-Level Ode and raw `asm` blocks."""
        hl_src = """
def sum4(a) { a[0] + a[1] + a[2] + a[3] }

fn hl_unroll_sum(a: n bytes, n: u64) -> u64
    requires n == 4
    returns sum4(a)
    trace depends on n
{
    var acc: u64 := 0
    unroll i in 0..4 {
        acc := acc + a[i]
    }
    return acc
}
"""
        asm_src = """
def add4(x) { x + 4 }

fn asm_unroll_add4(x: u8) -> u64
    returns add4(x)
    trace depends on nothing
    stack 0
{
    for x86_64 asm {
        rax := rdi
        unroll k in 0..4 {
            add rax, 1
        }
        ret
    }
    for arm64 asm {
        unroll k in 0..4 {
            add x0, x0, 1
        }
        ret
    }
}
"""
        with tempfile.TemporaryDirectory() as td:
            p1 = os.path.join(td, "hl_unroll.ode")
            p2 = os.path.join(td, "asm_unroll.ode")
            with open(p1, "w", encoding="utf-8") as f:
                f.write(hl_src)
            with open(p2, "w", encoding="utf-8") as f:
                f.write(asm_src)
            for p, fn in ((p1, "hl_unroll_sum"), (p2, "asm_unroll_add4")):
                for tgt in ("x86_64", "arm64"):
                    o, pr = os.path.join(td, f"{fn}_{tgt}.o"), os.path.join(td, f"{fn}_{tgt}.p")
                    r = ode_audit.pack_verified(p, None, o, pr, fn_name=fn, target=tgt, c_abi=True, verifier="both")
                    self.assertEqual(r["verdict"], "shown", f"{fn} {tgt}: {r}")

    def test_06_explicit_asm_marker_refuses_hl_statements(self):
        """`for <arch> asm { ... }` refuses High-Level Ode statements explicitly without heuristic guessing."""
        import ode_unified
        bad_src = """
def id8(x) { x }
fn bad_asm(x: u8) -> u8
    returns id8(x)
    trace depends on nothing
{
    for x86_64 asm {
        let y := x
        return y
    }
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as cm:
            ode_unified.parse_unified(bad_src, src="bad_asm.ode")
        self.assertIn("for x86_64 asm", str(cm.exception))

    def test_07_direct_self_recursion_lowers_to_call_not_tail_jump(self):
        """Direct self-recursive `return rec_all_zero(...)` lowers to recursive `call`/`bl` + `ret` and dual-verifies."""
        src_text = """
def zero_prefix(a, d) {
    if d == 0 then 1
    else if a[d - 1] != 0 then 0
    else zero_prefix(a, d - 1)
}

fn rec_all_zero(a: n bytes, n: u64, d: u64) -> u64
    requires d <= n, n <= 65536
    returns zero_prefix(a, d)
    decreases d
    trace depends on a, n, d
    stack 32 + 32 * d
{
    if d == 0 { return 1 }
    if a[d - 1] != 0 { return 0 }
    return rec_all_zero(a, n, d - 1)
}
"""
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "rec.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_text)
            for tgt in ("x86_64", "arm64"):
                o, pr = os.path.join(td, f"rec_{tgt}.o"), os.path.join(td, f"rec_{tgt}.p")
                r = ode_audit.pack_verified(p, None, o, pr, fn_name="rec_all_zero", target=tgt, c_abi=True, verifier="both")
                self.assertEqual(r["verdict"], "shown", f"{tgt}: {r}")


if __name__ == "__main__":
    unittest.main()
