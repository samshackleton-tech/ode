"""Causal & soundness tests for symmetric `Place.frameVars` (Wirthy stack-var unification).

Tests pre-loop mutable `stack var`s, `stack var`s in `maintains`/`decreases`/`join`/`check`,
branch-local `stack var` dropping (`drop_slot`), constant-time `marked_frame`, and 3 tampered-proof
soundness controls verified against BOTH Lean `odeverify` and Rust `ode-verify2` on x86-64 & arm64.
"""
import os
import re
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
if os.path.join(ROOT, "proof-core") not in sys.path:
    sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit


SRC = """\
def sum_to(n) { if n == 0 then 0 else sum_to(n - 1) + n }

inline fn check_sum(a: u64, lim: u64) -> u64
    requires a == sum_to(lim)
{
    return a
}

fn sum_stack_loop(n: number) -> u64
    requires n <= 1000
    returns sum_to(n)
    trace depends on n
    stack 64
{
    stack var i: u64 := 0
    stack var acc: u64 := 0
    stack let lim: u64 := n
    while i < lim
        maintains i <= lim
        maintains acc == sum_to(i)
        maintains acc <= 1000 * i
        decreases lim - i
    {
        stack var step: u64 := 0
        if i == 0 {
            stack var branch_only: u64 := 7
            step := 1
        } else {
            step := i + 1
        }
        join maintains step == i + 1
        acc := acc + step
        i := i + 1
    }
    return check_sum(acc, lim)
}

def ct_acc(a, at, n, s) { if at == n then s else ct_acc(a, at + 1, n, s + a[at]) }

fn ct_stack_loop(a: n bytes, n: number) -> u64
    requires n <= 256
    returns ct_acc(a, 0, n, 0)
    trace depends on n
    stack 64
{
    stack var acc: u64 := 0
    for i in 0..n
        maintains ct_acc(a, 0, n, 0) == ct_acc(a, i, n, acc)
        maintains acc <= 255 * i
    {
        acc := acc + a[i]
    }
    return acc
}
"""


SRC_KEEP = """
fn sv_keep_loop(n: u64) -> u64
    requires n <= 10
    returns n
    trace depends on n
    stack 64
{
    stack var tmp: u64 := 0
    var i: u64 := 0
    while i < n
        maintains 0 <= i, i <= n
        decreases n - i
    {
        tmp := i + 1
        i += 1
    }
    return i
}
"""

class PlaceFrameVarsTests(unittest.TestCase):
    def test_01_sum_stack_loop_dual_arch_and_dual_verifier(self):
        cids = {}
        with tempfile.TemporaryDirectory() as td:
            sp = os.path.join(td, "fv.ode")
            with open(sp, "w") as f:
                f.write(SRC)
            for arch in ("x86_64", "arm64"):
                o = os.path.join(td, f"sum_{arch}.o")
                p = os.path.join(td, f"sum_{arch}.proof")
                res = ode_audit.pack_verified(sp, out_obj=o, out_proof=p, fn_name="sum_stack_loop", target=arch, verifier="both")
                self.assertEqual(res["verdict"], "shown", f"sum_stack_loop ({arch}): {res}")
                cids[arch] = res["symbol"]
                with open(p) as f:
                    ptxt = f.read()
                self.assertIn("slot ode_s_i ", ptxt)
                self.assertIn("slot ode_s_acc ", ptxt)
                self.assertIn("keep_slot", ptxt)
            self.assertEqual(cids["x86_64"], cids["arm64"])

    def test_02_ct_stack_loop_marked_frame_dual_arch_and_dual_verifier(self):
        cids = {}
        with tempfile.TemporaryDirectory() as td:
            sp = os.path.join(td, "fv.ode")
            with open(sp, "w") as f:
                f.write(SRC)
            for arch in ("x86_64", "arm64"):
                o = os.path.join(td, f"ct_{arch}.o")
                p = os.path.join(td, f"ct_{arch}.proof")
                res = ode_audit.pack_verified(sp, out_obj=o, out_proof=p, fn_name="ct_stack_loop", target=arch, verifier="both")
                self.assertEqual(res["verdict"], "shown", f"ct_stack_loop ({arch}): {res}")
                cids[arch] = res["symbol"]
                with open(p) as f:
                    ptxt = f.read()
                self.assertIn("marked_frame", ptxt)
            self.assertEqual(cids["x86_64"], cids["arm64"])

    def _refused_by_both(self, obj, proof_text, td, tag, want):
        """A tampered proof is refused by BOTH verifiers, each for the reason `want` names."""
        bp = os.path.join(td, tag + ".proof")
        with open(bp, "w") as f:
            f.write(proof_text)
        for v in ("odeverify", "verify2"):
            aud = ode_audit.audit_binary(obj, proof_path=bp, verifier=v)
            self.assertEqual(aud["verdict"], "refused", f"{tag} ({v}): {aud['verdict']}")
            self.assertIn(want, str(aud.get("verifier_output")), f"{tag} ({v}) refused for another reason")

    def test_03_tampered_frame_proofs_refused_by_both_lean_and_rust(self):
        with tempfile.TemporaryDirectory() as td:
            sp = os.path.join(td, "fv.ode")
            with open(sp, "w") as f:
                f.write(SRC + SRC_KEEP)
            for arch in ("x86_64", "arm64"):
                # Control 1: a place names a stack slot that was never written.
                o_sum = os.path.join(td, f"sum_{arch}.o")
                p_sum = os.path.join(td, f"sum_{arch}.proof")
                res1 = ode_audit.pack_verified(sp, out_obj=o_sum, out_proof=p_sum, fn_name="sum_stack_loop", target=arch, verifier="both")
                self.assertEqual(res1["verdict"], "shown")
                with open(p_sum) as f:
                    sum_ptxt = f.read()
                bad1 = re.sub(r"slot ode_s_i -?\d+", "slot ode_s_i -1024", sum_ptxt, count=1)
                self.assertNotEqual(bad1, sum_ptxt)
                self._refused_by_both(o_sum, bad1, td, f"bad1_{arch}", "slot")

                # Control 2: a loop place claims to keep a slot that the loop body overwrites.
                o_k = os.path.join(td, f"keep_{arch}.o")
                p_k = os.path.join(td, f"keep_{arch}.proof")
                res2 = ode_audit.pack_verified(sp, out_obj=o_k, out_proof=p_k, fn_name="sv_keep_loop", target=arch, verifier="both")
                self.assertEqual(res2["verdict"], "shown")
                with open(p_k) as f:
                    k_ptxt = f.read()
                m = re.search(r"slot ode_s_tmp (-?\d+)", k_ptxt)
                self.assertIsNotNone(m)
                off = m.group(1)
                bad2 = k_ptxt.replace(f"slot ode_s_tmp {off}", f"slot ode_s_tmp {off}\nkeep_slot {off}", 1)
                self._refused_by_both(o_k, bad2, td, f"bad2_{arch}", "does not hold what it held on first coming there")

                # Control 3: a slot that depends on bytes kept out of the trace loses its mark.
                o_ct = os.path.join(td, f"ct_{arch}.o")
                p_ct = os.path.join(td, f"ct_{arch}.proof")
                res3 = ode_audit.pack_verified(sp, out_obj=o_ct, out_proof=p_ct, fn_name="ct_stack_loop", target=arch, verifier="both")
                self.assertEqual(res3["verdict"], "shown")
                with open(p_ct) as f:
                    ct_ptxt = f.read()
                bad3 = re.sub(r"(?m)^marked_frame .*$", "", ct_ptxt)
                self.assertNotEqual(bad3, ct_ptxt)
                self._refused_by_both(o_ct, bad3, td, f"bad3_{arch}", "may depend on values kept out of the trace")

                # The intact proofs pass the same route (a separate proof file, each verifier alone).
                for obj, txt in ((o_sum, sum_ptxt), (o_k, k_ptxt), (o_ct, ct_ptxt)):
                    gp = os.path.join(td, "good.proof")
                    with open(gp, "w") as f:
                        f.write(txt)
                    for v in ("odeverify", "verify2"):
                        self.assertEqual(ode_audit.audit_binary(obj, proof_path=gp, verifier=v)["verdict"], "shown")


if __name__ == "__main__":
    unittest.main()
