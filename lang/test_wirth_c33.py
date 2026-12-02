#!/usr/bin/env python3
"""Causal tests for Commit 33 (Proposal 2a/2b/2c: private-by-default helpers,
x86_64 r11/r10 reclamation, and private helper callee-clobber discipline)."""
import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "lang"))
sys.path.insert(0, os.path.join(ROOT, "core"))

import ode_audit
import ode_unified

HAVE_LEAN = os.path.isfile(os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify"))
HAVE_V2 = os.path.isfile(os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2"))


def _pack(src, entry, target="x86_64", verifier=None):
    if verifier is None:
        verifier = "both" if (HAVE_LEAN and HAVE_V2) else "lean"
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, f"{entry}.ode")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src)
        return ode_audit.pack_verified(
            p,
            out_obj=os.path.join(td, f"{entry}.o"),
            out_proof=os.path.join(td, f"{entry}.proof"),
            fn_name=entry,
            target=target,
            c_abi=True,
            verifier=verifier,
        )


class TestWirthC33(unittest.TestCase):
    def test_01_non_entry_fn_is_private_even_if_uncalled(self):
        """2a: A non-entry `fn` with 7 parameters must default to private (up to 12 params on x86_64)."""
        src = """
fn helper7(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64) -> u64
    requires a0 < 100
    requires a1 < 100
    requires a2 < 100
    requires a3 < 100
    requires a4 < 100
    requires a5 < 100
    requires a6 < 100
    returns a0 + a1 + a2 + a3 + a4 + a5 + a6
    trace depends on a0, a1, a2, a3, a4, a5, a6
{
    return a0 + a1 + a2 + a3 + a4 + a5 + a6
}

fn entry(x: u64) -> u64
    requires x < 100
    returns x + 1
    trace depends on x
{
    return x + 1
}
"""
        doc = ode_unified.parse_unified(src, "test_2a.ode", c_abi_fn="entry")
        h_im = next(f for f in doc["fns"] if f["name"] == "helper7")["impls"]["x86_64"]
        self.assertIsNone(h_im.get("hl_err"), f"unexpected error: {h_im.get('hl_err')}")
        self.assertEqual(len(h_im["hl_meta"]["arg_regs"]), 7)

    @unittest.skipUnless(HAVE_LEAN, "requires built odeverify")
    def test_02_x86_stack_0_fits_7_live_scalars_via_r11(self):
        """2b: 7 live scalars on x86_64 fit in caller-saved regs (including r11) with stack 0."""
        src = """
fn sum7(a: u64, b: u64) -> u64
    requires a < 1000
    requires b < 1000
    returns 7 * a + 16 * b
    stack 0
    trace depends on a, b
{
    let x0 := a + b
    let x1 := a + 2 * b
    let x2 := a + 3 * b
    let x3 := a + 4 * b
    let x4 := a + 5 * b
    return x0 + x1 + x2 + x3 + x4 + a + a + b
}
"""
        res = _pack(src, "sum7", target="x86_64")
        self.assertEqual(res["verdict"], "shown")

    @unittest.skipUnless(HAVE_LEAN, "requires built odeverify")
    def test_03_x86_13_live_scalars_fit_via_r11_without_clobber(self):
        """2b: 13 simultaneously live scalars fit on x86_64 using r11, and dual-verify."""
        src = """
fn sum13(a: u64) -> u64
    requires a < 1000
    returns 13 * a + 78
    trace depends on a
{
    let v0 := a + 0
    let v1 := a + 1
    let v2 := a + 2
    let v3 := a + 3
    let v4 := a + 4
    let v5 := a + 5
    let v6 := a + 6
    let v7 := a + 7
    let v8 := a + 8
    let v9 := a + 9
    let v10 := a + 10
    let v11 := a + 11
    let v12 := a + 12
    return v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12
}
"""
        res = _pack(src, "sum13", target="x86_64")
        self.assertEqual(res["verdict"], "shown")

    @unittest.skipUnless(HAVE_LEAN, "requires built odeverify")
    def test_04_x86_loop_invariant_in_r11_preserved_across_backedge(self):
        """2b: A loop-invariant `let` allocated to r11 must not be treated as loop-clobbered."""
        src = """
fn loop_r11(a: u64, n: u64) -> u64
    requires a < 100
    requires n < 20
    returns a * 4 + 1 + n
    stack 0
    trace depends on a, n
{
    var acc: u64 := 0
    var i: u64 := 0
    let x0 := a
    let x1 := a
    let lim := a + 1
    if lim > 50 { return 0 }
    while i < n
        maintains i <= n
        maintains acc == i
        decreases n - i
    {
        acc := acc + 1
        i := i + 1
    }
    return x0 + x1 + a + lim + acc
}
"""
        doc = ode_unified.parse_unified(src, "test_r11_loop.ode", c_abi_fn="loop_r11")
        im = doc["fns"][0]["impls"]["x86_64"]
        self.assertIsNone(im.get("hl_err"), f"unexpected err: {im.get('hl_err')}")
        locs = {nm: loc for nm, _, loc, _ in im["hl_meta"]["var_map"]}
        self.assertEqual(locs.get("lim"), "r11", f"expected lim in r11: {locs}")
        asm_txt = "\n".join(im["lines"])
        self.assertIn("r11 <= 50", asm_txt, f"outer fact on r11 dropped from loop place:\n{asm_txt}")
        res = _pack(src.replace("returns a * 4 + 1 + n", "returns if a < 50 then a * 4 + 1 + n else 0"), "loop_r11", target="x86_64")
        self.assertEqual(res["verdict"], "shown")

    @unittest.skipUnless(HAVE_LEAN, "requires built odeverify")
    def test_05_x86_private_helper_preserves_caller_regs_for_caller(self):
        """2c: Private non-leaf helper on x86_64 saves callee-saved regs so caller keeps >6 call-live vars."""
        src = """
fn leaf_inc(x: u64) -> u64
    requires x < 2000
    returns x + 1
    trace depends on x
{
    return x + 1
}

fn mid_sum(x: u64, y: u64) -> u64
    requires x < 1000
    requires y < 1000
    returns x + y + 3 below 4096
    trace depends on x, y
{
    let a := leaf_inc(x)
    let b := leaf_inc(y)
    let c := leaf_inc(a)
    return b + c
}

fn caller9(x: u64, y: u64) -> u64
    requires x < 100
    requires y < 100
    returns 10 * x + 10 * y + 27
    trace depends on x, y
{
    let v0 := mid_sum(x, y)
    let v1 := mid_sum(x, y)
    let v2 := mid_sum(x, y)
    let v3 := mid_sum(x, y)
    let v4 := mid_sum(x, y)
    let v5 := mid_sum(x, y)
    let v6 := mid_sum(x, y)
    let v7 := mid_sum(x, y)
    let v8 := mid_sum(x, y)
    return v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7 + v8 + x + y
}
"""
        res = _pack(src, "caller9", target="x86_64")
        self.assertEqual(res["verdict"], "shown")


if __name__ == "__main__":
    unittest.main()
