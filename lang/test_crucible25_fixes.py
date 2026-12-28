#!/usr/bin/env python3
"""Causal dual-ISA tests for Crucible 25 (c646) Steps 4-9 compiler, diagnostic, & harness fixes."""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck", "paper/EXPERIMENTS"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_unified
import odec
import run_suite




class TestCrucible25Fixes(unittest.TestCase):
    def test_01_join_preserves_u8_type_bound_both_isas(self):
        """A `var v: vartime u8` named in `join invariant v == f(...)` automatically retains
        `v <= 255` across `join` so storing `out[i] := v` proves `shown` on both ISAs."""
        src = """spec fn pick_b(src: []u8, ok: nat, i: nat) -> u8 {
    if ok == 1 { src[i] } else { 0 }
}

spec fn pick_all(src: []u8, ok: nat) -> [4]u8 {
    [pick_b(src, ok, i) for i in 0..4]
}

extern "C" fn copy_or_zero(out dst: [4]u8, src: [4]u8, ok: vartime u64)
    ensures dst == pick_all(src, ok)
    stack(0)
{
    for i in 0..4
        invariant dst[0..i] == pick_all(src, ok)[0..i]
    {
        var v: u8 := 0
        if ok == 1 {
            v := src[i]
        }
        join invariant v == pick_b(src, ok, i)
        dst[i] := v
    }
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c25_u8join_") as td:
            sp = os.path.join(td, "u8join.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"u8join_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="copy_or_zero", target=arch,
                    c_abi=True, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

    def test_01_a_number_that_leaves_the_range_of_its_type_in_a_loop(self):
        """It is said which number, and which bound; with a range that it keeps, the same loop is shown."""
        src = """extern "C" fn f(k: vartime u64 in 0..9) -> vartime u64
    ensures result == k + 8
{
    var n: vartime u64 in 0..BOUND := k
    for i in 0..8 invariant n == k + i { n := n + 1 }
    return n
}
"""
        with tempfile.TemporaryDirectory() as td:
            sp, op = os.path.join(td, "f.ode"), os.path.join(td, "f.o")
            for bound in (17, 16):
                Path(sp).write_text(src.replace("BOUND", str(bound)))
                for arch in ("x86_64", "arm64"):
                    with self.subTest(bound=bound, arch=arch):
                        r = subprocess.run([sys.executable, str(ROOT / "lang/ode_tool.py"), "pack", sp, "--out", op, "--target", arch], capture_output=True, text=True)
                        self.assertEqual(r.returncode, bound != 17, r.stdout + r.stderr)
                        if bound != 17: self.assertIn("type range bound `n <= 15`", r.stdout + r.stderr)

    def test_02_spec_fn_arity_checked_at_lowering(self):
        """Wrong argument count in a `spec fn` call fails during lowering with expected/actual counts."""
        src = """\
spec fn add3(a: nat, b: nat, c: nat) -> nat { a + b + c }

extern "C" fn bad_arity(x: u64, y: u64) -> u64
    ensures result == add3(x, y)
    stack(0)
{
    return x
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.parse_unified(src, "<bad_arity>", target="arm64")
        msg = str(ctx.exception)
        self.assertIn("expects 3 argument(s), got 2", msg)

    def test_03_named_return_removed_diagnostic(self):
        """`-> (r: u64)` is refused directly with instructions to use `-> T` and `result`."""
        src = """\
extern "C" fn named_ret(x: u64) -> (r: u64)
    ensures result == x
    stack(0)
{
    return x
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.parse_unified(src, "<named_ret>", target="arm64")
        msg = str(ctx.exception)
        self.assertIn("named return syntax `-> (r: T)` is removed", msg)
        self.assertIn("`result`", msg)

    def test_04_exact_mul_c_abi_and_classifiers(self):
        """Exact `*` error is accurate; C-ABI limit explains `[]T` expansion; C25 `other`s classify."""
        src_mul = """\
extern "C" fn bad_mul(a: u64, b: u64) -> u64
    ensures result == a
    stack(0)
{
    return a * b
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c25_mul_") as td:
            mp = os.path.join(td, "mul.ode")
            with open(mp, "w", encoding="utf-8") as f:
                f.write(src_mul)
            with self.assertRaises(ode_unified.UnifiedErr) as ctx:
                odec.compile_info(mp, "bad_mul", target="arm64")
        msg = str(ctx.exception)
        self.assertIn("compile-time constant factor", msg)
        self.assertNotIn("neither machine's table", msg)

        src_abi = """extern "C" fn too_many(src: []u8, a: u64, b: u64, c: u64, d: u64, e: u64) -> u64
    ensures result == a
    stack(0)
{
    return a
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c25_abi_") as td:
            ap = os.path.join(td, "abi.ode")
            with open(ap, "w", encoding="utf-8") as f:
                f.write(src_abi)
            with self.assertRaises(ode_unified.UnifiedErr) as ctx2:
                odec.compile_info(ap, "too_many", target="x86_64")
        msg2 = str(ctx2.exception)
        self.assertIn("`ptr` + `len`", msg2)
        self.assertEqual(run_suite.classify_failure("pack", msg2, 2), "compile_or_parse_error")

        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "ode: x.ode: fn `count_weight` has 7 parameters (max 6 in C-ABI registers; private Ode helper `fn`s allow up to 12)",
                2,
            ),
            "compile_or_parse_error",
        )
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in product (x.ode:229):\n  refused: spec.mul51_loop takes another number of things",
                1,
            ),
            "compile_or_parse_error",
        )
        # Secondary block must never override primary classification.
        self.assertEqual(
            run_suite.classify_failure(
                "pack",
                "refused in f (x.ode:10):\n  need entail\n"
                "also, other functions in this file also fail proof:\n"
                "  refused: spec.mul51_loop takes another number of things",
                1,
            ),
            "arith_need_entail",
        )

    def test_05_private_if_comp_local_buf_survives_join_and_loop_both_isas(self):
        """A local `[8]vartime u8` filled by a helper whose private `spec fn` body is
        `[if ... for i in 0..8]` stays known and may show in the trace
        across `join invariant` inside a `for` loop on both x86-64 and AArch64."""
        src = """spec fn tbl_bytes(src: []u8) -> [8]u8 {
    [if i % 2 == 0 { src[i] } else { 0 } for i in 0..8]
}

spec fn out_byte(src: []u8, ok: nat, i: nat) -> u8 {
    if ok == 1 { if i % 2 == 0 { src[i] } else { 0 } } else { 0 }
}

spec fn out_all(src: []u8, ok: nat) -> [8]u8 {
    [out_byte(src, ok, i) for i in 0..8]
}

fn fill_tbl(out t: [8]u8, src: [8]vartime u8)
    ensures t == tbl_bytes(src)
    stack(0)
{
    for i in 0..8
        invariant t[0..i] == tbl_bytes(src)[0..i]
    {
        if (i & 1) == 0 {
            t[i] := src[i]
        } else {
            t[i] := 0
        }
    }
}

extern "C" fn use_tbl(out dst: [8]u8, src: [8]vartime u8, ok: vartime u64)
    ensures dst == out_all(src, ok)
    stack(128)
{
    var tbl: [8]vartime u8
    fill_tbl(out tbl, src)
    for i in 0..8
        invariant dst[0..i] == out_all(src, ok)[0..i]
    {
        var v: vartime u8 := 0
        if ok == 1 {
            if (i & 1) == 0 {
                v := tbl[i]
            } else {
                v := tbl[i]
            }
        }
        join invariant v == out_byte(src, ok, i)
        dst[i] := v
    }
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_c26_frq_") as td:
            sp = os.path.join(td, "frq_join.ode")
            with open(sp, "w", encoding="utf-8") as f:
                f.write(src)
            for arch in ("x86_64", "arm64"):
                op = os.path.join(td, f"frq_join_{arch}.o")
                res = ode_audit.pack_verified(
                    sp, op, fn_name="use_tbl", target=arch,
                    c_abi=True, verifier='both',
                )
                self.assertEqual(res["verdict"], "shown", (arch, res))

        import ode_tool
        h = ode_tool._diagnostic_hint(
            "what a called function is given as `b` is not known as one array",
            "arm64",
        )
        self.assertIn("inline fn", h)
        self.assertIn("contracted `fn`", h)


if __name__ == "__main__":
    unittest.main()
