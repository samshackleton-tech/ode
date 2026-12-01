"""Tests for auto-computed recursive helper stack bounds and exact recursive
stack-formula diagnostics (compile-time and prover-refusal)."""

import os
import re
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode_audit
import ode_tool
import ode_unified


def _pack(src_text, fn_name, target):
    with tempfile.TemporaryDirectory(prefix="ode_c7_") as td:
        p = os.path.join(td, "t.ode")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src_text)
        try:
            ode_audit.pack_verified(
                p,
                out_obj=os.path.join(td, "t.o"),
                out_proof=os.path.join(td, "t.proof"),
                fn_name=fn_name,
                target=target,
                c_abi=True,
                verifier="both",
            )
            return "shown", ""
        except BaseException as exc:
            return "fail", str(exc)


def _pack_cli(src_text, fn_name, target):
    with tempfile.TemporaryDirectory(prefix="ode_c7_cli_") as td:
        p = os.path.join(td, "t.ode")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src_text)
        import contextlib
        import io
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
            rc = ode_tool.main([
                "pack", p, "--fn", fn_name, "--target", target,
                "--c-abi", "--verifier", "both",
                "--out", os.path.join(td, "t.o"),
                "--proof", os.path.join(td, "t.proof"),
            ])
        return rc, buf.getvalue()


def _base_prog(rec_stack_line):
    return f"""
def leaf_spec(x) {{ x + 1 }}
def rec_spec(d, x) {{ if d == 0 then leaf_spec(x) else rec_spec(d - 1, x) }}

fn leaf_h(x: u64) -> u64
    requires x <= 100
    returns leaf_spec(x)
    trace depends on x
{{
    stack let s1: u64 := x
    stack let s2: u64 := s1 + 1
    return s2
}}

fn rec_h(d: u64, x: u64) -> u64
    requires d <= 4, x <= 100
    returns rec_spec(d, x)
    decreases d
    trace depends on d, x
{rec_stack_line}
{{
    stack let saved_x: u64 := x
    let t := leaf_h(saved_x)
    if d == 0 {{ return t }}
    return rec_h(d - 1, saved_x)
}}

fn top_entry(d: u64, x: u64) -> u64
    requires d <= 4, x <= 100
    returns rec_spec(d, x)
    trace depends on d, x
    stack 512
{{
    return rec_h(d, x)
}}
"""


class RecursiveStackAutoTests(unittest.TestCase):
    def test_01_private_recursive_helper_omitted_stack_auto_computes(self):
        src = _base_prog("")
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                st, msg = _pack(src, "top_entry", arch)
                self.assertEqual(st, "shown", msg)

    def test_02_compile_time_under_base_gives_exact_formula_and_fixes_program(self):
        src = _base_prog("    stack 8 + 2 * d")
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                with self.assertRaises(ode_unified.UnifiedErr) as cm:
                    parsed = ode_unified.parse_unified(src, "t.ode", c_abi_fn="top_entry")
                    ode_unified.target_source_view(parsed, arch, "t.ode")
                err = str(cm.exception)
                self.assertIn("exceeding base 8", err)
                self.assertIn("not a tail jump", err)
                self.assertIn("omit `stack` on this private helper", err)
                m = re.search(r"use `stack (\d+ \+ \d+ \* d)`", err)
                self.assertIsNotNone(m, err)
                # Applying the exact suggested formula must verify `shown` on both verifiers!
                fixed = _base_prog(f"    stack {m.group(1)}")
                st, msg = _pack(fixed, "top_entry", arch)
                self.assertEqual(st, "shown", msg)

    def test_03_prover_stack_refusal_gives_exact_formula_and_fixes_program(self):
        # Base 64 passes compile-time local_stk check, yet slope `2 * d` (and/or base + callees)
        # fails in the verifier; CLI diagnostic must emit exact `stack C + D * d` that fixes it.
        src = _base_prog("    stack 64 + 2 * d")
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                rc, out = _pack_cli(src, "top_entry", arch)
                self.assertEqual(rc, 1, out)
                self.assertIn("more stack than this function's contract allows", out)
                self.assertIn("not a tail jump", out)
                self.assertIn("omit `stack` on this private helper", out)
                m = re.search(r"use at least `stack (\d+ \+ \d+ \* d)`", out)
                self.assertIsNotNone(m, out)
                fixed = _base_prog(f"    stack {m.group(1)}")
                st, msg = _pack(fixed, "top_entry", arch)
                self.assertEqual(st, "shown", msg)

    def test_04_entry_recursive_fn_omits_private_helper_advice(self):
        src = """
def cnt(d) { if d == 0 then 0 else cnt(d - 1) }

fn entry_rec(d: u64) -> u64
    requires d <= 4
    returns cnt(d)
    decreases d
    trace depends on d
    stack 8 + 2 * d
{
    stack let tmp: u64 := d
    if tmp == 0 { return 0 }
    return entry_rec(tmp - 1)
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                with self.assertRaises(ode_unified.UnifiedErr) as cm:
                    parsed = ode_unified.parse_unified(src, "t.ode", c_abi_fn="entry_rec")
                    ode_unified.target_source_view(parsed, arch, "t.ode")
                err = str(cm.exception)
                self.assertIn("exceeding base 8", err)
                self.assertIn("not a tail jump", err)
                self.assertNotIn("omit `stack` on this private helper", err)
                m = re.search(r"use `stack (\d+ \+ \d+ \* d)`", err)
                self.assertIsNotNone(m, err)
                fixed = src.replace("stack 8 + 2 * d", f"stack {m.group(1)}")
                st, msg = _pack(fixed, "entry_rec", arch)
                self.assertEqual(st, "shown", msg)


if __name__ == "__main__":
    unittest.main()
