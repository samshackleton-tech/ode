#!/usr/bin/env python3
"""Causal tests for Task 3: register-allocation ergonomics.

1. `_scratch_pool` borrows unused caller-saved GPRs when fixed scratch regs are full
   (including inside multi-argument calls without clobbering marshaled arg regs).
2. `stack for i in lo..hi` / `stack(x86_64) for i in lo..hi` places a call-live
   loop counter in a dedicated stack slot.
3. Multi-var `stack(x86_64) a, b, c` / `stack a, b, c` declarations place named
   params, locals, and `for` counters on the stack in one line, and reject unknown
   or `buf` names cleanly.
"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import ode_hl
import ode_unified


def _check_ode(src, arch, fn=None):
    with tempfile.TemporaryDirectory(prefix="t3_reg_") as td:
        p = os.path.join(td, "t3.ode")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src)
        cmd = [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"), "check", p, "--target", arch]
        if fn:
            cmd += ["--fn", fn]
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
        if r.returncode != 0:
            return r
        out_o = os.path.join(td, "t3.o")
        out_p = os.path.join(td, "t3.proof")
        rp = subprocess.run(
            [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"), "pack", p, "--target", arch,
             "--out", out_o, "--proof", out_p, "--verifier", "both"],
            cwd=ROOT, capture_output=True, text=True,
        )
        if rp.returncode != 0:
            return rp
        return subprocess.CompletedProcess(r.args, 0, stdout=r.stdout + "\n" + rp.stdout, stderr=r.stderr + rp.stderr)


SRC_DEEP_EXPR = """\
def id3(a, b, c) { a + b + c }

fn add3(a: u64, b: u64, c: u64) -> u64
    requires a < 65536
    requires b < 65536
    requires c < 65536
    returns id3(a, b, c) below 262144
{
    return a + b + c
}

fn deep_expr(a: u64, b: u64) -> u64
    requires a < 256
    requires b < 256
    returns (((a * 2) % 256) + ((a / 128) * 27)) + (((b * 2) % 256) + ((b / 128) * 27))
{
    return (((a * 2) & 255) + ((a >> 7) * 27)) + (((b * 2) & 255) + ((b >> 7) * 27))
}

fn deep_in_call(a: u64, b: u64) -> u64
    requires a < 256
    requires b < 256
    returns id3(
        a,
        (((a * 2) % 256) + ((a / 128) * 27)) + (((b * 2) % 256) + ((b / 128) * 27)),
        ((a + 1) + (b + 2)) + ((a + 3) + (b + 4))
    ) below 262144
{
    return add3(
        a,
        (((a * 2) & 255) + ((a >> 7) * 27)) + (((b * 2) & 255) + ((b >> 7) * 27)),
        ((a + 1) + (b + 2)) + ((a + 3) + (b + 4))
    )
}
"""

SRC_STACK_FOR = """\
fn clob6(x0: u64, x1: u64, x2: u64, x3: u64, x4: u64, x5: u64) -> u64
    requires x0 < 1000, x1 < 1000, x2 < 1000, x3 < 1000, x4 < 1000, x5 < 1000
    returns x0 + x1 + x2 + x3 + x4 + x5 below 10000
{
    x0 := x0 + 1
    x1 := x1 + 1
    x2 := x2 + 1
    x3 := x3 + 1
    x4 := x4 + 1
    x5 := x5 + 1
    return (x0 + x1 + x2 + x3 + x4 + x5) - 6
}

fn sum_with_stack_for(a: u64, b: u64, c: u64, d: u64, e: u64, n: u64) -> u64
    requires a < 1000
    requires b < 1000
    requires c < 1000
    requires d < 1000
    requires e < 1000
    requires n < 100
    returns 2 * a + 2 * b + c + d + e + 6 * n + 1 below 1000000
    trace depends on n
{
    var acc: u64 := a + b
    let k: u64 := b
    let k2: u64 := a + 1
    stack(x86_64) for i in 0..n
        maintains acc == a + b + 6 * i
    {
        let t := clob6(1, 1, 1, 1, 1, 1)
        acc := acc + t
    }
    return acc + c + d + e + k + k2
}
"""

SRC_MULTI_STACK_DECL = """\
fn clob6(x0: u64, x1: u64, x2: u64, x3: u64, x4: u64, x5: u64) -> u64
    requires x0 < 1000, x1 < 1000, x2 < 1000, x3 < 1000, x4 < 1000, x5 < 1000
    returns x0 + x1 + x2 + x3 + x4 + x5 below 10000
{
    x0 := x0 + 1
    x1 := x1 + 1
    x2 := x2 + 1
    x3 := x3 + 1
    x4 := x4 + 1
    x5 := x5 + 1
    return (x0 + x1 + x2 + x3 + x4 + x5) - 6
}

fn multi_stack_fn(a: u64, b: u64, c: u64, d: u64, e: u64, n: u64) -> u64
    requires a < 1000
    requires b < 1000
    requires c < 1000
    requires d < 1000
    requires e < 1000
    requires n < 100
    returns a + b + c + d + e + 6 * n below 1000000
    trace depends on n
{
    stack(x86_64) c, d, acc, i
    var acc: u64 := a + b
    for i in 0..n
        maintains acc == a + b + 6 * i
    {
        let t := clob6(1, 1, 1, 1, 1, 1)
        acc := acc + t
    }
    return acc + c + d + e
}
"""


class TestRegAllocErgonomics(unittest.TestCase):
    def test_01_scratch_pool_borrows_unused_caller_regs(self):
        for arch in ("x86_64", "arm64"):
            r = _check_ode(SRC_DEEP_EXPR, arch)
            self.assertEqual(r.returncode, 0, f"deep_expr/{arch}:\n{r.stdout}\n{r.stderr}")
            self.assertIn("shown:", r.stdout)

    def test_02_stack_for_counter_live_across_call(self):
        for arch in ("x86_64", "arm64"):
            r = _check_ode(SRC_STACK_FOR, arch)
            self.assertEqual(r.returncode, 0, f"stack_for/{arch}:\n{r.stdout}\n{r.stderr}")
            self.assertIn("shown:", r.stdout)
        # Without `stack(x86_64)`, x86_64 must refuse with no free register
        no_stk = SRC_STACK_FOR.replace("stack(x86_64) for i", "for i")
        parsed = ode_unified.parse_unified(no_stk, "t.ode", c_abi_fn="sum_with_stack_for")
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.target_source_view(parsed, "x86_64", "t.ode")
        self.assertIn("no free register", str(ctx.exception))

    def test_03_multi_var_stack_decl_params_locals_and_for(self):
        for arch in ("x86_64", "arm64"):
            r = _check_ode(SRC_MULTI_STACK_DECL, arch)
            self.assertEqual(r.returncode, 0, f"multi_stack/{arch}:\n{r.stdout}\n{r.stderr}")
            self.assertIn("shown:", r.stdout)
        # Verify x86_64 puts c, d, acc, i on stack while arm64 keeps them in regs
        parsed = ode_unified.parse_unified(SRC_MULTI_STACK_DECL, "t.ode", c_abi_fn="multi_stack_fn")
        fn_node = [f for f in parsed["fns"] if f["name"] == "multi_stack_fn"][0]
        loc_x86 = {nm: loc for nm, _role, loc, _note in fn_node["impls"]["x86_64"]["hl_meta"]["var_map"]}
        loc_arm = {nm: loc for nm, _role, loc, _note in fn_node["impls"]["arm64"]["hl_meta"]["var_map"]}
        for v in ("c", "d", "acc", "i"):
            self.assertTrue(loc_x86[v].startswith("[sp+"), f"expected {v} on x86_64 stack, got {loc_x86[v]}")
            self.assertFalse(loc_arm[v].startswith("[sp+"), f"expected {v} in arm64 reg, got {loc_arm[v]}")

    def test_04_multi_var_stack_decl_rejects_unknown_or_buf(self):
        bad_unknown = """\
fn f(a: u64) -> u64
    requires a < 100
    returns a
{
    stack(x86_64) nonexistent
    return a
}
"""
        parsed = ode_unified.parse_unified(bad_unknown, "t.ode", c_abi_fn="f")
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            ode_unified.target_source_view(parsed, "x86_64", "t.ode")
        self.assertIn("unknown variable `nonexistent`", str(ctx.exception))

        bad_buf = """\
fn f(a: u64) -> u64
    requires a < 100
    returns a
{
    stack(x86_64) tmp
    buf tmp[16]
    return a
}
"""
        parsed2 = ode_unified.parse_unified(bad_buf, "t.ode", c_abi_fn="f")
        with self.assertRaises(ode_unified.UnifiedErr) as ctx2:
            ode_unified.target_source_view(parsed2, "x86_64", "t.ode")
        self.assertIn("buffer `tmp`", str(ctx2.exception))


if __name__ == "__main__":
    unittest.main()
