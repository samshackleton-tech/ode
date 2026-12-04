#!/usr/bin/env python3
"""Causal tests for Task 4: value-producing comparisons, boolean `&&`/`||` in `if`/`while`,
and contract `writes` alongside/without `ensures`."""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def _pack_both(src, arch, fn=None):
    with tempfile.TemporaryDirectory(prefix="t4_erg_") as td:
        p = os.path.join(td, "t4.ode")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src)
        out_o = os.path.join(td, "t4.o")
        out_p = os.path.join(td, "t4.proof")
        cmd = [
            sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"),
            "pack", p, "--target", arch, "--out", out_o, "--proof", out_p, "--verifier", "both",
        ]
        if fn:
            cmd += ["--fn", fn]
        return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)


SRC_VALUE_CMP = """\
def lt01(a, b) { if a < b then 1 else 0 }
def ne01(a, b) { if a != b then 1 else 0 }
def ge01(a, b) { if a >= b then 1 else 0 }

fn cmp_let_and_sum(a: u64, b: u64, c: u64) -> u64
    requires a < 1000, b < 1000, c < 1000
    returns lt01(a, b) + lt01(b, c) + ge01(a, c) below 16
    trace depends on nothing
{
    let x: u64 := a < b
    var y: u64 := 0
    y := a >= c
    let s: u64 := x + (b < c) + y
    return s
}

fn cmp_direct_return(a: u64, b: u64) -> u64
    requires a < 1000, b < 1000
    returns ne01(a, b) below 2
    trace depends on nothing
{
    return a != b
}
"""

SRC_BOOL_IF = """\
def in_range(a, b, c) {
    if a < b then (if b < c then 1 else 0) else 0
}

fn check_and_or(a: u64, b: u64, c: u64) -> u64
    requires a < 1000, b < 1000, c < 1000
    returns in_range(a, b, c) below 2
    trace depends on a, b, c
{
    if a < b && b < c {
        return 1
    }
    if a >= b || b >= c {
        return 0
    }
    return 0
}
"""

SRC_WRITES_AND_ENSURES = """\
def first_byte(inp) { inp[0] }

fn copy_redundant_writes(out: 16 bytes, inp: n bytes, n: u64)
    requires n >= 1
    requires disjoint(out, inp, 1)
    writes out
    ensures out[0..1] = inp[0..1]
{
    let b := inp[0]
    out[0] := b
}

fn scratch_only_writes(scratch: 16 bytes, inp: n bytes, n: u64) -> u64
    requires n >= 1
    requires disjoint(scratch, inp, 1)
    writes scratch
    returns first_byte(inp) below 256
{
    let b := inp[0]
    scratch[0] := b ^ 1
    return b
}
"""

SRC_WRITES_SCALAR_BAD = """\
fn bad_writes_scalar(x: u64) -> u64
    requires x < 100
    writes x
    returns x below 100
{
    return x
}
"""


class TestErgonomicsCmpAndWrites(unittest.TestCase):
    def test_01_value_producing_comparisons_dual_verified(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_VALUE_CMP, arch)
            self.assertEqual(r.returncode, 0, f"value_cmp/{arch}:\n{r.stdout}\n{r.stderr}")

    def test_02_boolean_and_or_in_if(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_BOOL_IF, arch)
            self.assertEqual(r.returncode, 0, f"bool_if/{arch}:\n{r.stdout}\n{r.stderr}")

    def test_03_contract_writes_scratch_and_redundant_ensures(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_WRITES_AND_ENSURES, arch)
            self.assertEqual(r.returncode, 0, f"writes_ensures/{arch}:\n{r.stdout}\n{r.stderr}")

    def test_04_writes_on_scalar_refused(self):
        r = _pack_both(SRC_WRITES_SCALAR_BAD, "x86_64")
        self.assertNotEqual(r.returncode, 0, "expected `writes x` on scalar param to be refused")
        self.assertIn("not a writable buffer parameter", r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()
