#!/usr/bin/env python3
"""Causal regression tests for Commit 163 (isolated from v4-c162 transcripts).

1. Grouped `stack(<arch>) kn, out, k` accepts buffer parameters identically to
   `stack(<arch>) kn: N bytes` in the parameter header (dual-verified on both ISAs).
2. `prove.py`'s nested `t open` guard inside `need held` preserves `spec_fuel_proof`
   so `ode check` reports the real `return` spec failure rather than replaying an
   empty proof and blaming the first `add` with a bogus `need entail`.
"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode_audit


SRC_GROUPED_BUF_STACK = """\
def sum2(a, b, k) { a[0] + b[0] + k }

fn add_bufs(a: 8 bytes, b: 8 bytes, k: u64) -> u64
    requires k <= 100
    returns sum2(a, b, k)
    trace depends on a, b, k
    stack 64
{
    stack(x86_64) a, b, k
    stack(arm64) a, b, k
    return a[0] + b[0] + k
}
"""

SRC_QR_PAIR = """\
use spec = "yj67ehtjkbkjlab72wt5jfllmensvh7oylp2pzva4i3isclrtxkq"

inline fn quarter(var a: u64, var b: u64, var c: u64, var d: u64) {
    a := (a + b) & 4294967295
    d := d ^ a
    d := ((d * 65536) & 4294967295) | (d >> 16)
    c := (c + d) & 4294967295
    b := b ^ c
    b := ((b * 4096) & 4294967295) | (b >> 20)
    a := (a + b) & 4294967295
    d := d ^ a
    d := ((d * 256) & 4294967295) | (d >> 24)
    c := (c + d) & 4294967295
    b := b ^ c
    b := ((b * 128) & 4294967295) | (b >> 25)
}

fn qr_pair(a: u64, b: u64, c: u64, d: u64, w: u64) -> u64
    requires w < 4
    returns spec.qr2(a, b, c, d, w)
    trace depends on w
{
    var al := a & 4294967295
    var bl := b & 4294967295
    var cl := c & 4294967295
    var dl := d & 4294967295
    var ah := a >> 32
    var bh := b >> 32
    var ch := c >> 32
    var dh := d >> 32
    quarter(al, bl, cl, dl)
    quarter(ah, bh, ch, dh)
    if w == 0 { return al + 4294967296 * ah }
    if w == 1 { return bl + 4294967296 * bh }
    if w == 2 { return cl + 4294967296 * ch }
    return dl + 4294967296 * dh
}
"""


class Commit163FixesTests(unittest.TestCase):
    def test_01_grouped_stack_accepts_buffer_params_both_arches(self):
        with tempfile.TemporaryDirectory(prefix="ode_c163_buf_") as td:
            src = os.path.join(td, "buf_stk.ode")
            with open(src, "w", encoding="utf-8") as f:
                f.write(SRC_GROUPED_BUF_STACK)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        src, None,
                        os.path.join(td, f"{arch}.o"),
                        os.path.join(td, f"{arch}.proof"),
                        fn_name="add_bufs", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"], arch)
                    self.assertTrue(res["verifiers"]["verify2"]["ok"], arch)

    def test_02_need_held_tail_opens_preserves_proof_location(self):
        """When `need held` clips a deep non-matching spec tree, `ode check` must
        point at the real `return` spec failure, NOT replay an empty proof to the first `add`."""
        with tempfile.TemporaryDirectory(prefix="ode_c163_qr_") as td:
            src = os.path.join(td, "qr.ode")
            with open(src, "w", encoding="utf-8") as f:
                f.write(SRC_QR_PAIR)
            store = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    r = subprocess.run(
                        [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"),
                         "check", src, "--target", arch, "--store", store],
                        capture_output=True, text=True,
                    )
                    out = r.stdout + "\n" + r.stderr
                    self.assertNotEqual(r.returncode, 0)
                    # Must NOT replay an empty proof and blame line 32 `quarter(al, ...)` with `need entail ... >= 0`!
                    self.assertNotIn("need entail", out, f"{arch} reported bogus need entail:\n{out}")
                    self.assertNotIn("line 32", out, f"{arch} blamed line 32 instead of return:\n{out}")
                    self.assertIn("return ", out, f"{arch} did not point at return line:\n{out}")


if __name__ == "__main__":
    unittest.main()
