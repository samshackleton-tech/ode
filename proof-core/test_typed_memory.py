#!/usr/bin/env python3
"""Causal tests for Task 1: Typed Memory Regions (`N bytes` fixed byte runs vs. `N u32` 4-byte aligned word runs).

- `a: N bytes` is a true fixed-length byte run (byte-addressed `a[i]`, unaligned `.u32(off)`, `len(a) == N`),
  taking 1 register in the ABI and supporting byte-level specs identically to `n bytes`.
- `a: N u32` is an explicit fixed-length 32-bit word run (`4 * N` bytes, ALWAYS 4-byte aligned via automatic
  `align a 4`), mapped to word-mode `fixed`/`inout` runs with direct word specs (no `words(...)`/`bytes_of(...)`).
"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (os.path.join(ROOT, "lang"), os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)


def _pack_both(src, arch, fn=None):
    with tempfile.TemporaryDirectory(prefix="t1_tmem_") as td:
        p = os.path.join(td, "t1.ode")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src)
        out_o = os.path.join(td, "t1.o")
        out_p = os.path.join(td, "t1.proof")
        cmd = [
            sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"),
            "pack", p, "--target", arch, "--out", out_o, "--proof", out_p, "--verifier", "both",
        ]
        if fn:
            cmd += ["--fn", fn]
        return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)


def _check_ode(src, arch, fn=None):
    with tempfile.TemporaryDirectory(prefix="t1_tmem_chk_") as td:
        p = os.path.join(td, "t1.ode")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src)
        cmd = [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"), "check", p, "--target", arch]
        if fn:
            cmd += ["--fn", fn]
        return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)


SRC_FIXED_BYTES = """\
def xor_bytes(a, b, n) {
    if n == 0 then []
    else xor_bytes(a, b, n - 1) ++ [a[n - 1] ^ b[n - 1]]
}

fn xor_fixed16(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = xor_bytes(a, b, 16)
{
    for i in 0..16
        writes out[.. i] = xor_bytes(a, b, i)
    {
        let x: u8 := a[i]
        let y: u8 := b[i]
        out[i] := x ^ y
    }
}

def unaligned_u32_at_1(a) {
    a[1] + 256 * a[2] + 65536 * a[3] + 16777216 * a[4]
}

fn load_unaligned_fixed16(a: 16 bytes) -> u32
    returns unaligned_u32_at_1(a)
{
    return a.u32(1)
}
"""

SRC_FIXED_BYTES_OOB = """\
fn bad_oob16(a: 16 bytes) -> u8
    returns a[0]
{
    return a[16]
}
"""

SRC_FIXED_U32 = """\
def add4(a, b) {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]]
}

fn add_words4(out: 4 u32, a: 4 u32, b: 4 u32)
    requires disjoint(out, a, b, 1)
    ensures out = add4(a, b)
{
    let va: u32x4 := a.u32x4(0)
    let vb: u32x4 := b.u32x4(0)
    out.u32x4(0) := va + vb
}
"""

SRC_U32_ALIGNMENT_OK = """\
def id4(w) {
    [w[0], w[1], w[2], w[3]]
}

fn copy_words4(out: 4 u32, w: 4 u32)
    requires disjoint(out, w, 1)
    ensures out = id4(w)
{
    let v: u32x4 := w.u32x4(0)
    out.u32x4(0) := v
}

fn call_aligned_ok(out: 4 u32, raw: 32 bytes)
    requires disjoint(out, raw, 1)
    requires aligned(raw, 4)
    ensures out = id4(words(raw[0 .. 16]))
{
    copy_words4(out, raw)
}
"""

SRC_U32_ALIGNMENT_BAD = """\
def id4(w) {
    [w[0], w[1], w[2], w[3]]
}

fn copy_words4(out: 4 u32, w: 4 u32)
    requires disjoint(out, w, 1)
    ensures out = id4(w)
{
    let v: u32x4 := w.u32x4(0)
    out.u32x4(0) := v
}

fn call_unaligned_bad(out: 4 u32, raw: 32 bytes)
    requires disjoint(out, raw, 1)
    ensures out = id4(words(raw[0 .. 16]))
{
    copy_words4(out, raw)
}
"""

SRC_FIXED_TO_DYN_CALL = """\
fn first_dyn(p: n bytes, n: u64) -> u64
    requires n >= 1
    requires n <= 64
    returns p[0] below 256
    trace depends on n
{
    return p[0]
}

fn call_from_fixed16(a: 16 bytes) -> u64
    returns a[0] below 256
{
    return first_dyn(a, 16)
}

fn peek_fixed16(a: 16 bytes) -> u64
    returns a[15] below 256
{
    return a[15]
}

fn call_fixed16_from_dyn(p: n bytes, n: u64) -> u64
    requires n >= 16
    returns p[15] below 256
    trace depends on n
{
    return peek_fixed16(p)
}
"""

SRC_FIXED_TO_DYN_OOB = """\
fn first_dyn(p: n bytes, n: u64) -> u64
    requires n >= 1
    requires n <= 64
    returns p[0] below 256
    trace depends on n
{
    return p[0]
}

fn call_from_fixed16_oob(a: 16 bytes) -> u64
    returns a[0] below 256
{
    return first_dyn(a, 17)
}
"""


class TestTypedMemory(unittest.TestCase):
    def test_01_fixed_bytes_read_write_and_unaligned_dual_verified(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_FIXED_BYTES, arch)
            self.assertEqual(r.returncode, 0, f"fixed_bytes/{arch}:\n{r.stdout}\n{r.stderr}")

    def test_02_fixed_bytes_oob_refused(self):
        r = _check_ode(SRC_FIXED_BYTES_OOB, "x86_64")
        self.assertNotEqual(r.returncode, 0, f"expected OOB on `a: 16 bytes` to be refused:\n{r.stdout}\n{r.stderr}")

    def test_03_fixed_u32_words_dual_verified_and_auto_aligned(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_FIXED_U32, arch)
            self.assertEqual(r.returncode, 0, f"fixed_u32/{arch}:\n{r.stdout}\n{r.stderr}")

    def test_04_unaligned_bytes_passed_to_u32_callee_refused(self):
        for arch in ("x86_64", "arm64"):
            r_ok = _pack_both(SRC_U32_ALIGNMENT_OK, arch)
            self.assertEqual(r_ok.returncode, 0, f"aligned_ok/{arch}:\n{r_ok.stdout}\n{r_ok.stderr}")
            r_bad = _pack_both(SRC_U32_ALIGNMENT_BAD, arch)
            self.assertNotEqual(
                r_bad.returncode, 0,
                f"expected unaligned `raw: 32 bytes` passed to `w: 4 u32` to be refused ({arch}):\n{r_bad.stdout}\n{r_bad.stderr}",
            )
            combined = r_bad.stdout + r_bad.stderr
            self.assertIn("4-byte aligned", combined, f"expected 4-byte alignment refusal ({arch}), got:\n{combined}")

    def test_05_fixed_bytes_to_dynamic_bytes_call_ok_and_oob_refused(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_FIXED_TO_DYN_CALL, arch)
            self.assertEqual(r.returncode, 0, f"fixed_to_dyn/{arch}:\n{r.stdout}\n{r.stderr}")
        r_bad = _check_ode(SRC_FIXED_TO_DYN_OOB, "x86_64", fn="call_from_fixed16_oob")
        self.assertNotEqual(
            r_bad.returncode, 0,
            f"expected passing `16 bytes` with len=17 to be refused:\n{r_bad.stdout}\n{r_bad.stderr}",
        )


if __name__ == "__main__":
    unittest.main()
