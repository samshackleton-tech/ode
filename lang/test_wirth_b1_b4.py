#!/usr/bin/env python3
"""Causal tests for Group B1 (`buf.u16` removed -> explicit bytes / `std/bytes.ode` `load_u16_le`)
and Group B4 (compound `select(a && b, ...)` and silent `_speculative_wrap` removed)."""
import os, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit, ode_unified

ODEVERIFY = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")
ODEPROVE = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeprove")
VERIFY2 = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")


def _have_bins():
    return os.path.exists(ODEVERIFY) and os.path.exists(ODEPROVE) and os.path.exists(VERIFY2)


def _compile_err(src, fn_name, target):
    try:
        u = ode_unified.parse_unified(src, "t.ode", c_abi_fn=fn_name)
    except Exception as exc:
        return str(exc)
    f = next(x for x in u["fns"] if x["name"] == fn_name)
    im = f["impls"][target]
    return im.get("hl_err")


def _pack(src, fn_name, target, stores=None):
    with tempfile.TemporaryDirectory() as d:
        sp = os.path.join(d, "t.ode")
        op = os.path.join(d, "t.o")
        pp = os.path.join(d, "t.proof")
        with open(sp, "w", encoding="utf-8") as f:
            f.write(src)
        return ode_audit.pack_verified(
            sp, None, op, pp, fn_name=fn_name, target=target, c_abi=True,
            stores=stores or [os.path.join(ROOT, "std")], verifier="both",
        )


def _std_bytes_hash():
    return ode_unified.module_hash_file(os.path.join(ROOT, "std", "bytes.ode"))


class TestWirthB1B4(unittest.TestCase):
    def test_01_u16_load_refused_with_actionable_fix(self):
        src = (
            "fn load16(buf: n bytes, n: number, off: u64) -> u64\n"
            "  requires n >= 8, off + 2 <= n\n"
            "  returns buf[off] + 256 * buf[off + 1]\n"
            "  trace depends on buf, n, off\n"
            "  stack 0\n"
            "{\n"
            "  return buf.u16(off)\n"
            "}\n"
        )
        for arch in ("x86_64", "arm64"):
            err = _compile_err(src, "load16", arch)
            self.assertIsNotNone(err, f"buf.u16 must be refused on {arch}")
            self.assertIn("load_u16_le", err, err)
            self.assertIn("<< 8", err, err)

    def test_02_compound_select_refused_with_actionable_fix(self):
        src_and = (
            "def is_upper(c) { if 65 <= c && c <= 90 then 1 else 0 }\n"
            "fn f_and(c: u8) -> u64\n"
            "  returns is_upper(c)\n"
            "  trace depends on\n"
            "  stack 0\n"
            "{\n"
            "  return select(65 <= c && c <= 90, 1, 0)\n"
            "}\n"
        )
        src_or = (
            "def is_sym(c) { if c == 43 || c == 47 then 1 else 0 }\n"
            "fn f_or(c: u8) -> u64\n"
            "  returns is_sym(c)\n"
            "  trace depends on\n"
            "  stack 0\n"
            "{\n"
            "  return select(c == 43 || c == 47, 1, 0)\n"
            "}\n"
        )
        for src, fn in ((src_and, "f_and"), (src_or, "f_or")):
            for arch in ("x86_64", "arm64"):
                err = _compile_err(src, fn, arch)
                self.assertIsNotNone(err, f"compound select must be refused on {arch} for {fn}")
                self.assertIn("single comparison", err, err)

    @unittest.skipUnless(_have_bins(), "odeverify, odeprove, and ode-verify2 required")
    def test_03_std_bytes_load_u16_le_dual_verifies(self):
        h = _std_bytes_hash()
        src = (
            f'use bmod = "{h}"\n'
            "fn load16(buf: n bytes, n: number, off: u64) -> u64\n"
            "  requires n >= 8, off + 2 <= n\n"
            "  returns buf[off] + 256 * buf[off + 1]\n"
            "  trace depends on buf, n, off\n"
            "  stack 0\n"
            "{\n"
            "  return bmod.load_u16_le(buf, off)\n"
            "}\n"
        )
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "load16", arch)
            self.assertEqual(res["verdict"], "shown", arch)

    @unittest.skipUnless(_have_bins(), "odeverify, odeprove, and ode-verify2 required")
    def test_04_select_no_silent_speculative_wrap(self):
        # Checked `c - 65` inside select arm MUST NOT silently rewrite to wrapping `c -% 65`:
        # when c == 0, `c - 65` underflows before cmov/csel, so prover MUST refuse!
        src_checked = (
            "def cap_val(c) { if 65 <= c && c <= 90 then c - 65 else 255 }\n"
            "fn f_checked(c: u8) -> u64\n"
            "  returns cap_val(c)\n"
            "  trace depends on\n"
            "  stack 0\n"
            "{\n"
            "  return select((c -% 65) <= 25, c - 65, 255)\n"
            "}\n"
        )
        for arch in ("x86_64", "arm64"):
            with self.assertRaises(ode_audit.PackProofError, msg=f"checked c - 65 in select arm must refuse on {arch}"):
                _pack(src_checked, "f_checked", arch)

        # Explicit wrapping `c -% 65` verifies cleanly on both arches!
        src_wrap = src_checked.replace("c - 65, 255", "c -% 65, 255").replace("f_checked", "f_wrap")
        for arch in ("x86_64", "arm64"):
            res = _pack(src_wrap, "f_wrap", arch)
            self.assertEqual(res["verdict"], "shown", arch)

    @unittest.skipUnless(_have_bins(), "odeverify, odeprove, and ode-verify2 required")
    def test_05_atomic_and_negated_select_1_to_1(self):
        src = (
            "def min2(a, b) { if a <= b then a else b }\n"
            "fn f_min(a: u64, b: u64) -> u64\n"
            "  returns min2(a, b)\n"
            "  trace depends on\n"
            "  stack 0\n"
            "{\n"
            "  return select(!(a > b), a, b)\n"
            "}\n"
        )
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "f_min", arch)
            self.assertEqual(res["verdict"], "shown", arch)


if __name__ == "__main__":
    unittest.main()
