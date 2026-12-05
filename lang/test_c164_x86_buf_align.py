#!/usr/bin/env python3
"""Causal test for Commit 164 (Bug #3 from v4-c162 transcripts):
8-byte ABI stack alignment on x86-64 (symmetric with 16-byte on AArch64).

1. A caller passing a local stack `buf tmp[16]` to word-writing callees
   requiring `aligned(dst, 4)` (implicit on `4 u32`) and `aligned(dst, 8)`
   verifies cleanly on BOTH x86-64 and AArch64 under BOTH Lean 4 `odeverify`
   and standalone Rust `ode-verify2`.
2. Soundness guard: `aligned(dst, 16)` on a local stack `buf` is accepted on
   AArch64 (`sp % 16 == 0`) and refused on x86-64 (entry `rsp % 16 == 8`).
"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode_audit


SRC_ALIGN4_AND_8 = """\
def id4(ws) { ws }

fn write_al4(dst: 4 u32, src: 4 u32)
    requires disjoint(dst, src, 1)
    ensures dst = id4(src)
    trace depends on nothing
{
    let v: u32x4 := src.u32x4(0)
    dst.u32x4(0) := v
}

fn write_al8(dst: 4 u32, src: 4 u32)
    requires aligned(dst, 8), disjoint(dst, src, 1)
    ensures dst = id4(src)
    trace depends on nothing
{
    let v: u32x4 := src.u32x4(0)
    dst.u32x4(0) := v
}

fn caller_local_buf(out: 4 u32, inp: 4 u32)
    requires disjoint(out, inp, 1)
    ensures out = id4(inp)
    trace depends on nothing
    stack 128
{
    buf tmp[16] align 16
    let z: u32x4 := inp.u32x4(0)
    tmp.u32x4(0) := z
    write_al4(tmp, inp)
    write_al8(tmp, inp)
    let r: u32x4 := tmp.u32x4(0)
    out.u32x4(0) := r
}
"""

SRC_ALIGN16_CALLEE = """\
def id4(ws) { ws }

fn write_al16(dst: 4 u32, src: 4 u32)
    requires aligned(dst, 16), disjoint(dst, src, 1)
    ensures dst = id4(src)
    trace depends on nothing
{
    let v: u32x4 := src.u32x4(0)
    dst.u32x4(0) := v
}

fn caller_al16(out: 4 u32, inp: 4 u32)
    requires disjoint(out, inp, 1)
    ensures out = id4(inp)
    trace depends on nothing
    stack 128
{
    buf tmp[16] align 16
    let z: u32x4 := inp.u32x4(0)
    tmp.u32x4(0) := z
    write_al16(tmp, inp)
    let r: u32x4 := tmp.u32x4(0)
    out.u32x4(0) := r
}
"""


class Commit164StackAlignTests(unittest.TestCase):
    def test_01_local_buf_satisfies_aligned4_and_aligned8_both_arches(self):
        with tempfile.TemporaryDirectory(prefix="ode_c164_") as td:
            src = os.path.join(td, "al.ode")
            with open(src, "w", encoding="utf-8") as f:
                f.write(SRC_ALIGN4_AND_8)
            for arch in ("x86_64", "arm64"):
                with self.subTest(arch=arch):
                    res = ode_audit.pack_verified(
                        src, None,
                        os.path.join(td, f"{arch}.o"),
                        os.path.join(td, f"{arch}.proof"),
                        fn_name="caller_local_buf", target=arch, c_abi=True,
                        verifier="both",
                    )
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"], arch)
                    self.assertTrue(res["verifiers"]["verify2"]["ok"], arch)

    def test_02_aligned16_accepted_on_arm64_and_refused_on_x86_64(self):
        """Soundness guard: AArch64 `sp % 16 == 0` satisfies `aligned(tmp, 16)`,
        whereas x86-64 entry `rsp % 16 == 8` cannot prove 16-byte alignment at `rsp + 16*k`."""
        with tempfile.TemporaryDirectory(prefix="ode_c164_16_") as td:
            src = os.path.join(td, "al16.ode")
            with open(src, "w", encoding="utf-8") as f:
                f.write(SRC_ALIGN16_CALLEE)
            res_arm = ode_audit.pack_verified(
                src, None,
                os.path.join(td, "arm64.o"),
                os.path.join(td, "arm64.proof"),
                fn_name="caller_al16", target="arm64", c_abi=True,
                verifier="both",
            )
            self.assertEqual(res_arm["verdict"], "shown")
            self.assertTrue(res_arm["verifiers"]["odeverify"]["ok"])
            self.assertTrue(res_arm["verifiers"]["verify2"]["ok"])
            with self.assertRaises(ode_audit.PackProofError) as cm:
                ode_audit.pack_verified(
                    src, None,
                    os.path.join(td, "x86.o"),
                    os.path.join(td, "x86.proof"),
                    fn_name="caller_al16", target="x86_64", c_abi=True,
                    verifier="both",
                )
            self.assertIn("16-byte aligned", str(cm.exception))


if __name__ == "__main__":
    unittest.main()
