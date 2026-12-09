"""Dual-ISA, dual-verifier tests for multi-word local stack-buffer proof reuse
(Option A of paper/PROPOSALS/packed-return-projection-bound.md: M1=0, M2=0).

Covers:
1. Direct 2x64-bit word sum from one byte-ensuring call (`tmp.u64(0) +% tmp.u64(8)`),
   exercising `derive_divmod` nested Euclidean division cuts + linear-form quotient cuts
   and `need held`-aware `nearGoal` wrapper collapse.
2. Full 8-limb (64-byte) opaque recursive computation reused via `buf tmp[64]` + `place`,
   exercising `Advice.lean` `nearGoal` filtering across 64 byte hypotheses.
3. 4x32-bit word reuse via `tmp.u32(0..12)` + `place`.
4. Negative check: claiming the wrong limb index (`rec_w(a, 11)` for `tmp.u64(0)`) is refused.
"""

import os
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "proof-core"), str(ROOT / "kcheck")]
import ode_audit

TARGETS = ("x86_64", "arm64")

SRC_U64 = """
def rec_w(a, n) {
    if n == 0 then (a * 3 + 7) % 18446744073709551616
    else (rec_w(a, n - 1) + 1234567890123) % 18446744073709551616
}
def eight_byte(a, i) {
    if i % 8 == 0 then rec_w(a, 10 + i / 8) % 256
    else if i % 8 == 1 then (rec_w(a, 10 + i / 8) / 256) % 256
    else if i % 8 == 2 then (rec_w(a, 10 + i / 8) / 65536) % 256
    else if i % 8 == 3 then (rec_w(a, 10 + i / 8) / 16777216) % 256
    else if i % 8 == 4 then (rec_w(a, 10 + i / 8) / 4294967296) % 256
    else if i % 8 == 5 then (rec_w(a, 10 + i / 8) / 1099511627776) % 256
    else if i % 8 == 6 then (rec_w(a, 10 + i / 8) / 281474976710656) % 256
    else rec_w(a, 10 + i / 8) / 72057594037927936
}
def eight_bytes(a) { [eight_byte(a, i) for i in 0..64] }
def two_sum(a) { (rec_w(a, 10) + rec_w(a, 11)) % 18446744073709551616 }
def eight_sum(a) {
    (rec_w(a, 10) + rec_w(a, 11) + rec_w(a, 12) + rec_w(a, 13)
     + rec_w(a, 14) + rec_w(a, 15) + rec_w(a, 16) + rec_w(a, 17)) % 18446744073709551616
}

fn compute_8limbs(out: 64 bytes, a: u64)
    requires a < 100000
    ensures out[0..64] = eight_bytes(a)
    trace depends on
{
    var x: u64 := a * 3 + 7
    for k in 0..10
        maintains x == rec_w(a, k)
    {
        x := x +% 1234567890123
    }
    for limb in 0..8
        maintains x == rec_w(a, 10 + limb)
        writes out[.. limb * 8] = eight_bytes(a)
    {
        let base: u64 := limb * 8
        unroll j in 0..8 {
            out[base + j] := (x >> (j * 8)) & 255
        }
        x := x +% 1234567890123
    }
    return
}

fn use_2limbs_direct(a: u64) -> u64
    requires a < 100000
    returns two_sum(a)
    trace depends on
    stack 256
{
    buf tmp[64] align 8
    compute_8limbs(tmp, a)
    let w0: u64 := tmp.u64(0)
    let w1: u64 := tmp.u64(8)
    return w0 +% w1
}

fn use_8limbs_place(a: u64) -> u64
    requires a < 100000
    returns eight_sum(a)
    trace depends on
    stack 256
{
    buf tmp[64] align 8
    compute_8limbs(tmp, a)
    stack let w0: u64 := tmp.u64(0)
    stack let w1: u64 := tmp.u64(8)
    stack let w2: u64 := tmp.u64(16)
    stack let w3: u64 := tmp.u64(24)
    stack let w4: u64 := tmp.u64(32)
    stack let w5: u64 := tmp.u64(40)
    stack let w6: u64 := tmp.u64(48)
    let w7: u64 := tmp.u64(56)
    place {
        w0 == rec_w(a, 10)
        w1 == rec_w(a, 11)
        w2 == rec_w(a, 12)
        w3 == rec_w(a, 13)
        w4 == rec_w(a, 14)
        w5 == rec_w(a, 15)
        w6 == rec_w(a, 16)
        w7 == rec_w(a, 17)
    }
    let s01: u64 := w0 +% w1
    let s23: u64 := w2 +% w3
    let s45: u64 := w4 +% w5
    let s67: u64 := w6 +% w7
    return (s01 +% s23) +% (s45 +% s67)
}

fn bad_wrong_limb(a: u64) -> u64
    requires a < 100000
    returns rec_w(a, 11)
    trace depends on
    stack 256
{
    buf tmp[64] align 8
    compute_8limbs(tmp, a)
    let w0: u64 := tmp.u64(0)
    return w0
}
"""

SRC_U32 = """
def rec32(a, n) {
    if n == 0 then (a * 3 + 7) % 4294967296
    else (rec32(a, n - 1) + 1234567) % 4294967296
}
def pair32_byte(a, i) {
    if i % 4 == 0 then rec32(a, 6 + i / 4) % 256
    else if i % 4 == 1 then (rec32(a, 6 + i / 4) / 256) % 256
    else if i % 4 == 2 then (rec32(a, 6 + i / 4) / 65536) % 256
    else rec32(a, 6 + i / 4) / 16777216
}
def pair32_bytes(a) { [pair32_byte(a, i) for i in 0..16] }
def sum4_u32(a) { (rec32(a, 6) + rec32(a, 7) + rec32(a, 8) + rec32(a, 9)) % 4294967296 }

fn compute_4x32(out: 16 bytes, a: u64)
    requires a < 100000
    ensures out[0..16] = pair32_bytes(a)
    trace depends on
{
    var x: u64 := (a * 3 + 7) & 4294967295
    for k in 0..6
        maintains x == rec32(a, k), x < 4294967296
    {
        x := (x +% 1234567) & 4294967295
    }
    for w in 0..4
        maintains x == rec32(a, 6 + w), x < 4294967296
        writes out[.. w * 4] = pair32_bytes(a)
    {
        let base: u64 := w * 4
        unroll j in 0..4 {
            out[base + j] := (x >> (j * 8)) & 255
        }
        x := (x +% 1234567) & 4294967295
    }
    return
}

fn use_4x32(a: u64) -> u64
    requires a < 100000
    returns sum4_u32(a)
    trace depends on
    stack 128
{
    buf tmp[16] align 4
    compute_4x32(tmp, a)
    let w0: u64 := tmp.u32(0)
    let w1: u64 := tmp.u32(4)
    let w2: u64 := tmp.u32(8)
    let w3: u64 := tmp.u32(12)
    place {
        w0 == rec32(a, 6)
        w1 == rec32(a, 7)
        w2 == rec32(a, 8)
        w3 == rec32(a, 9)
    }
    return ((w0 +% w1) +% (w2 +% w3)) & 4294967295
}
"""


def _pack_and_dual_verify(src, fn_name, target):
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "case.ode"
        p.write_text(src)
        obj = os.path.join(td, "a.o")
        prf = os.path.join(td, "a.proof")
        ode_audit.pack_verified(
            str(p), out_obj=obj, out_proof=prf, fn_name=fn_name,
            target=target, c_abi=True, verifier="odeverify",
        )
        r1 = ode_audit.audit_binary(obj, prf, verifier="odeverify")
        r2 = ode_audit.audit_binary(obj, prf, verifier="verify2")
        return r1.get("verdict"), r2.get("verdict")


class BufWordReuseTest(unittest.TestCase):
    def test_u64_two_word_direct_reuse(self):
        for tgt in TARGETS:
            v1, v2 = _pack_and_dual_verify(SRC_U64, "use_2limbs_direct", tgt)
            self.assertEqual((v1, v2), ("shown", "shown"), f"target={tgt}")

    def test_u64_eight_limb_place_reuse(self):
        for tgt in TARGETS:
            v1, v2 = _pack_and_dual_verify(SRC_U64, "use_8limbs_place", tgt)
            self.assertEqual((v1, v2), ("shown", "shown"), f"target={tgt}")

    def test_u32_four_word_place_reuse(self):
        for tgt in TARGETS:
            v1, v2 = _pack_and_dual_verify(SRC_U32, "use_4x32", tgt)
            self.assertEqual((v1, v2), ("shown", "shown"), f"target={tgt}")

    def test_wrong_limb_refused(self):
        for tgt in TARGETS:
            with self.assertRaises(BaseException, msg=f"wrong limb should fail on {tgt}"):
                _pack_and_dual_verify(SRC_U64, "bad_wrong_limb", tgt)


if __name__ == "__main__":
    unittest.main()
