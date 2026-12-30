#!/usr/bin/env pypy3
"""Verify the content-addressed Ode 2.0 `std/` library (`std/vec.ode`, `std/bytes.ode`,
`std/int.ode`, `std/xxh64.ode`) across x86-64 and AArch64 using `use <alias> = "<52-char-b3>"`
with `--store std` and dual verification (`accord-verify-lean` + `accord-verify-rust`).
"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _d in (os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "lang"), os.path.join(ROOT, "core"), os.path.join(ROOT, "kcheck")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import ode_audit
import ode_unified
import prove

HAVE_VERIFIER = os.path.isfile(prove.EXE)
HAVE_VERIFY2 = os.path.isfile(getattr(ode_audit, "VERIFY2_EXE", "")) or os.path.isfile(os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "accord-verify-rust"))
STORES = (HERE,)


def _pack_and_verify(src, fn_name, target, dual=False):
    with tempfile.TemporaryDirectory(prefix="ode_std_") as td:
        src_p = os.path.join(td, "test.ode")
        out_o = os.path.join(td, f"{fn_name}_{target}.o")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        vmode = "both" if (dual and HAVE_VERIFY2) else "lean"
        res = ode_audit.pack_verified(
            src_p, out_o,
            fn_name=fn_name, target=target, stores=STORES, verifier=vmode,
        )
        assert res.get("verdict") == "shown", res
        if vmode == "both":
            assert res["verifiers"]["lean"]["ok"] and res["verifiers"]["rust"]["ok"], res
        return res


@unittest.skipUnless(HAVE_VERIFIER, "requires built proof-core accord-verify-lean binary")
class TestStdModules(unittest.TestCase):
    def test_01_std_vec_rotr_rotl_pack_const_and_transpose(self):
        h_vec = ode_unified.module_hash_file(os.path.join(HERE, "vec.ode"))
        src = ("""\
use vec = "__H_VEC__"

spec fn vec_spec(ws: [4]u32, c0: u64, c1: u64) -> [4]u32 {
    let r0 = [ws[i] >>> 16 for i in 0..4]
    let r1 = [r0[i] >>> 25 for i in 0..4]
    let p = [u32(c0), u32(c0 >> 32), u32(c1), u32(c1 >> 32)]
    let iv = [u32(1779033703), u32(3144134277), u32(1013904242), u32(2773480762)]
    [r1[i] ^ p[i] ^ iv[i] for i in 0..4]
}

extern "C" fn f_vec_all(out dst: [4]u32, src: [4]u32, c0: u64, c1: u64)
    ensures dst == vec_spec(src, c0, c1)
    __NEEDS__stack(0)
{
    let v: u32x4 = src.u32x4(0)
    let r0: u32x4 = vec.rotr32(v, 16)
    let r1: u32x4 = vec.rotl32(r0, 7)
    let p: u32x4 = vec.pack_u64x2(c0, c1)
    let iv: u32x4 = vec.const_u32x4(0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A)
    dst.u32x4(0) := r1 ^ p ^ iv
}
""").replace("__H_VEC__", h_vec)
        p_arm = ode_unified.parse_unified(src.replace("__NEEDS__", ""), src="test_vec.ode", stores=STORES, target="arm64")
        arm_asm = "\n".join(p_arm["fns_by_name"]["f_vec_all"]["impls"]["arm64"]["lines"])
        self.assertIn("rev32 ", arm_asm)
        for arch in ("x86_64", "arm64"):
            _pack_and_verify(src.replace("__NEEDS__", "needs(avx)\n    " if arch == "x86_64" else ""), "f_vec_all", arch, dual=False)

        src_tr = ("""\
use vec = "__H_VEC__"

spec fn tr4(ws: [16]u32) -> [16]u32 {
    [
        ws[0], ws[4], ws[8],  ws[12],
        ws[1], ws[5], ws[9],  ws[13],
        ws[2], ws[6], ws[10], ws[14],
        ws[3], ws[7], ws[11], ws[15]
    ]
}

extern "C" fn f_transpose(out dst: [16]u32, src: [16]u32)
    ensures dst == tr4(src)
    __NEEDS__stack(0)
{
    var r0: u32x4 := src.u32x4(0)
    var r1: u32x4 := src.u32x4(16)
    var r2: u32x4 := src.u32x4(32)
    var r3: u32x4 := src.u32x4(48)
    vec.transpose_4x4(mut r0, mut r1, mut r2, mut r3)
    dst.u32x4(0) := r0
    dst.u32x4(16) := r1
    dst.u32x4(32) := r2
    dst.u32x4(48) := r3
}
""").replace("__H_VEC__", h_vec)
        for arch in ("x86_64", "arm64"):
            _pack_and_verify(src_tr.replace("__NEEDS__", "needs(avx)\n    " if arch == "x86_64" else ""), "f_transpose", arch, dual=False)

        src_rot = ("""\
use vec = "__H_VEC__"

spec fn rot_spec(ws: [4]u32) -> [4]u32 {
    let a = [ws[1], ws[2], ws[3], ws[0]]
    let b = [ws[2], ws[3], ws[0], ws[1]]
    let c = [ws[3], ws[0], ws[1], ws[2]]
    [a[i] ^ b[i] ^ c[i] for i in 0..4]
}

extern "C" fn f_rot_lanes(out dst: [4]u32, src: [4]u32)
    ensures dst == rot_spec(src)
    __NEEDS__stack(0)
{
    let v: u32x4 = src.u32x4(0)
    dst.u32x4(0) := vec.rot_lanes(v, 1) ^ vec.rot_lanes(v, 2) ^ vec.rot_lanes(v, 3)
}
""").replace("__H_VEC__", h_vec)
        for arch in ("x86_64", "arm64"):
            _pack_and_verify(src_rot.replace("__NEEDS__", "needs(avx)\n    " if arch == "x86_64" else ""), "f_rot_lanes", arch, dual=False)

        src_avx512 = ("""\
use vec = "__H_VEC__"

spec fn r12(ws: [4]u32) -> [4]u32 { [ws[i] >>> 12 for i in 0..4] }

extern "C" fn f_rotr_avx512(out dst: [4]u32, src: [4]u32)
    ensures dst == r12(src)
    needs(avx512)
    stack(0)
{
    for x86_64 needs(avx512) {
        dst.u32x4(0) := vec.rotr32(src.u32x4(0), 12)
    }
}
""").replace("__H_VEC__", h_vec)
        p_512 = ode_unified.parse_unified(src_avx512, src="test_512.ode", stores=STORES, target="x86_64")
        asm_512 = "\n".join(p_512["fns_by_name"]["f_rotr_avx512"]["impls"]["x86_64"]["lines"])
        self.assertIn("vprord ", asm_512)
        _pack_and_verify(src_avx512, "f_rotr_avx512", "x86_64", dual=False)

    def test_02_std_bytes_u16_le_and_be(self):
        h_bytes = ode_unified.module_hash_file(os.path.join(HERE, "bytes.ode"))
        src = ("""\
use b = "__H_BYTES__"

spec fn sum_u16s(buf: []u8) -> nat {
    (buf[0] + 256 * buf[1]) + (buf[2] * 256 + buf[3])
}

extern "C" fn f_bytes(buf: []u8) -> u64
    requires buf.len >= 4
    ensures result == sum_u16s(buf)
    stack(0)
{
    let lo: u64 = b.load_u16_le(buf, 0)
    let hi: u64 = b.load_u16_be(buf, 2)
    return lo + hi
}
""").replace("__H_BYTES__", h_bytes)
        for arch in ("x86_64", "arm64"):
            _pack_and_verify(src, "f_bytes", arch, dual=True)

    def test_03_std_int_mul_const_and_clamp(self):
        h_int = ode_unified.module_hash_file(os.path.join(HERE, "int.ode"))
        src = ("""\
use it = "__H_INT__"

spec fn want(x: nat) -> nat {
    it.clamp(25 * x, 100, 1000)
}

extern "C" fn f_int(x: u64) -> u64
    requires x < 10000
    ensures result == want(x)
    stack(0)
{
    let m: u64 = it.mul_const(x, 25)
    return it.clamp_u64(m, 100, 1000)
}
""").replace("__H_INT__", h_int)
        for arch in ("x86_64", "arm64"):
            _pack_and_verify(src, "f_int", arch, dual=True)

    def test_04_std_xxh64_dual_isa_dual_verified(self):
        h_xxh = ode_unified.module_hash_file(os.path.join(HERE, "xxh64.ode"))
        src = ("""\
use xxh = "__H_XXH__"

extern "C" fn xxh64_entry(x: u64) -> u64
    ensures result == xxh.xxh64_avalanche_spec(x)
    stack(32)
{
    return xxh.xxh64_avalanche(x)
}
""").replace("__H_XXH__", h_xxh)
        cids = {}
        for arch in ("x86_64", "arm64"):
            res = _pack_and_verify(src, "xxh64_entry", arch, dual=True)
            cids[arch] = res["symbol"]
        self.assertEqual(cids["x86_64"], cids["arm64"])


if __name__ == "__main__":
    unittest.main()
