#!/usr/bin/env python3
"""Causal tests for flag-free framed output preservation across loops & joins without `wrote`."""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (os.path.join(ROOT, "lang"), HERE, os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit

ARCHES = ("x86_64", "arm64")
VERIFY2_BIN = os.path.join(HERE, "verify2-rs", "target", "release", "ode-verify2")
VERIFIER = "both" if os.path.exists(VERIFY2_BIN) else "odeverify"


def _pack(src, fn_name, target="x86_64"):
    with tempfile.TemporaryDirectory() as td:
        src_p = os.path.join(td, "t.ode")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        res = ode_audit.pack_verified(
            src_p,
            out_obj=os.path.join(td, "t.o"),
            out_proof=os.path.join(td, "t.proof"),
            fn_name=fn_name,
            target=target,
            c_abi=True,
            verifier=VERIFIER,
        )
        if res.get("verdict") != "shown":
            raise RuntimeError(f"verdict={res.get('verdict')} verifiers={res.get('verifiers')}")
        if VERIFIER == "both":
            for v in ("odeverify", "verify2"):
                if not res.get("verifiers", {}).get(v, {}).get("ok"):
                    raise RuntimeError(f"{v} failed: {res.get('verifiers')}")
        return res


def _pack_refused(src, fn_name, target="x86_64"):
    try:
        _pack(src, fn_name, target=target)
    except (RuntimeError, SystemExit, ValueError) as exc:
        return str(exc)
    raise AssertionError(f"{fn_name} ({target}) unexpectedly proved")


class TestFramedOutputLoops(unittest.TestCase):
    def test_01_read_only_inner_loop_preserves_outer_range(self):
        src = """
spec fn acc_double(src: &[u8; 8], i: nat, k: nat, acc: nat) -> nat
    decreases 2 - k
{
    if k == 2 { acc } else { acc_double(src, i, k + 1, (acc + src[i]) % 256) }
}
spec fn dbl_bytes(src: &[u8; 8]) -> [u8; 8] { [u8(acc_double(src, i, 0, 0)) for i in 0..8] }

extern "C" fn dbl_copy(dst: &out [u8; 8], src: &[trace u8; 8])
    ensures dst == dbl_bytes(src)
{
    for i in 0..8
        invariant dst[..i] == dbl_bytes(src)[..i]
    {
        let b: u64 = src[i]
        var acc: u64 := 0
        for k in 0..2
            invariant i < 8, b == src[i], b <= 255, acc <= 255
            invariant acc_double(src, i, k, acc) == acc_double(src, i, 0, 0)
        {
            acc := (acc + b) & 255
        }
        dst[i] := acc
    }
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "dbl_copy", target=arch)

    def test_02_read_only_loop_preserves_explicit_wrote_byte(self):
        src = """
spec fn sum4_step(src: &[u8; 4], k: nat, acc: nat) -> nat
    decreases 4 - k
{
    if k >= 4 { acc } else { sum4_step(src, k + 1, (acc + src[k]) % 256) }
}
spec fn hdr_and_sum(src: &[u8; 4]) -> [u8; 2] { [42, u8(sum4_step(src, 0, 0))] }

extern "C" fn write_hdr_sum(dst: &out [u8; 2], src: &[trace u8; 4])
    ensures dst == hdr_and_sum(src)
{
    dst[0] := 42
    var acc: u64 := 0
    for k in 0..4
        invariant acc <= 255
        invariant sum4_step(src, k, acc) == sum4_step(src, 0, 0)
    {
        let b: u64 = src[k]
        acc := (acc + b) & 255
    }
    dst[1] := acc
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "write_hdr_sum", target=arch)

    def test_03_post_branch_store_then_readonly_inner_loop_preserves_both_range_and_wrote(self):
        src = """
spec fn add_k(b: nat, k: nat) -> nat
    decreases 2 - k
{
    if k >= 2 { b } else { add_k((b + 1) % 256, k + 1) }
}
spec fn pick_row(src: &[u8; 8], flag: u64) -> [u8; 8] {
    [if flag != 0 { src[i] } else { u8((src[i] + 1) % 256) } for i in 0..8]
}

extern "C" fn store_branch_then_loop(dst: &out [u8; 8], src: &[trace u8; 8], flag: trace u64) -> u64
    ensures dst == pick_row(src, flag), result == add_k(0, 0)
{
    var r: u64 := 2
    for i in 0..8
        invariant r == add_k(0, 0), r <= 255
        invariant dst[..i] == pick_row(src, flag)[..i]
    {
        let b: u64 = src[i]
        if flag != 0 {
            dst[i] := b
        } else {
            dst[i] := (b + 1) & 255
        }
        var acc: u64 := 0
        for k in 0..2
            invariant acc <= 255
            invariant add_k(acc, k) == add_k(0, 0)
        {
            acc := (acc + 1) & 255
        }
        r := acc
    }
    return r
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "store_branch_then_loop", target=arch)

    def test_04_read_only_join_inside_writes_loop_preserves_range_and_asymmetric_join_works(self):
        src = """
spec fn masked_el(src: &[u8; 8], i: nat, flag: u64) -> u8 { if flag != 0 { src[i] } else { 0 } }
spec fn masked_bytes(src: &[u8; 8], flag: u64) -> [u8; 8] { [masked_el(src, i, flag) for i in 0..8] }
spec fn pair_1_5() -> [u8; 2] { [1, 5] }

extern "C" fn masked_copy(dst: &out [u8; 8], src: &[trace u8; 8], flag: trace u64)
    ensures dst == masked_bytes(src, flag)
{
    for i in 0..8
        invariant dst[..i] == masked_bytes(src, flag)[..i]
    {
        var b: u64 := 0
        if flag != 0 {
            b := src[i]
        } else {
            b := 0
        }
        join invariant i < 8, b == masked_el(src, i, flag), b <= 255
        dst[i] := b
    }
}

extern "C" fn write_after_asymmetric_join(dst: &out [u8; 2], flag: trace u64)
    ensures dst == pair_1_5()
{
    if flag != 0 {
        dst[1] := 10
    } else {
        dst[1] := 20
    }
    join invariant flag == flag
    dst[0] := 1
    dst[1] := 5
}
"""
        for arch in ARCHES:
            for fn in ("masked_copy", "write_after_asymmetric_join"):
                with self.subTest(arch=arch, fn=fn):
                    _pack(src, fn, target=arch)

    def test_05_negative_loop_without_writes_clobbering_wrote_refused_by_both_verifiers(self):
        src = """
spec fn pair_42_7() -> [u8; 2] { [42, 7] }

extern "C" fn bad_clobber_wrote(dst: &out [u8; 2])
    ensures dst == pair_42_7()
{
    dst[0] := 42
    for k in 0..2 {
        dst[0] := 0
    }
    dst[1] := 7
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                msg = _pack_refused(src, "bad_clobber_wrote", target=arch)
                self.assertTrue("modified" in msg or "refused" in msg or "disagrees" in msg, msg)

    def test_06_negative_inner_loop_without_writes_clobbering_outer_range_refused(self):
        src = """
spec fn id_bytes(src: &[u8; 8]) -> [u8; 8] { [src[i] for i in 0..8] }

extern "C" fn bad_clobber_range(dst: &out [u8; 8], src: &[trace u8; 8])
    ensures dst == id_bytes(src)
{
    for i in 0..8
        invariant dst[..i] == id_bytes(src)[..i]
    {
        for k in 0..2 {
            dst[0] := 0
        }
        let b: u64 = src[i]
        dst[i] := b
    }
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                msg = _pack_refused(src, "bad_clobber_range", target=arch)
                self.assertTrue("modified" in msg or "refused" in msg or "disagrees" in msg, msg)

    def test_07_direct_verifier_parity_lean_and_rust(self):
        src = """
spec fn sum2(src: &[u8; 2], k: nat, acc: nat) -> nat
    decreases 2 - k
{
    if k >= 2 { acc } else { sum2(src, k + 1, (acc + src[k]) % 256) }
}
spec fn hdr_sum2(src: &[u8; 2]) -> [u8; 2] { [99, u8(sum2(src, 0, 0))] }

extern "C" fn hdr_and_loop(dst: &out [u8; 2], src: &[trace u8; 2])
    ensures dst == hdr_sum2(src)
{
    dst[0] := 99
    var acc: u64 := 0
    for k in 0..2
        invariant acc <= 255
        invariant sum2(src, k, acc) == sum2(src, 0, 0)
    {
        let b: u64 = src[k]
        acc := (acc + b) & 255
    }
    dst[1] := acc
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                with tempfile.TemporaryDirectory() as td:
                    src_p = os.path.join(td, "t.ode")
                    obj_p = os.path.join(td, "t.o")
                    prf_p = os.path.join(td, "t.proof")
                    with open(src_p, "w", encoding="utf-8") as f:
                        f.write(src)
                    ode_audit.pack_verified(
                        src_p, out_obj=obj_p, out_proof=prf_p,
                        fn_name="hdr_and_loop", target=arch, c_abi=True, verifier=VERIFIER,
                    )
                    for v in (("odeverify", "verify2") if os.path.exists(VERIFY2_BIN) else ("odeverify",)):
                        aud = ode_audit.audit_binary(obj_p, prf_p, verifier=v)
                        self.assertEqual(aud["verdict"], "shown", f"{v}/{arch}: {aud}")

    def test_08_odeverify_alone_refuses_clobbered_wrote(self):
        src = """
spec fn pair_42_7() -> [u8; 2] { [42, 7] }

extern "C" fn sneaky_clobber_wrote(dst: &out [u8; 2], x: trace u64)
    ensures dst == pair_42_7()
{
    dst[0] := 42
    for k in 0..2 {
        if x == 123456789 {
            dst[0] := 0
        }
    }
    dst[1] := 7
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                with tempfile.TemporaryDirectory() as td:
                    src_p = os.path.join(td, "t.ode")
                    with open(src_p, "w", encoding="utf-8") as f:
                        f.write(src)
                    with self.assertRaises((RuntimeError, SystemExit, ValueError)) as ctx:
                        ode_audit.pack_verified(
                            src_p,
                            out_obj=os.path.join(td, "t.o"),
                            out_proof=os.path.join(td, "t.proof"),
                            fn_name="sneaky_clobber_wrote",
                            target=arch,
                            c_abi=True,
                            verifier="odeverify",
                        )
                    self.assertIn("output byte written before", str(ctx.exception))

    def test_09_second_output_explicit_bytes_not_blocked_by_first_output_same_leaf_range(self):
        src = """
spec fn leaf(v: u8) -> [u8; 2] { [v for i in 0..2] }
spec fn wrap(v: u8) -> [u8; 2] { leaf(v) }

extern "C" fn two_outs(a: &out [u8; 2], b: &out [u8; 2], v: trace u8)
    ensures a == leaf(v), b == wrap(v)
{
    for i in 0..2
        invariant a[..i] == leaf(v)[..i]
    {
        a[i] := v
    }
    b[0] := v
    b[1] := v
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "two_outs", target=arch)

    def test_10_inner_loop_keeps_outer_invariant_reg(self):
        src = """
spec fn sum4(src: &[u8; 4], k: nat, acc: nat) -> nat
    decreases 4 - k
{
    if k >= 4 { acc } else { sum4(src, k + 1, (acc + src[k]) & 255) }
}
spec fn tbl(src: &[u8; 4]) -> [u8; 8] {
    [u8((sum4(src, 0, 0) + i / 2) & 255) for i in 0..8]
}

extern "C" fn fill_counts(dst: &out [u8; 8], src: &[trace u8; 4])
    ensures dst == tbl(src)
{
    var w: u64 := 0
    for j in 0..8 step 2
        invariant w <= 4, j == w * 2
        invariant dst[..j] == tbl(src)[..j]
    {
        var acc: u64 := 0
        for k in 0..4
            invariant acc <= 255, sum4(src, k, acc) == sum4(src, 0, 0)
        {
            let b: u64 = src[k]
            acc := (acc + b) & 255
        }
        let v: u64 = (acc + w) & 255
        dst[j] := v
        dst[j + 1] := v
        w := w + 1
    }
}
"""
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _pack(src, "fill_counts", target=arch)

    def test_11_pre_join_wrote_and_range_preserved_and_asymmetric_missing_write_refused(self):
        src_ok = """
spec fn byte_val(flag: u64, i: nat) -> u8 { if i == 0 { 42 } else if flag != 0 { 7 } else { 9 } }
spec fn out2(flag: u64) -> [u8; 2] { [byte_val(flag, i) for i in 0..2] }
spec fn last_byte(flag: u64) -> u8 { if flag != 0 { 1 } else { 2 } }
spec fn out5(v: u8, flag: u64) -> [u8; 5] { [if i < 4 { v } else { last_byte(flag) } for i in 0..5] }

extern "C" fn store_then_join(dst: &out [u8; 2], flag: trace u64)
    ensures dst == out2(flag)
{
    dst[0] := 42
    var b: u64 := 0
    if flag != 0 {
        b := 7
    } else {
        b := 9
    }
    join invariant b == byte_val(flag, 1), b <= 255
    dst[1] := b
}

extern "C" fn loop_then_join(dst: &out [u8; 5], v: trace u8, flag: trace u64)
    ensures dst == out5(v, flag)
{
    for i in 0..4
        invariant dst[..i] == out5(v, flag)[..i]
    {
        dst[i] := v
    }
    var last: u64 := 0
    if flag != 0 {
        last := 1
    } else {
        last := 2
    }
    join invariant last == last_byte(flag), last <= 255
    dst[4] := last
}
"""
        src_bad = """
spec fn pair_42_7() -> [u8; 2] { [42, 7] }

extern "C" fn bad_one_branch_writes(dst: &out [u8; 2], flag: trace u64)
    ensures dst == pair_42_7()
{
    if flag != 0 {
        dst[0] := 42
    } else {
        dst[0] := 99
    }
    join invariant flag == flag
    dst[1] := 7
}
"""
        for arch in ARCHES:
            for fn in ("store_then_join", "loop_then_join"):
                with self.subTest(arch=arch, fn=fn):
                    _pack(src_ok, fn, target=arch)
            with self.subTest(arch=arch, fn="bad_one_branch_writes"):
                msg = _pack_refused(src_bad, "bad_one_branch_writes", target=arch)
                self.assertTrue(
                    "not known written" in msg or "was modified" in msg or "no proof" in msg or "refused" in msg,
                    msg,
                )


if __name__ == "__main__":
    unittest.main()
