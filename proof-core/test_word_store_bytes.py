#!/usr/bin/env python3
"""Causal tests for #1b: 4- and 8-byte stores (`out.u32`, `out.u64`) into byte-mode `s.wrote`."""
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
import ode_unified

ARCHES = ("x86_64", "arm64")
STORES = (
    os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks"),
    os.path.join(ROOT, "std"),
    os.path.join(ROOT, "proof-core", "examples", "ebpf"),
)


VERIFY2_BIN = os.path.join(HERE, "verify2-rs", "target", "release", "ode-verify2")
VERIFIER = "both" if os.path.exists(VERIFY2_BIN) else "odeverify"


def _pack(src, fn_name, target="x86_64", verifier=None):
    with tempfile.TemporaryDirectory() as td:
        src_p = os.path.join(td, "t.ode")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        return ode_audit.pack_verified(
            src_p,
            out_obj=os.path.join(td, "t.o"),
            out_proof=os.path.join(td, "t.proof"),
            fn_name=fn_name,
            target=target,
            c_abi=True,
            verifier=verifier or VERIFIER,
            stores=STORES,
        )


def _pack_expect_refused(src, fn_name, target="x86_64"):
    with tempfile.TemporaryDirectory() as td:
        src_p = os.path.join(td, "t.ode")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        try:
            res = ode_audit.pack_verified(
                src_p,
                out_obj=os.path.join(td, "t.o"),
                out_proof=os.path.join(td, "t.proof"),
                fn_name=fn_name,
                target=target,
                c_abi=True,
                verifier="odeverify",
                stores=STORES,
            )
            return res.get("verdict", ""), ""
        except ode_audit.PackProofError as e:
            return "failed", str(e)


class TestWordStoreBytes(unittest.TestCase):
    def test_01_u32_store_at_variable_offset_under_writes(self):
        # Mixes a small byte value (`src[i]`, zero fresh division unknowns) and a 16-bit value
        # (`src[i] * 257`, exercising `symDivide` by 256) stored with `out.u32(8 * i)` under `writes`.
        src = """\
def enc32(src) {
    [
        if j % 8 == 0 then src[j / 8]
        else if j % 8 == 4 then (src[j / 8] * 257) % 256
        else if j % 8 == 5 then (src[j / 8] * 257) / 256
        else 0
        for j in 0..64
    ]
}

fn fill32(out: 64 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires n >= 8, n <= 8
    ensures out = enc32(src)
    returns 1
    trace depends on n
    stack 64
{
    for i in 0..8
        writes out[.. 8 * i] = enc32(src)
    {
        let b: u64 := src[i]
        out.u32(8 * i) := b
        out.u32(8 * i + 4) := b * 257
    }
    return 1
}
"""
        for tgt in ARCHES:
            with self.subTest(target=tgt):
                res = _pack(src, "fill32", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_02_u64_packed_two_words_with_select_under_writes(self):
        # Mirrors `verifier_arm64_decode`: `out.u64(8 * i) := select(b == 0, 0, a + 4294967296 * b)`
        # packing two 32-bit fields into one 64-bit store inside a `writes` loop.
        src = """\
def enc64(src) {
    [
        if src[j / 8] == 0 then 0
        else if j % 8 == 0 then 2
        else if j % 8 == 4 then src[j / 8]
        else 0
        for j in 0..32
    ]
}

fn fill64(out: 32 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1)
    requires n >= 4, n <= 4
    ensures out = enc64(src)
    returns 1
    trace depends on n
    stack 64
{
    for i in 0..4
        writes out[.. 8 * i] = enc64(src)
    {
        let b: u64 := src[i]
        let packed: u64 := 2 + b * 4294967296
        out.u64(8 * i) := select(b == 0, 0, packed)
    }
    return 1
}
"""
        for tgt in ARCHES:
            with self.subTest(target=tgt):
                res = _pack(src, "fill64", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_03_non4_aligned_constant_and_mixed_byte_word_stores(self):
        # Mix 1-byte store, non-4-aligned constant `out.u32(1)` and `out.u64(5)` BEFORE the loop
        # (exercising `Lin.isConst o = some c` with `c % 4 != 0` and `s.wrote.any`), PLUS mixed
        # moving-offset byte + u32 + u64 stores inside a `writes` loop on a 26-byte buffer!
        src = """\
def hdr(a, b, c) {
    [
        if j % 13 == 0 then a
        else if j % 13 == 1 then b % 256
        else if j % 13 == 2 then b / 256
        else if j % 13 == 5 then c
        else if j % 13 == 9 then a
        else 0
        for j in 0..26
    ]
}

fn write_hdr(out: 26 bytes, a: u8, b: u64, c: u8) -> u64
    requires b <= 65535
    ensures out = hdr(a, b, c)
    returns 1
    trace depends on a, b, c
    stack 64
{
    out[0] := a
    out.u32(1) := b
    out.u64(5) := c + a * 4294967296
    for i in 1..2
        writes out[.. 13 * i] = hdr(a, b, c)
    {
        out[13 * i] := a
        out.u32(13 * i + 1) := b
        out.u64(13 * i + 5) := c + a * 4294967296
    }
    return 1
}
"""
        for tgt in ARCHES:
            with self.subTest(target=tgt):
                res = _pack(src, "write_hdr", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_04_verifier_arm64_decode_four_u64_stores(self):
        # Replace the 32 single-byte stores in verifier_arm64_decode_reference.ode with 4 u64 stores!
        ref_path = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks", "verifier_arm64_decode_reference.ode")
        with open(ref_path, encoding="utf-8") as f:
            ref_src = f.read()
        old_loop = """\
        out[at] := a_op_of(w, i)
        out[at + 1] := 0
        out[at + 2] := 0
        out[at + 3] := 0
        out[at + 4] := a_dst_of(w, i)
        out[at + 5] := 0
        out[at + 6] := 0
        out[at + 7] := 0
        out[at + 8] := a_src_of(w, i)
        out[at + 9] := 0
        out[at + 10] := 0
        out[at + 11] := 0
        out[at + 12] := 0
        out[at + 13] := 0
        out[at + 14] := 0
        out[at + 15] := 0
        out[at + 16] := b_op_of(w, i)
        out[at + 17] := 0
        out[at + 18] := 0
        out[at + 19] := 0
        out[at + 20] := b_dst_of(w, i)
        out[at + 21] := 0
        out[at + 22] := 0
        out[at + 23] := 0
        out[at + 24] := b_src_of(w, i)
        out[at + 25] := 0
        out[at + 26] := 0
        out[at + 27] := 0
        let m: u64 := b_imm_of(w, i)
        out[at + 28] := m & 255
        out[at + 29] := m >> 8
        out[at + 30] := 0
        out[at + 31] := 0"""
        new_loop = """\
        let aop: u64 := a_op_of(w, i)
        let adst: u64 := a_dst_of(w, i)
        out.u64(at) := aop + adst * 4294967296
        out.u64(at + 8) := a_src_of(w, i)
        let bop: u64 := b_op_of(w, i)
        let bdst: u64 := b_dst_of(w, i)
        out.u64(at + 16) := bop + bdst * 4294967296
        let bsrc: u64 := b_src_of(w, i)
        let m: u64 := b_imm_of(w, i)
        out.u64(at + 24) := bsrc + m * 4294967296"""
        self.assertIn(old_loop, ref_src)
        fast_src = ref_src.replace("    var all: u64 := 1", "    stack(x86_64) var all: u64 := 1", 1)
        fast_src = fast_src.replace(old_loop, new_loop, 1)
        for tgt in ARCHES:
            with self.subTest(target=tgt):
                res = _pack(fast_src, "verifier_arm64_decode", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_05_soundness_refusals(self):
        # 1. Out-of-bounds u32 store (writes 4 bytes at offset 61 of 64-byte buffer -> byte 64 OOB!)
        src_oob = """\
def zeros() { [ 0 for j in 0..64 ] }
fn bad_oob(out: 64 bytes) -> u64
    ensures out = zeros()
    returns 0
    stack 64
{
    for i in 0..16
        writes out[.. 4 * i] = zeros()
    {
        out.u32(4 * i + 1) := 0
    }
    return 0
}
"""
        # 2. Wrong upper byte (257 has byte 1 == 1, spec wants 0)
        src_wrong = """\
def ones_lo() { [ if j % 4 == 0 then 1 else 0 for j in 0..16 ] }
fn bad_val(out: 16 bytes) -> u64
    ensures out = ones_lo()
    returns 0
    stack 64
{
    for i in 0..4
        writes out[.. 4 * i] = ones_lo()
    {
        out.u32(4 * i) := 257
    }
    return 0
}
"""
        # 3. Overwriting already-written range (`writes out[.. 4 * i]`, writing at `4 * i - 4`)
        src_range = """\
def zeros16() { [ 0 for j in 0..16 ] }
fn bad_range(out: 16 bytes) -> u64
    ensures out = zeros16()
    returns 0
    stack 64
{
    for i in 0..4
        writes out[.. 4 * i] = zeros16()
    {
        if i > 0 {
            out.u32(4 * i - 4) := 0
        }
        out.u32(4 * i) := 0
    }
    return 0
}
"""
        for label, src, fn in (
            ("oob", src_oob, "bad_oob"),
            ("wrong_val", src_wrong, "bad_val"),
            ("overwrite_range", src_range, "bad_range"),
        ):
            for tgt in ARCHES:
                with self.subTest(case=label, target=tgt):
                    verdict, msg = _pack_expect_refused(src, fn, target=tgt)
                    self.assertNotEqual(verdict, "shown", f"{label} on {tgt} must be refused!")
                    if label == "overwrite_range":
                        self.assertNotIn("refused with a proof", msg, "must reach verifier belowRangeK, not refuter!")


if __name__ == "__main__":
    unittest.main()
