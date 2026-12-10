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

    def test_06_straight_line_aligned_u64_and_u32_to_byte_ensures(self):
        # Path A (`byteContract`): straight-line aligned `out.u64(0..24)` (symbolic 64-bit values
        # crossing the 32-bit boundary), straight-line aligned `out.u32(0..28)`, and explicit list
        # literal `ensures` all dual-verify on x86_64 and arm64 with zero prior byte stores or loops.
        src_u64 = """\
def byte_of(v, k) {
    if k == 0 then v % 256
    else if k == 1 then (v / 256) % 256
    else if k == 2 then (v / 65536) % 256
    else if k == 3 then (v / 16777216) % 256
    else if k == 4 then (v / 4294967296) % 256
    else if k == 5 then (v / 1099511627776) % 256
    else if k == 6 then (v / 281474976710656) % 256
    else (v / 72057594037927936) % 256
}

def four_words(a, b, c, d) {
    [
        if i / 8 == 0 then byte_of(a, i % 8)
        else if i / 8 == 1 then byte_of(b, i % 8)
        else if i / 8 == 2 then byte_of(c, i % 8)
        else byte_of(d, i % 8)
        for i in 0..32
    ]
}

fn store4_u64(out: 32 bytes, a: u64, b: u64, c: u64, d: u64)
    ensures out = four_words(a, b, c, d)
    trace depends on nothing
{
    out.u64(0) := a
    out.u64(8) := b
    out.u64(16) := c
    out.u64(24) := d
}
"""
        src_u32 = """\
def byte4(v, k) {
    if k == 0 then v % 256
    else if k == 1 then (v / 256) % 256
    else if k == 2 then (v / 65536) % 256
    else (v / 16777216) % 256
}

def eight_u32(a, b) {
    [
        if (i / 4) % 2 == 0 then byte4(a, i % 4)
        else byte4(b, i % 4)
        for i in 0..32
    ]
}

fn store8_u32(out: 32 bytes, a: u32, b: u32)
    ensures out = eight_u32(a, b)
    trace depends on nothing
{
    unroll k in 0..4 {
        out.u32(8 * k) := a
        out.u32(8 * k + 4) := b
    }
}
"""
        src_lit = """\
fn store_lit(out: 8 bytes, a: u8, b: u8)
    ensures out = [a, b, 0, 0, b, a, 0, 0]
    trace depends on nothing
{
    let x: u64 := a + b * 256 + b * 4294967296 + a * 1099511627776
    out.u64(0) := x
}
"""
        src_def_lit = """\
def pair_lit(a, b) {
    [a, b, 0, 0, b, a, 0, 0]
}

fn store_def_lit(out: 8 bytes, a: u8, b: u8)
    ensures out = pair_lit(a, b)
    trace depends on nothing
{
    let x: u64 := a + b * 256 + b * 4294967296 + a * 1099511627776
    out.u64(0) := x
}
"""
        src_concat = """\
def z4() {
    [0, 0] ++ [0, 0]
}

fn store_concat(out: 4 bytes)
    ensures out = z4()
    trace depends on nothing
{
    out.u32(0) := 0
}
"""
        src_fwd_lit = """\
def pair_lit(a, b) {
    [a, b, 0, 0, b, a, 0, 0]
}

def fwd_lit(a, b) {
    pair_lit(a, b)
}

fn store_fwd_lit(out: 8 bytes, a: u8, b: u8)
    ensures out = fwd_lit(a, b)
    trace depends on nothing
{
    let x: u64 := a + b * 256 + b * 4294967296 + a * 1099511627776
    out.u64(0) := x
}
"""
        for label, src, fn in (
            ("u64_each", src_u64, "store4_u64"),
            ("u32_each", src_u32, "store8_u32"),
            ("u64_list", src_lit, "store_lit"),
            ("u64_def_list", src_def_lit, "store_def_lit"),
            ("u32_concat_list", src_concat, "store_concat"),
            ("u64_forwarded_def", src_fwd_lit, "store_fwd_lit"),
        ):
            for tgt in ARCHES:
                with self.subTest(case=label, target=tgt):
                    res = _pack(src, fn, target=tgt)
                    self.assertEqual(res["verdict"], "shown")

    def test_07_mixed_u64_then_u8_on_byte_contract(self):
        # Aligned `out.u64(0)` followed by `out[8]` on a byte-list output must stay in byte mode
        # instead of locking `out` into `wroteW` and refusing the later single-byte store.
        src = """\
def mix9(a, b) {
    [
        if i == 0 then a
        else if i == 4 then b
        else if i == 8 then a
        else 0
        for i in 0..9
    ]
}

fn store_mix(out: 9 bytes, a: u8, b: u8)
    ensures out = mix9(a, b)
    trace depends on nothing
{
    out.u64(0) := a + b * 4294967296
    out[8] := a
}
"""
        for tgt in ARCHES:
            with self.subTest(target=tgt):
                res = _pack(src, "store_mix", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_08_negative_byte_contract_refusals(self):
        # 1. Missing third 64-bit word (`out.u64(16)` omitted) -> refused
        src_missing = """\
def z32() { [ 0 for i in 0..32 ] }
fn bad_miss(out: 32 bytes)
    ensures out = z32()
    trace depends on nothing
{
    out.u64(0) := 0
    out.u64(8) := 0
    out.u64(24) := 0
}
"""
        # 2. Wrong byte inside aligned u64 store (byte 12 is 1, spec wants 0) -> refused
        src_wrong = """\
def z32() { [ 0 for i in 0..32 ] }
fn bad_byte(out: 32 bytes)
    ensures out = z32()
    trace depends on nothing
{
    out.u64(0) := 0
    out.u64(8) := 4294967296
    out.u64(16) := 0
    out.u64(24) := 0
}
"""
        # 3. Out-of-bounds aligned u64 store at offset 28 of 32-byte buffer -> refused
        src_oob = """\
def z32() { [ 0 for i in 0..32 ] }
fn bad_oob_u64(out: 32 bytes)
    ensures out = z32()
    trace depends on nothing
{
    out.u64(0) := 0
    out.u64(8) := 0
    out.u64(16) := 0
    out.u64(28) := 0
}
"""
        for label, src, fn in (
            ("missing_word", src_missing, "bad_miss"),
            ("wrong_byte", src_wrong, "bad_byte"),
            ("oob_u64", src_oob, "bad_oob_u64"),
        ):
            for tgt in ARCHES:
                with self.subTest(case=label, target=tgt):
                    verdict, _ = _pack_expect_refused(src, fn, target=tgt)
                    self.assertNotEqual(verdict, "shown", f"{label} on {tgt} must be refused!")

    def test_09_word_mode_guards_preserved(self):
        # Guard 1 (`!inouts`): `in-out` word run (`h: 2 u32` read and ensured) write + read-back stays in `wroteW`.
        src_inout = """\
fn copy_inout_w(h: 2 u32)
    ensures h = [h[0], h[0]]
    trace depends on nothing
{
    let w0: u32 := h.u32(0)
    h.u32(4) := w0
    let w1: u32 := h.u32(4)
    h.u32(0) := w1
}
"""
        # Guard 2 (`!ensuresW`): write-only word run (`out: 2 u32` with `ensuresw`) stays in `wroteW`.
        src_out_u32 = """\
def id2(a) { [a[0], a[1]] }

fn copy_out_u32(out: 2 u32, a: 2 u32)
    requires disjoint(out, a, 1)
    ensures out = id2(a)
    trace depends on nothing
{
    out.u32(0) := a.u32(0)
    out.u32(4) := a.u32(4)
}
"""
        # Guard 3 (`callB` + `symEnsureBytesW`): passthrough wrapper calling a byte-ensuring callee
        # into `out` leaves `.wbytes` in `wroteW` and verifies via `symEnsureBytesW`.
        src_callb_wrap = """\
def copy8(src) { [src[i] for i in 0..8] }

fn inner8(out: 8 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1), n >= 8, n <= 8
    ensures out = copy8(src)
    trace depends on n
{
    out.u64(0) := src.u64(0)
}

fn wrap8(out: 8 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1), n >= 8, n <= 8
    ensures out = copy8(src)
    trace depends on n
    stack 64
{
    inner8(out, src, n)
}
"""
        for label, src, fn in (
            ("inout_word_readback", src_inout, "copy_inout_w"),
            ("writeonly_ensuresw_u32", src_out_u32, "copy_out_u32"),
            ("callb_symEnsureBytesW_wrap", src_callb_wrap, "wrap8"),
        ):
            for tgt in ARCHES:
                with self.subTest(case=label, target=tgt):
                    res = _pack(src, fn, target=tgt)
                    self.assertEqual(res["verdict"], "shown")


if __name__ == "__main__":
    unittest.main()
