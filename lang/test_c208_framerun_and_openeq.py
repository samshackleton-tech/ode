#!/usr/bin/env python3
"""Causal dual-ISA dual-verifier tests for Commit 208 (`framerun-join-and-multibyte.md`):

  Change A: `joinFirst` keeps scope-bounded `frameRuns` and matching `q.frq` entries.
  Change B: `symLoadFrameRun` (constant and variable offsets) supports `.u16`/`.u32`/`.u64`
            loads with exact little-endian assembly, bounds, and `q.frq` trace checks.
  Change C: `heldForWith` supports `t open_eq K` on `SFact.same`-reachable calls in `s.spec`,
            mirrored in Rust `verify2-rs` (`reach_calls`) and driven by `prove.py`.
"""
import os
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
for p in (str(ROOT / "lang"), str(ROOT / "proof-core")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit

ISAS = ("x86_64", "arm64")


def _audit_src(src: str, target: str, fn: str, *, verifier: str = "both"):
    with tempfile.TemporaryDirectory(prefix="t_c208_") as td:
        p = pathlib.Path(td) / "mod.ode"
        p.write_text(src, encoding="utf-8")
        out_o = os.path.join(td, f"out_{target}.o")
        out_p = os.path.join(td, f"out_{target}.proof")
        return ode_audit.pack_verified(
            str(p), None, out_o, out_p,
            fn_name=fn, target=target, c_abi=True, verifier=verifier,
        )


# Change A: local buf filled by callee, preserved across a top-level `join` (with trace check!)
SRC_JOIN_FRAMERUN = """
def fill_b(src, n, i) {
    if i < n then src[i] else 0
}

def fill16_bytes(src, n) {
    [fill_b(src, n, i) for i in 0..16]
}

def sum_fill(src, n, i) {
    if i == 0 then 0
    else sum_fill(src, n, i - 1) + fill_b(src, n, i - 1)
}

fn fill_buf(out: 16 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1)
    requires n <= 16
    ensures out = fill16_bytes(src, n)
    trace depends on src, n
    stack 0
{
    var i: u64 := 0
    while i < 16
        maintains i <= 16
        writes out[.. i] = fill16_bytes(src, n)
        decreases 16 - i
    {
        if i < n {
            out[i] := src[i]
        } else {
            out[i] := 0
        }
        i += 1
    }
}

fn sum_after_join(src: n bytes, n: number, flag: number) -> u64
    requires n <= 16, flag <= 1
    returns sum_fill(src, n, 16) below 4097
    trace depends on src, n, flag
    stack 256
{
    buf tmp[16]
    fill_buf(tmp, src, n)
    var bonus: u64 := 0
    if flag == 0 {
        bonus := 0
    } else {
        bonus := 0
    }
    join
        maintains bonus == 0
    var acc: u64 := bonus
    var i: u64 := 0
    while i < 16
        maintains i <= 16
        maintains acc == sum_fill(src, n, i)
        maintains acc <= i * 255
        decreases 16 - i
    {
        let b: u64 := tmp[i]
        if b == 0 {
            acc := acc + b
        } else {
            acc := acc + b
        }
        i += 1
    }
    return acc
}
"""

# Change A negative: only ONE branch fills `tmp`, sibling branch leaves `tmp` empty!
SRC_JOIN_MISSING_SIBLING = """
def fill_b(src, n, i) {
    if i < n then src[i] else 0
}

def fill16_bytes(src, n) {
    [fill_b(src, n, i) for i in 0..16]
}

fn fill_buf(out: 16 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1)
    requires n <= 16
    ensures out = fill16_bytes(src, n)
    trace depends on src, n
    stack 0
{
    var i: u64 := 0
    while i < 16
        maintains i <= 16
        writes out[.. i] = fill16_bytes(src, n)
        decreases 16 - i
    {
        if i < n { out[i] := src[i] } else { out[i] := 0 }
        i += 1
    }
}

fn bad_join_read(src: n bytes, n: number, flag: number) -> u64
    requires n <= 16, flag <= 1
    returns fill_b(src, n, 0) below 256
    trace depends on src, n, flag
    stack 256
{
    buf tmp[16]
    var k: u64 := 0
    if flag == 0 {
        fill_buf(tmp, src, n)
        k := 0
    } else {
        k := 0
    }
    join
        maintains k == 0
    return tmp[k]
}
"""

# Change B: constant-offset and variable-offset `.u16`, `.u32`, `.u64` loads on callee-filled `buf`
# PLUS trace-clean (`trace depends on src, n`) branch on loaded word!
SRC_MULTIBYTE_FRAMERUN = """
def fill_b(src, n, i) {
    if i < n then src[i] else 0
}

def u16_at(src, n, p) {
    fill_b(src, n, p) + fill_b(src, n, p + 1) * 256
}

def u32_at(src, n, p) {
    fill_b(src, n, p) + fill_b(src, n, p + 1) * 256
    + fill_b(src, n, p + 2) * 65536 + fill_b(src, n, p + 3) * 16777216
}

def u64_at(src, n, p) {
    u32_at(src, n, p) + u32_at(src, n, p + 4) * 4294967296
}

def sum_u32_pairs(src, n, k) {
    if k == 0 then 0
    else sum_u32_pairs(src, n, k - 1) + u32_at(src, n, (k - 1) * 4)
}

def fill32_bytes(src, n) {
    [fill_b(src, n, i) for i in 0..32]
}

fn fill32(out: 32 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1)
    requires n <= 32
    ensures out = fill32_bytes(src, n)
    trace depends on src, n
    stack 0
{
    var i: u64 := 0
    while i < 32
        maintains i <= 32
        writes out[.. i] = fill32_bytes(src, n)
        decreases 32 - i
    {
        if i < n { out[i] := src[i] } else { out[i] := 0 }
        i += 1
    }
}

fn read_const_u32_u64(src: n bytes, n: number) -> u64
    requires n <= 32
    returns (u32_at(src, n, 4) + (u64_at(src, n, 8) % 4294967296)) % 4294967296 below 4294967296
    trace depends on src, n
    stack 256
{
    buf tmp[32]
    fill32(tmp, src, n)
    let b: u64 := tmp.u32(4)
    let c: u64 := tmp.u64(8)
    let s: u64 := (b + (c & 4294967295)) & 4294967295
    if s == 0 { return s }
    return s
}

fn read_var_u32_u64(src: n bytes, n: number, p: number) -> u64
    requires n <= 32, p <= 24
    returns (u32_at(src, n, p) + (u64_at(src, n, p) % 4294967296)) below 8589934592
    trace depends on src, n, p
    stack 256
{
    buf tmp[32]
    fill32(tmp, src, n)
    let w32: u64 := tmp.u32(p)
    let w64: u64 := tmp.u64(p)
    let lo32: u64 := w64 & 4294967295
    let ans: u64 := w32 + lo32
    if ans == 0 { return ans }
    return ans
}

fn sum_var_u32_loop(src: n bytes, n: number) -> u64
    requires n <= 32
    returns sum_u32_pairs(src, n, 8) below 34359738368
    trace depends on src, n
    stack 256
{
    buf tmp[32]
    fill32(tmp, src, n)
    var acc: u64 := 0
    var k: u64 := 0
    while k < 8
        maintains k <= 8
        maintains acc == sum_u32_pairs(src, n, k)
        maintains acc <= k * 4294967295
        decreases 8 - k
    {
        let off: u64 := k * 4
        let w: u64 := tmp.u32(off)
        acc := acc + w
        k += 1
    }
    return acc
}
"""

# Change B negative: 1-byte out-of-bounds on `.u32(p)` (`p == 13` reads bytes 13..16 of 16-byte buf!)
SRC_MULTIBYTE_OOB = """
def fill_b(src, n, i) {
    if i < n then src[i] else 0
}

def fill16_bytes(src, n) {
    [fill_b(src, n, i) for i in 0..16]
}

fn fill16(out: 16 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1)
    requires n <= 16
    ensures out = fill16_bytes(src, n)
    trace depends on src, n
    stack 0
{
    var i: u64 := 0
    while i < 16
        maintains i <= 16
        writes out[.. i] = fill16_bytes(src, n)
        decreases 16 - i
    {
        if i < n { out[i] := src[i] } else { out[i] := 0 }
        i += 1
    }
}

fn oob_u32(src: n bytes, n: number, p: number) -> u64
    requires n <= 16, p <= 13
    returns 0 below 4294967296
    trace depends on src, n, p
    stack 256
{
    buf tmp[16]
    fill16(tmp, src, n)
    let _w: u64 := tmp.u32(p)
    return 0
}
"""

# Change C: `writes out[.. i] = out_byte(...)` where `out_byte` opens wrapper `acc_all(src, n)`
# which is `SFact.same`-equated to `loop_from(src, n, off, acc)` with `off >= n` (loop-exit)!
SRC_OPEN_EQ_WRITES = """
def loop_from(src, n, off, acc) {
    if off >= n then acc
    else loop_from(src, n, off + 1, (acc + src[off]) % 256)
}

def acc_all(src, n) {
    loop_from(src, n, 0, 0)
}

def out_byte(src, n, i) {
    (acc_all(src, n) + i) % 256
}

def out_bytes(src, n) {
    [out_byte(src, n, i) for i in 0..4]
}

fn write_after_loop(out: 4 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1)
    requires n <= 32
    ensures out = out_bytes(src, n)
    trace depends on n
    stack 128
{
    var off: u64 := 0
    var acc: u64 := 0
    while off < n
        maintains off <= n
        maintains acc < 256
        maintains acc_all(src, n) == loop_from(src, n, off, acc)
        decreases n - off
    {
        acc := (acc + src[off]) & 255
        off += 1
    }
    var i: u64 := 0
    while i < 4
        maintains i <= 4
        maintains off == n
        maintains acc < 256
        maintains acc_all(src, n) == loop_from(src, n, off, acc)
        writes out[.. i] = out_bytes(src, n)
        decreases 4 - i
    {
        out[i] := (acc + i) & 255
        i += 1
    }
}
"""


class TestCommit208FrameRunAndOpenEq(unittest.TestCase):
    def test_1_join_preserves_framerun_and_frq_both_isas(self):
        for isa in ISAS:
            with self.subTest(isa=isa):
                res = _audit_src(SRC_JOIN_FRAMERUN, isa, "sum_after_join", verifier="both")
                self.assertEqual(res["verdict"], "shown", f"{isa}: {res}")

    def test_2_join_missing_sibling_framerun_refused_both_verifiers(self):
        for v in ("odeverify", "verify2"):
            with self.subTest(verifier=v):
                with self.assertRaises(BaseException):
                    res = _audit_src(SRC_JOIN_MISSING_SIBLING, "x86_64", "bad_join_read", verifier=v)
                    if res.get("verdict") != "shown":
                        raise RuntimeError(f"refused: {res}")

    def test_3_multibyte_framerun_loads_const_and_var_both_isas(self):
        for isa in ISAS:
            for fn in ("read_const_u32_u64", "read_var_u32_u64", "sum_var_u32_loop"):
                with self.subTest(isa=isa, fn=fn):
                    res = _audit_src(SRC_MULTIBYTE_FRAMERUN, isa, fn, verifier="both")
                    self.assertEqual(res["verdict"], "shown", f"{isa}/{fn}: {res}")

    def test_4_multibyte_framerun_oob_refused_both_verifiers(self):
        for v in ("odeverify", "verify2"):
            with self.subTest(verifier=v):
                with self.assertRaises(BaseException):
                    res = _audit_src(SRC_MULTIBYTE_OOB, "x86_64", "oob_u32", verifier=v)
                    if res.get("verdict") != "shown":
                        raise RuntimeError(f"refused: {res}")

    def test_5_held_open_eq_writes_after_loop_both_isas(self):
        for isa in ISAS:
            with self.subTest(isa=isa):
                res = _audit_src(SRC_OPEN_EQ_WRITES, isa, "write_after_loop", verifier="both")
                self.assertEqual(res["verdict"], "shown", f"{isa}: {res}")


if __name__ == "__main__":
    unittest.main()
