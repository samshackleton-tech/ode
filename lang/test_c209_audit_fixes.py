"""Causal tests for Commit 209 (fresh-context Wirth + bug audit fixes over Commit 208).

Covers:
1. Unrelated `FrameRun` in the same function does not hijack a 4-byte stack load (`coversFrameRun`).
2. Multi-byte `FrameRun` load from a value kept out of the trace works as a value,
   but is refused by both verifiers if branched on.
3. Sibling branch overwriting a local `buf` before `join` is refused by both verifiers.
4. Transitive `SFact.same` chain (`f0 == f1`, `f1 == f2`) opened via `t open_eq`
   has identical index semantics in Lean `odeverify` and Rust `ode-verify2`.
5. Two distinct local `buf`s populated by byte-ensuring calls resolve to the right run
   for 4-byte and 8-byte loads on both ISAs and both verifiers.
"""

import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))

import ode_audit

ISAS = ("x86_64", "arm64")


def _audit_src(src: str, target: str, fn: str, verifier: str = "both"):
    with tempfile.TemporaryDirectory(prefix="t_c209_") as td:
        p = pathlib.Path(td) / "mod.ode"
        p.write_text(src)
        return ode_audit.pack_verified(
            str(p), None, str(pathlib.Path(td) / "out.o"), str(pathlib.Path(td) / "out.proof"),
            fn_name=fn, target=target, c_abi=True, verifier=verifier,
        )


# 1. Regression caught by fresh-context audit:
#    Having a callee-filled local `buf` (`s.frameRuns` non-empty) must NOT hijack
#    a 4-byte constant-offset load from a separate stack cell / `buf` filled by a word-output call.
SRC_UNRELATED_FRAMERUN_U32 = """\
def bval(x, i) { (x + i) % 256 }
def bseq(x) { [bval(x, i) for i in 0..16] }
def bu32(x, p) { bval(x, p) + 256 * bval(x, p + 1) + 65536 * bval(x, p + 2) + 16777216 * bval(x, p + 3) }

fn fill_bytes(out: 16 bytes, x: u8)
    ensures out = bseq(x)
    trace depends on x
    stack 0
{
    unroll i in 0..16 {
        out[i] := (x + i) & 255
    }
}

fn read_word_with_unrelated_framerun(x: u8, y: u32) -> u64
    requires y <= 1000
    returns bu32(x, 0) + y below 4294968296
    trace depends on x, y
    stack 256
{
    buf btmp[16]
    buf wtmp[16]
    fill_bytes(btmp, x)
    wtmp.u32(8) := y
    let b0: u64 := btmp.u32(0)
    let w2: u64 := wtmp.u32(8)
    return b0 + w2
}

fn read_empty_word_with_unrelated_framerun(x: u8) -> u64
    returns bval(x, 0) below 256
    trace depends on x
    stack 256
{
    buf btmp[16]
    buf wtmp[16]
    fill_bytes(btmp, x)
    let w2: u64 := wtmp.u32(8)
    let z: u64 := w2 -% w2
    return z + btmp[0]
}
"""

# 2. Multi-byte FrameRun load from data kept out of the trace:
#    Value return is allowed (trace depends on nothing), branching on `.u32` is refused.
SRC_HIDDEN_FRAMERUN = """\
def hbyte(a, n, i) { if i < n then a[i] else 0 }
def hseq(a, n) { [hbyte(a, n, i) for i in 0..16] }
def hu32(a, n, p) {
    hbyte(a, n, p) + 256 * hbyte(a, n, p + 1) + 65536 * hbyte(a, n, p + 2) + 16777216 * hbyte(a, n, p + 3)
}

fn copy16_hidden(out: 16 bytes, src: n bytes, n: number)
    requires n <= 16
    ensures out = hseq(src, n)
    trace depends on n
    stack 0
{
    unroll i in 0..16 {
        var b: u64 := 0
        if i < n { b := src[i] }
        out[i] := b
    }
}

fn hidden_u32_value_ok(src: n bytes, n: number, p: number) -> u64
    requires n <= 16, p <= 12
    returns hu32(src, n, p) below 4294967296
    trace depends on n, p
    stack 256
{
    buf tmp[16]
    copy16_hidden(tmp, src, n)
    let w: u64 := tmp.u32(p)
    return w
}

fn hidden_u32_branch_bad(src: n bytes, n: number, p: number) -> u64
    requires n <= 16, p <= 12
    returns (if hu32(src, n, p) == 0 then 1 else 2) below 4
    trace depends on n, p
    stack 256
{
    buf tmp[16]
    copy16_hidden(tmp, src, n)
    let w: u64 := tmp.u32(p)
    if w == 0 { return 1 }
    return 2
}
"""

# 3. Sibling branch overwrites local `buf` before `join`: must be refused by both verifiers.
SRC_SIBLING_OVERWRITE = """\
def fbyte(x, i) { (x + i) % 256 }
def fseq(x) { [fbyte(x, i) for i in 0..16] }

fn fill16(out: 16 bytes, x: u8)
    ensures out = fseq(x)
    trace depends on x
    stack 0
{
    unroll i in 0..16 {
        out[i] := (x + i) & 255
    }
}

fn bad_sibling_overwrite(flag: u8, x: u8, p: number) -> u64
    requires p <= 12
    returns fbyte(x, p) below 256
    trace depends on flag, x, p
    stack 256
{
    buf tmp[16]
    if flag != 0 {
        fill16(tmp, x)
    } else {
        tmp[0] := 7
    }
    join
    let v: u64 := tmp[p]
    return v
}
"""

# 4. Transitive `SFact.same` chain (depth 2: outer == mid == inner) opened via `t open_eq`
#    on a loop-exit `writes` goal: tests Lean `reach` vs Rust `reach_calls` order parity.
SRC_TRANSITIVE_OPEN_EQ = """\
def inner_sum(a, n, i, acc) {
    if i >= n then acc
    else inner_sum(a, n, i + 1, (acc + a[i]) % 65536)
}

def mid_sum(a, n, i, acc) {
    inner_sum(a, n, i, acc)
}

def outer_sum(a, n) {
    mid_sum(a, n, 0, 0)
}

def out_b(a, n, k) {
    if k == 0 then outer_sum(a, n) % 256
    else (outer_sum(a, n) / 256) % 256
}

def out_seq(a, n) { [out_b(a, n, k) for k in 0..2] }

fn transitive_open_eq(out: 2 bytes, a: n bytes, n: number)
    requires n <= 16, disjoint(out, a, 1)
    ensures out = out_seq(a, n)
    trace depends on a, n
    stack 64
{
    var acc: u64 := 0
    for i in 0..n
        maintains acc <= 65535
        maintains outer_sum(a, n) == mid_sum(a, n, 0, 0)
        maintains mid_sum(a, n, 0, 0) == inner_sum(a, n, i, acc)
    {
        acc := (acc + a[i]) & 65535
    }
    out[0] := acc & 255
    out[1] := (acc >> 8) & 255
}
"""

# 5. Two adjacent local `buf`s with different specs read with `.u32` and `.u64`.
SRC_TWO_BUFS = """\
def a_b(x, i) { (x + i) % 256 }
def b_b(y, i) { (y + 2 * i) % 256 }
def a_seq(x) { [a_b(x, i) for i in 0..16] }
def b_seq(y) { [b_b(y, i) for i in 0..16] }
def a_u32(x, p) { a_b(x, p) + 256 * a_b(x, p + 1) + 65536 * a_b(x, p + 2) + 16777216 * a_b(x, p + 3) }
def b_u64_lo(y, p) { b_b(y, p) + 256 * b_b(y, p + 1) + 65536 * b_b(y, p + 2) + 16777216 * b_b(y, p + 3) }

fn fill_a(out: 16 bytes, x: u8)
    ensures out = a_seq(x)
    trace depends on x
    stack 0
{
    unroll i in 0..16 { out[i] := (x + i) & 255 }
}

fn fill_b(out: 16 bytes, y: u8)
    ensures out = b_seq(y)
    trace depends on y
    stack 0
{
    unroll i in 0..16 { out[i] := (y + 2 * i) & 255 }
}

fn read_two_bufs(x: u8, y: u8, p: number) -> u64
    requires p <= 8
    returns (a_u32(x, p) + b_u64_lo(y, p)) below 8589934592
    trace depends on x, y, p
    stack 256
{
    buf ba[16]
    buf bb[16]
    fill_a(ba, x)
    fill_b(bb, y)
    let va: u64 := ba.u32(p)
    let vb: u64 := bb.u64(p) & 4294967295
    return va + vb
}
"""


class TestCommit209AuditFixes(unittest.TestCase):
    def test_1_unrelated_framerun_does_not_hijack_4byte_stack_word_load(self):
        for isa in ISAS:
            with self.subTest(isa=isa, case="written_frameW"):
                res = _audit_src(SRC_UNRELATED_FRAMERUN_U32, isa, "read_word_with_unrelated_framerun", verifier="both")
                self.assertEqual(res.get("verdict"), "shown")
        # Empty 4-byte stack slot outside any FrameRun must hit symLoadWordScalar refusal
        # ("four bytes of the frame that are not known words"), NOT be hijacked into symLoadFrameRun
        # ("need entail" on the separate `btmp` FrameRun).
        with self.assertRaises(BaseException) as cm:
            _audit_src(SRC_UNRELATED_FRAMERUN_U32, "x86_64", "read_empty_word_with_unrelated_framerun", verifier="odeverify")
        self.assertIn("four bytes of the frame that are not known words", str(cm.exception))

    def test_2_hidden_framerun_multibyte_value_ok_but_branch_refused(self):
        for isa in ISAS:
            with self.subTest(isa=isa, case="value_ok"):
                res = _audit_src(SRC_HIDDEN_FRAMERUN, isa, "hidden_u32_value_ok", verifier="both")
                self.assertEqual(res.get("verdict"), "shown")
        for v in ("odeverify", "verify2"):
            with self.subTest(verifier=v, case="branch_bad"):
                with self.assertRaises(BaseException):
                    res = _audit_src(SRC_HIDDEN_FRAMERUN, "x86_64", "hidden_u32_branch_bad", verifier=v)
                    if res.get("verdict") != "shown":
                        raise RuntimeError(f"refused: {res}")

    def test_3_sibling_overwrite_before_join_refused_both_verifiers(self):
        for v in ("odeverify", "verify2"):
            with self.subTest(verifier=v):
                with self.assertRaises(BaseException):
                    res = _audit_src(SRC_SIBLING_OVERWRITE, "x86_64", "bad_sibling_overwrite", verifier=v)
                    if res.get("verdict") != "shown":
                        raise RuntimeError(f"refused: {res}")

    def test_4_transitive_openeq_chain_dual_verifier_parity(self):
        for isa in ISAS:
            with self.subTest(isa=isa):
                res = _audit_src(SRC_TRANSITIVE_OPEN_EQ, isa, "transitive_open_eq", verifier="both")
                self.assertEqual(res.get("verdict"), "shown")

    def test_5_two_adjacent_local_bufs_multibyte(self):
        for isa in ISAS:
            with self.subTest(isa=isa):
                res = _audit_src(SRC_TWO_BUFS, isa, "read_two_bufs", verifier="both")
                self.assertEqual(res.get("verdict"), "shown")


if __name__ == "__main__":
    unittest.main()
