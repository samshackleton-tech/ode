"""Causal tests for verifier/prover completeness fixes:
1. Chained tail-call spec defs inside `heldFor` (`Core.lean:heldForWith` + `verify2-rs:as_num_with`).
2. Sub-slice buffer calls needing `slen >= 0` (`Advice.lean:callNeeds`) and post-`symKnow` `callQuiet`
   (`Core.lean:symNext`) plus plain tail-call `sym_know` (`verify2-rs/src/verify.rs`).
3. Packed div/mod bitfield refutation (`prove.py:derive_divmod`, e.g. 4x6-bit -> 3x8-bit decode).

Every test checks both `x86_64` and `arm64` under both Lean `odeverify` and Rust `ode-verify2`,
with negative controls that both verifiers must refuse.
"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "lang"))
sys.path.insert(0, HERE)

import ode_audit


def _pack_ok(src, fn_name, target):
    with tempfile.TemporaryDirectory(prefix="ode_comp_test_") as td:
        sp = os.path.join(td, "prog.ode")
        op = os.path.join(td, "prog.o")
        pp = os.path.join(td, "prog.proof")
        with open(sp, "w", encoding="utf-8") as f:
            f.write(src)
        return ode_audit.pack_verified(
            sp, None, op, pp,
            fn_name=fn_name, target=target, verifier="both",
        )


def _pack_refused(src, fn_name, target):
    try:
        res = _pack_ok(src, fn_name, target)
    except (ode_audit.PackProofError, ode_audit.Verify2Refuse, SystemExit):
        return True
    return res.get("verdict") != "shown"


class TestCompletenessFixes(unittest.TestCase):
    def test_01_chained_tailcall_spec_def_in_heldfor_both_targets(self):
        """Opening a spec def inside an `if` condition that tail-calls another def
        (`outer -> mid -> leaf`) must resolve both when `leaf` is held by a helper call
        and when `leaf` reduces directly on another `open`, on both x86_64 and arm64."""
        src_clean = """\
def leaf_ok(a, b) {
    if a < 1 || a > 8 then 0
    else if b == a + a then 1
    else 0
}

def mid_step(buf, i) {
    leaf_ok(buf[i], buf[i + 1])
}

def outer_from(buf, pairs, t) {
    if t >= pairs then 1
    else if mid_step(buf, t * 2) == 0 then 0
    else outer_from(buf, pairs, t + 1)
}

fn check_leaf(a: number, b: number) -> u64
    requires a <= 255, b <= 255
    returns leaf_ok(a, b)
    trace depends on a, b
{
    if a < 1 || a > 8 { return 0 }
    if b == a + a { return 1 }
    return 0
}

fn check_all(buf: n bytes, n: number, pairs: number) -> u64
    requires pairs <= 32, pairs * 2 <= n, n <= 64
    returns outer_from(buf, pairs, 0)
    trace depends on buf, n, pairs
{
    for t in 0..pairs
        maintains outer_from(buf, pairs, t) == outer_from(buf, pairs, 0)
    {
        let a: u64 := buf[t * 2]
        let b: u64 := buf[t * 2 + 1]
        // Path 1: early return resolves `mid_step -> leaf_ok -> 0` via chained `open`.
        if a < 1 || a > 8 { return 0 }
        // Path 2: helper call resolves `mid_step -> leaf_ok` via `open` + `held K`.
        if check_leaf(a, b) == 0 { return 0 }
    }
    return 1
}
"""
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target):
                res = _pack_ok(src_clean, "check_all", target)
                self.assertEqual(res["verdict"], "shown", res)
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["ok"])

        # Negative control: wrong early return (1 instead of 0) must be refused!
        bad = src_clean.replace("if a < 1 || a > 8 { return 0 }", "if a < 1 || a > 8 { return 1 }")
        for target in ("x86_64", "arm64"):
            with self.subTest(neg_target=target):
                self.assertTrue(_pack_refused(bad, "check_all", target))

    def test_02_subslice_call_and_tailcall_symknow_both_targets(self):
        """Passing a computed-length sub-slice `(steps + off, cnt * 4)` to both a non-tail call
        and a tail call must succeed under `symKnow` + `callQuiet` on both x86_64 and arm64."""
        src = """\
def all_nz_from(xs, cnt, i) {
    if i >= cnt then 1
    else if xs[i * 4] == 0 then 0
    else all_nz_from(xs, cnt, i + 1)
}

def two_slices(xs, cnt1, off1, cnt2, off2) {
    if cnt1 < 1 || cnt1 > 8 || off1 + cnt1 * 4 > len(xs) then 0
    else if cnt2 < 1 || cnt2 > 8 || off2 + cnt2 * 4 > len(xs) then 0
    else if all_nz_from(xs[off1 .. off1 + cnt1 * 4], cnt1, 0) == 0 then 0
    else all_nz_from(xs[off2 .. off2 + cnt2 * 4], cnt2, 0)
}

fn check_sub(sub: s bytes, s: number, cnt: number) -> u64
    requires cnt >= 1, cnt <= 8, s == cnt * 4, s <= 32
    returns all_nz_from(sub, cnt, 0)
    trace depends on sub, s, cnt
{
    for i in 0..cnt
        maintains all_nz_from(sub, cnt, i) == all_nz_from(sub, cnt, 0)
    {
        if sub[i * 4] == 0 { return 0 }
    }
    return 1
}

fn run_two(xs: m bytes, m: number, cnt1: number, off1: number, cnt2: number, off2: number) -> u64
    requires m <= 256, cnt1 <= 256, off1 <= 256, cnt2 <= 256, off2 <= 256
    returns two_slices(xs, cnt1, off1, cnt2, off2)
    trace depends on xs, m, cnt1, off1, cnt2, off2
{
    if cnt1 < 1 || cnt1 > 8 || off1 + cnt1 * 4 > m { return 0 }
    if cnt2 < 1 || cnt2 > 8 || off2 + cnt2 * 4 > m { return 0 }
    // Non-tail call with computed sub-slice length `cnt1 * 4`:
    if check_sub(xs + off1, cnt1 * 4, cnt1) == 0 { return 0 }
    // Tail call with computed sub-slice length `cnt2 * 4`:
    return check_sub(xs + off2, cnt2 * 4, cnt2)
}
"""
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target):
                res = _pack_ok(src, "run_two", target)
                self.assertEqual(res["verdict"], "shown", res)
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["ok"])

        # Negative control: missing bounds check on second slice must be refused!
        bad = src.replace("if cnt2 < 1 || cnt2 > 8 || off2 + cnt2 * 4 > m { return 0 }",
                          "if cnt2 < 1 || cnt2 > 8 { return 0 }")
        for target in ("x86_64", "arm64"):
            with self.subTest(neg_target=target):
                self.assertTrue(_pack_refused(bad, "run_two", target))

    def test_03_packed_6bit_to_3byte_bitfield_divmod_both_targets(self):
        """Packing four 6-bit values via `(w << 6) | (d & 63)` and unpacking three bytes via
        `(w >> 16) & 255`, `(w >> 8) & 255`, `w & 255` must verify on both x86_64 and arm64."""
        src = """\
def pack3(src) {
    [
        if j % 3 == 0 then
            (src[4 * (j / 3)] % 64) * 4 + (src[4 * (j / 3) + 1] % 64) / 16
        else if j % 3 == 1 then
            ((src[4 * (j / 3) + 1] % 64) % 16) * 16 + (src[4 * (j / 3) + 2] % 64) / 4
        else
            ((src[4 * (j / 3) + 2] % 64) % 4) * 64 + (src[4 * (j / 3) + 3] % 64)
        for j in 0..12
    ]
}

fn unpack4to3(out: 12 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1), n >= 16, n <= 16
    ensures out = pack3(src)
    trace depends on n
{
    for g in 0..4
        writes out[.. 3 * g] = pack3(src)[.. 3 * g]
    {
        var w: u64 := 0
        for k in 0..4 unroll {
            let d: u64 := src[4 * g + k]
            w := (w << 6) | (d & 63)
        }
        out[3 * g] := (w >> 16) & 255
        out[3 * g + 1] := (w >> 8) & 255
        out[3 * g + 2] := w & 255
    }
}
"""
        for target in ("x86_64", "arm64"):
            with self.subTest(target=target):
                res = _pack_ok(src, "unpack4to3", target)
                self.assertEqual(res["verdict"], "shown", res)
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["ok"])

        # Negative control: wrong shift `(w >> 15) & 255` must be refused!
        bad = src.replace("out[3 * g] := (w >> 16) & 255", "out[3 * g] := (w >> 15) & 255")
        for target in ("x86_64", "arm64"):
            with self.subTest(neg_target=target):
                self.assertTrue(_pack_refused(bad, "unpack4to3", target))


if __name__ == "__main__":
    unittest.main()
