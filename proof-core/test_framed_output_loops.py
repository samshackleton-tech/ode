#!/usr/bin/env python3
"""What is known of an array stays known, across calls, loops and joins, until something writes to that array."""
import os
import re
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (os.path.join(ROOT, "lang"), HERE, os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_proof_view

ARCHES = ("x86_64", "arm64")
VERIFY2_BIN = os.path.join(HERE, "verify2-rs", "target", "release", "accord-verify-rust")
VERIFIER = "both" if os.path.exists(VERIFY2_BIN) else "lean"


def _pack(src, fn_name, target="x86_64"):
    with tempfile.TemporaryDirectory() as td:
        src_p = os.path.join(td, "t.ode")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        res = ode_audit.pack_verified(
            src_p,
            out_obj=os.path.join(td, "t.o"),
            fn_name=fn_name,
            target=target,
            verifier=VERIFIER,
        )
        if res.get("verdict") != "shown":
            raise RuntimeError(f"verdict={res.get('verdict')} verifiers={res.get('verifiers')}")
        if VERIFIER == "both":
            for v in ("lean", "rust"):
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
spec fn acc_double(src: [8]u8, i: nat, k: nat, acc: nat) -> nat
    decreases 2 - k
{
    if k >= 2 { acc } else { acc_double(src, i, k + 1, (acc + src[i]) % 256) }
}
spec fn dbl_bytes(src: [8]u8) -> [8]u8 { [u8(acc_double(src, i, 0, 0)) for i in 0..8] }

extern "C" fn dbl_copy(out dst: [8]u8, src: [8]vartime u8)
    ensures dst == dbl_bytes(src)
    stack(0)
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
spec fn sum4_step(src: [4]u8, k: nat, acc: nat) -> nat
    decreases 4 - k
{
    if k >= 4 { acc } else { sum4_step(src, k + 1, (acc + src[k]) % 256) }
}
spec fn hdr_and_sum(src: [4]u8) -> [2]u8 { [42, u8(sum4_step(src, 0, 0))] }

extern "C" fn write_hdr_sum(out dst: [2]u8, src: [4]vartime u8)
    ensures dst == hdr_and_sum(src)
    stack(0)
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
spec fn pick_row(src: [8]u8, flag: u64) -> [8]u8 {
    [if flag != 0 { src[i] } else { u8((src[i] + 1) % 256) } for i in 0..8]
}

extern "C" fn store_branch_then_loop(out dst: [8]u8, src: [8]vartime u8, flag: vartime u64) -> u64
    ensures dst == pick_row(src, flag), result == add_k(0, 0)
    stack(0)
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
spec fn masked_el(src: [8]u8, i: nat, flag: u64) -> u8 { if flag != 0 { src[i] } else { 0 } }
spec fn masked_bytes(src: [8]u8, flag: u64) -> [8]u8 { [masked_el(src, i, flag) for i in 0..8] }
spec fn pair_1_5() -> [2]u8 { [1, 5] }

extern "C" fn masked_copy(out dst: [8]u8, src: [8]vartime u8, flag: vartime u64)
    ensures dst == masked_bytes(src, flag)
    stack(0)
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

extern "C" fn write_after_asymmetric_join(out dst: [2]u8, flag: vartime u64)
    ensures dst == pair_1_5()
    stack(0)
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
spec fn pair_42_7() -> [2]u8 { [42, 7] }

extern "C" fn bad_clobber_wrote(out dst: [2]u8)
    ensures dst == pair_42_7()
    stack(0)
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
spec fn id_bytes(src: [8]u8) -> [8]u8 { [src[i] for i in 0..8] }

extern "C" fn bad_clobber_range(out dst: [8]u8, src: [8]vartime u8)
    ensures dst == id_bytes(src)
    stack(0)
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
spec fn sum2(src: [2]u8, k: nat, acc: nat) -> nat
    decreases 2 - k
{
    if k >= 2 { acc } else { sum2(src, k + 1, (acc + src[k]) % 256) }
}
spec fn hdr_sum2(src: [2]u8) -> [2]u8 { [99, u8(sum2(src, 0, 0))] }

extern "C" fn hdr_and_loop(out dst: [2]u8, src: [2]vartime u8)
    ensures dst == hdr_sum2(src)
    stack(0)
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
                    with open(src_p, "w", encoding="utf-8") as f:
                        f.write(src)
                    res = ode_audit.pack_verified(
                        src_p, out_obj=obj_p,
                        fn_name="hdr_and_loop", target=arch, verifier=VERIFIER,
                    )
                    for v in (("lean", "rust") if os.path.exists(VERIFY2_BIN) else ("lean",)):
                        aud = ode_audit.audit_binary(obj_p, contract=res["contract_b32"], verifier=v)
                        self.assertEqual(aud["verdict"], "shown", f"{v}/{arch}: {aud}")

    def test_08_a_write_in_a_loop_for_one_rare_input_is_refused(self):
        src = """
spec fn pair_42_7() -> [2]u8 { [42, 7] }

extern "C" fn sneaky_clobber_wrote(out dst: [2]u8, x: vartime u64)
    ensures dst == pair_42_7()
    stack(0)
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
                self.assertIn("a byte of the run is not known written", _pack_refused(src, "sneaky_clobber_wrote", target=arch))

    def test_09_second_output_explicit_bytes_not_blocked_by_first_output_same_leaf_range(self):
        src = """
spec fn leaf(v: u8) -> [2]u8 { [v for i in 0..2] }
spec fn wrap(v: u8) -> [2]u8 { leaf(v) }

extern "C" fn two_outs(out a: [2]u8, out b: [2]u8, v: vartime u64 in 0..256)
    ensures a == leaf(v), b == wrap(v)
    stack(0)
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
spec fn sum4(src: [4]u8, k: nat, acc: nat) -> nat
    decreases 4 - k
{
    if k >= 4 { acc } else { sum4(src, k + 1, (acc + src[k]) & 255) }
}
spec fn tbl(src: [4]u8) -> [8]u8 {
    [u8((sum4(src, 0, 0) + i / 2) & 255) for i in 0..8]
}

extern "C" fn fill_counts(out dst: [8]u8, src: [4]vartime u8)
    ensures dst == tbl(src)
    stack(0)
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
spec fn out2(flag: u64) -> [2]u8 { [byte_val(flag, i) for i in 0..2] }
spec fn last_byte(flag: u64) -> u8 { if flag != 0 { 1 } else { 2 } }
spec fn out5(v: u8, flag: u64) -> [5]u8 { [if i < 4 { v } else { last_byte(flag) } for i in 0..5] }

extern "C" fn store_then_join(out dst: [2]u8, flag: vartime u64)
    ensures dst == out2(flag)
    stack(0)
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

extern "C" fn loop_then_join(out dst: [5]u8, v: vartime u64 in 0..256, flag: vartime u64)
    ensures dst == out5(v, flag)
    stack(0)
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
spec fn pair_42_7() -> [2]u8 { [42, 7] }

extern "C" fn bad_one_branch_writes(out dst: [2]u8, flag: vartime u64)
    ensures dst == pair_42_7()
    stack(0)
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


SPECS = """
spec fn ones() -> [32]u8 { [1 for i in 0..32] }
spec fn twos() -> [32]u8 { [2 for i in 0..32] }
spec fn eights() -> [8]u8 { [8 for i in 0..8] }
spec fn nth(i: nat) -> u8 { i % 256 }
spec fn ups() -> [32]u8 { [nth(i) for i in 0..32] }
spec fn half() -> [16]u8 { [2 for i in 0..16] }
spec fn four() -> [4]u32 { [1 for i in 0..4] }
spec fn plus(i: nat, k: u64) -> nat { i + k }
spec fn first_one(s: [8]u8) -> [8]u8 { s with [0: 1] }
spec fn pick(x: u64) -> u64 { if x == 0 { 3 } else { 4 } }

fn fill1(out o: [32]u8)
    ensures o == ones()
{
    for i in 0..32 invariant o[0..i] == ones()[0..i] { o[i] := 1 }
}

fn count_from(out o: [4]u64, k: u64 in 0..8)
    ensures o == [plus(i, k) for i in 0..4]
{ unroll i in 0..4 { o[i] := i + k } }

fn eight(out o: [8]u8)
    ensures o == eights()
{ unroll i in 0..8 { o[i] := 8 } }

fn step8(out o: [8]u8)
    ensures o == [i for i in 0..8]
{ unroll i in 0..8 { o[i] := i } }

fn count_up(out o: [32]u8)
    ensures o == ups()
{ for i in 0..32 invariant o[0..i] == ups()[0..i] { o[i] := i } }

fn set_one(mut s: [8]u8)
    ensures s == first_one(old(s))
{ s[0] := 1 }

fn three(out o: [3]u8)
    ensures o == [7, 8, 9]
{ o[0] := 7
  o[1] := 8
  o[2] := 9 }

fn fill2(out o: [32]u8)
    ensures o == twos()
{
    for i in 0..32 invariant o[0..i] == twos()[0..i] { o[i] := 2 }
}
"""
SPECS += "".join(re.sub(r"\((out .*)", r"_too(\1", f, count=1) for f in re.split(r"(?m)^(?=fn (?!eight|step8|fill1|count_|set_one))", SPECS)[1:])    # `three_too`, `fill2_too`
FILL_A = "for i in 0..32 invariant a[0..i] == ones()[0..i] { a[i] := 1 }"
FILL_B = "for i in 0..32 invariant b[0..i] == twos()[0..i] { b[i] := 2 }"
PICK = "var r: u64 := 0\n if x == 0 { r := 3 } else { r := 4 }\n join invariant r == pick(x)\n return r"
BYTES = "out a: [32]u8, out b: [32]u8", "a == ones(), b == twos()"
WORDS = "out a: [4]u32, out b: [32]u8", "a == four(), b == twos()"
MUT = "mut a: [8]u8, out b: [32]u8", "a == first_one(old(a)), b == twos()"

GOOD = {  # arguments, what is ensured, body
    "two calls": ("out a: [32]u8, out b: [32]u8", "a == twos(), b == twos()", "fill2(a)\n fill2(b)"),
    "a loop, then a call": (*BYTES, f"{FILL_A}\n fill2(b)"),
    "a call, then a loop": (*BYTES, f"fill2(b)\n {FILL_A}"),
    "two loops": (*BYTES, f"{FILL_A}\n {FILL_B}"),
    "one loop fills both": (*BYTES, """for i in 0..32 invariant a[0..i] == ones()[0..i] invariant b[0..i] == twos()[0..i]
        { a[i] := 1\n b[i] := 2 }"""),
    "a loop says the whole array again": (*BYTES, f"""{FILL_A}
        for i in 0..32 invariant a == ones(), b[0..i] == twos()[0..i] {{ b[i] := 2 }}"""),
    "a filled array is scratch in a loop": (*BYTES, f"""fill2(a)
        for i in 0..32 invariant b[0..i] == twos()[0..i] {{ b[i] := 2\n a[i] := 3 }}
        {FILL_A}"""),
    "an array is scratch for a call in a loop": (*BYTES, f"""{FILL_A}
        for i in 0..3 {{ fill2(a)\n fill2(b) }}
        {FILL_A}
        fill2(b)"""),
    "words, then a loop": (*WORDS, f"unroll i in 0..4 {{ a[i] := 1 }}\n {FILL_B}"),
    "words, scratch in a loop": (*WORDS, """unroll i in 0..4 { a[i] := 1 }
        for i in 0..32 invariant b[0..i] == twos()[0..i] { b[i] := 2\n a[0] := 3 }
        a[0] := 1\n unroll i in 1..4 { a[i] := 1 }"""),
    "a mutable array is not touched": ("mut a: [8]u8, out b: [32]u8", "a == old(a), b == twos()", FILL_B),
    "a mutable array is changed before a loop": (*MUT, f"a[0] := 1\n {FILL_B}"),
    "a loop says a mutable array again": (*MUT, """a[0] := 1
        for i in 0..32 invariant a == first_one(old(a)), b[0..i] == twos()[0..i] { b[i] := 2 }"""),
    "bytes over a join": (BYTES[0] + ", x: vartime u64", BYTES[1] + ", result == pick(x)", f"{FILL_A}\n fill2(b)\n {PICK}"),
    "words over a join": (WORDS[0] + ", x: vartime u64", WORDS[1] + ", result == pick(x)",
                          f"unroll i in 0..4 {{ a[i] := 1 }}\n fill2(b)\n {PICK}"),
    "a mutable array over a join": (MUT[0] + ", x: vartime u64", MUT[1] + ", result == pick(x)", f"a[0] := 1\n fill2(b)\n {PICK}"),
    "a join says what both arms have written": ("out a: [32]u8, x: vartime u64", "a == twos()",
                                                f"if x == 0 {{ fill2(a) }} else {{ {FILL_B.replace('b[', 'a[')} }}\n join invariant a == twos()"),
    "the arms make the same words": ("out c: [4]u32, s: [4]vartime u32, t: [4]vartime u32, x: vartime u64", "c == [s[i] +% t[i] for i in 0..4]",
                                     """let p = s.u32x4(0)\n let q = t.u32x4(0)\n var v: u32x4 := p
        if x == 0 { v := p +% q } else { v := p +% q }\n join invariant x == x\n c.u32x4(0) := v"""),
    "the arms write different words": ("out a: [2]u32, x: vartime u64", "a == [1, 1]", """a[0] := 1\n a[1] := 1
        if x == 0 { a[0] := 3 } else { a[1] := 4 }
        join invariant x == x
        a[0] := 1\n a[1] := 1"""),
    "an arm finds out what a byte of its own is": ("x: vartime u64 in 0..256, y: vartime u64", "result == x", """var t: [8]u8\n t[0] := x\n var r: u64 := x
        if x == 7 {
            if y == 3 { r := 1 } else { r := 2 }
            join invariant x == 7
            r := t[0]
        }
        join invariant r == x
        return r"""),
}

RARE = "x == 123456789"    # No trial run comes to such an input: only a proof can tell.
BAD = {
    "a loop writes a filled array": (*BYTES, f"""{FILL_A}
        for i in 0..32 invariant b[0..i] == twos()[0..i] {{ b[i] := 2\n if {RARE} {{ a[3] := 9 }} }}"""),
    "a loop breaks what it says again": (*BYTES, f"""{FILL_A}
        for i in 0..32 invariant a == ones(), b[0..i] == twos()[0..i] {{ b[i] := 2\n if {RARE} {{ a[3] := 9 }} }}"""),
    "a call in a loop": (*BYTES, f"{FILL_A}\n fill2(b)\n for i in 0..3 {{ if {RARE} {{ fill2(a) }} }}"),
    "a call in one arm": (*BYTES, f"{FILL_A}\n fill2(b)\n if {RARE} {{ fill2(a) }}\n join invariant x == x"),
    "a loop writes a word": (*WORDS, f"""unroll i in 0..4 {{ a[i] := 1 }}
        for i in 0..32 invariant b[0..i] == twos()[0..i] {{ b[i] := 2\n if {RARE} {{ a[0] := 3 }} }}"""),
    "one arm writes a word": (*WORDS, f"unroll i in 0..4 {{ a[i] := 1 }}\n fill2(b)\n if {RARE} {{ a[0] := 3 }}\n join invariant x == x"),
    "a loop writes a mutable array": (*MUT, f"""a[0] := 1
        for i in 0..32 invariant b[0..i] == twos()[0..i] {{ b[i] := 2\n if {RARE} {{ a[1] := 7 }} }}"""),
    "one arm writes a mutable array": (*MUT, f"a[0] := 1\n fill2(b)\n if {RARE} {{ a[1] := 7 }}\n join invariant x == x"),
}

# The attacks give both verifiers a statement and a proof that were changed by hand. The function keeps what it knows of `a` past a place
# where `c` is written: a statement writes `c` before the place, at it and after it. In the attack the one at the place writes to `a`.
KNOWN = {  # what is known of `a`: its type, what it holds, how it is filled; and the writes to `c` that are tried with it
    "a loop": ("out a: [32]u8", "ones()", FILL_A, ("a byte", "eight bytes", "a call", "a call, byte by byte")),
    "a call": ("out a: [32]u8", "ones()", "fill1(a)", ("a call",)),
    "bytes": ("out a: [3]u8", "[9, 9, 9]", "unroll i in 0..3 { a[i] := 9 }", ("a byte", "a call, byte by byte")),
    "words": ("out a: [4]u32", "[9 for i in 0..4]", "unroll i in 0..4 { a[i] := 9 }", ("a word", "a vector")),
    "a loop of words": ("out a: [4]u32", "four()", "for i in 0..4 invariant a[0..i] == four()[0..i] { a[i] := 1 }", ("a word", "a vector")),
    "changed": ("mut a: [2]u8", "old(a) with [0: 9, 1: 9]", "a[0] := 9\n a[1] := 9", ("a byte",)),
    "as given": ("mut a: [32]u8", "old(a)", "", ("a byte", "eight bytes", "a call")),
}
WRITTEN = {  # the type of `c`, what it holds in the end, the statement
    "a byte": ("[1]u8", "[7]", "c[0] := 7"),
    "eight bytes": ("[8]u8", "[7, 0, 0, 0, 0, 0, 0, 0]", "c.u64(0) := 7"),
    "a word": ("[1]u32", "[7 for i in 0..1]", "c[0] := 7"),
    "a vector": ("[4]u32", "s", "c.u32x4(0) := v"),
    "a call": ("[32]u8", "twos()", "fill2(c)"),
    "a call, byte by byte": ("[3]u8", "[7, 8, 9]", "three(c)"),
}
AT = {"a loop": "for i in 0..3 {{ {} }}", "the first arm": "if x == 0 {{ {} }}\n join invariant x == x",
      "the second arm": "if x == 0 {{ }} else {{ {} }}\n join invariant x == x"}

# The same for two arrays of the function's own: `t` is known, and at the place `u` is written.
OWN = {  # their type, how each is filled, how `u` is written at the place, what the first element of `t` is
    "bytes": ("[8]u8", "unroll i in 0..8 { @[7 - i] := 5 }", "u[0] := 6", "5"),
    "words": ("[4]u32", "unroll i in 0..4 { @[3 - i] := 5 }", "u[0] := 6", "5"),
    "eight bytes": ("[4]u64", "unroll i in 0..4 { @[3 - i] := 5 }", "u[0] := 6", "5"),
    "a call": ("[32]u8", "fill2(out @)", "fill1(out u)", "twos()[0]"),
    "a call, eight bytes each, kept out of the trace": ("[4]u64", "count_from(out @, k)", "u[0] := 6", "plus(0, k)"),
    "a call, element by element": ("[32]u8", "count_up(out @)", "fill1(out u)", "nth(0)"),
    "a call, a byte of it": ("[32]u8", "count_up(out @)", "u[0] := 6", "nth(0)"),
    "a mutable array": ("[8]u8", "eight(out @)\n set_one(mut @)", "set_one(mut u)", "first_one(eights())[0]"),
}

PAIR = """
record Pair { x: u64 in 0..16, y: u64 }
spec fn as_x(v: u64) -> u64 { v % 16 }
fn make(out o: Pair, v: u64 in 0..16)
    ensures o.x == as_x(v), o.y == v
{ o.x := v
  o.y := v }
extern "C" fn both(out r: Pair, v: u64 in 0..16)
    ensures r.x == as_x(v), r.y == v
    stack(32)
{ make(r, v) }
"""
LEAK = """
extern "C" fn leak(mut s: [8]vartime u8, k: vartime u64 in 0..256) -> vartime u64
    ensures result == k, s == old(s) with [0: 0]
    stack(0)
{
    s[0] := k
    for i in 0..3 { }
    let r = s[0]
    s[0] := 0
    if r == 77 { return r }
    return r
}
"""


# A use of the frame in a statement: a place counted from the stack pointer.
FRAME = r"(\.rsp |_sp \.(?!x30)x\d+ )(0x\w+)"


def below(run, off, size, n):
    """The lines of a statement that promise: this number in what is written is below `n`."""
    return [f"left {run}.{off}.{size} {run} {off} {size}", f"postfact (bin < (name {run}.{off}.{size}) (num {n}))"]


def _program(args, ensures, body):
    result = " -> u64" if "result" in ensures else ""
    nds = "\n    needs(x86_64: avx)" if "u32x4" in body else ""
    return f'{SPECS}\nextern "C" fn both({args}){result}\n    ensures {ensures}{nds}\n    stack(128)\n{{\n    {body}\n}}\n'


def _statement_and_proof(src, fn_name, arch):
    with tempfile.TemporaryDirectory() as td:
        src_p, obj_p = os.path.join(td, "t.ode"), os.path.join(td, "t.o")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        ode_audit.pack_verified(src_p, out_obj=obj_p, fn_name=fn_name, target=arch, verifier=VERIFIER)
        return ode_proof_view.statement_of(obj_p)


class TestArraysStayKnown(unittest.TestCase):
    def says(self, lines, proof, want):
        """Both verifiers, given a statement and a proof as they are, show it, or read it and refuse it (with these words)."""
        with tempfile.TemporaryDirectory() as td:
            paths = [os.path.join(td, name) for name in ("statement", "proof")]
            for path, text in zip(paths, (lines, proof)):
                with open(path, "w", encoding="utf-8") as f:
                    f.write("\n".join(text) + "\n")
            for verifier in (os.path.join(HERE, ".lake", "build", "bin", "accord-verify-lean"), VERIFY2_BIN):
                r = subprocess.run([verifier, "--statement", *paths], capture_output=True, text=True)
                said = r.stdout + r.stderr
                self.assertEqual((r.returncode == 0, said.startswith("shown")), (want == "shown",) * 2, (verifier, said))
                self.assertRegex(said, want, verifier)
                if want != "shown":    # The functions that it calls are shown first.
                    self.assertRegex(said, "in `?accord_", verifier)

    def write_to_a(self, lines, proof, arch, call):
        """The last write to `c` but one goes to `a`: a store by its register, a call by where the called function takes its array."""
        (c, a), numbers = (("rdi", "rsi"), {"7": "6", "6": "7"}) if arch == "x86_64" else (("x0", "x1"), {"0": "1", "1": "0"})
        lines, proof = list(lines), list(proof)
        main = max(k for k, line in enumerate(lines) if line.startswith("fn "))
        if not call:
            *_, there, _ = (k for k, line in enumerate(lines) if k > main and f".{c} 0x0" in line)
            lines[there] = lines[there].replace(f".{c} 0x0", f".{a} 0x0")
            return lines, proof
        *_, called, _ = (line.split()[-1] for line in lines[main:] if re.search(r" \.(call|bl) ", line))
        for text, head in ((lines, "fn "), (proof, "for ")):
            for k in range(text.index(head + called) + 1, len(text)):
                if text[k].startswith(head): break
                if text[k].startswith(("i ", "argregs ")):
                    text[k] = re.sub(rf"\b({c}|{a})\b", lambda m: a if m[0] == c else c, text[k])
                elif text[k].startswith("d "):    # In a row of the proof a register is its number.
                    d, number, *terms = text[k].split()
                    pairs = sorted((int(numbers.get(n, n)), by) for n, by in (term.split(":") for term in terms))
                    text[k] = " ".join([d, number, *(f"{n}:{by}" for n, by in pairs)])
        return lines, proof

    def test_shown(self):
        for name, parts in GOOD.items():
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    _pack(_program(*parts), "both", target=arch)

    def test_refused_where_no_trial_run_finds_the_fault(self):
        for name, (args, *parts) in BAD.items():
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    said = _pack_refused(_program(args + ", x: vartime u64", *parts), "both", target=arch)
                    self.assertRegex(said, "refused|no proof of")
                    self.assertNotIn("disagrees", said)

    def test_an_invariant_with_a_list_of_another_length(self):
        for way in ("out", "mut"):
            for place in ("for i in 0..3 invariant a == half() { }", "if x == 0 { }\n join invariant a == half()"):
                with self.subTest(way=way, place=place):
                    said = _pack_refused(_program(f"{way} a: [32]u8, x: vartime u64", "a == twos()", f"fill2(a)\n {place}"), "both")
                    self.assertIn("`a` has 32 bytes, and `half` gives 16", said)

    def test_attack_a_write_at_the_place_goes_to_the_kept_array(self):
        for known, (a, holds, fill, writes) in KNOWN.items():
            for written, (at, place) in ((w, p) for w in writes for p in AT.items()):
                c, value, write = WRITTEN[written]
                call = write.endswith("(c)")
                src = _program(f"out c: {c}, {a}, s: [4]vartime u32, x: vartime u64", f"c == {value}, a == {holds}",
                               f"let v = s.u32x4(0)\n {fill}\n {write}\n {place.format(write.replace('(c)', '_too(c)'))}\n {write}")
                for arch in ARCHES:
                    with self.subTest(known, written=written, at=at, arch=arch):
                        lines, proof = _statement_and_proof(src, "both", arch)
                        self.says(lines, proof, "shown")
                        lines, proof = self.write_to_a(lines, proof, arch, call)
                        self.says(lines, proof, "refused|need ")
                        *_, keep = (k for k, line in enumerate(proof) if line.startswith("keep "))
                        rest = [line for line in proof[keep + 1:] if not line.startswith("drop_array")]
                        self.says(lines, [*proof[:keep + 1], "drop_array a0 a1", *rest], "refused|need ")

    def test_attack_a_write_at_the_place_goes_to_an_array_of_its_own(self):
        for known, (ty, fill, write, value) in OWN.items():
            for at, place in AT.items():
                if at == "a loop" and "mut u" in write: continue    # A loop forgets what it changes, and `mut u` needs to know it.
                src = _program("k: u64 in 0..8, x: vartime u64", f"result == {value}", f"var t: {ty}\n var u: {ty}\n {fill.replace('@', 't')}\n {fill.replace('@', 'u')}\n "
                               f"{place.format(write)}\n let r: u64 = t[0]\n return r")
                for arch in ARCHES:
                    with self.subTest(known, at=at, arch=arch):
                        lines, proof = _statement_and_proof(src, "both", arch)
                        self.says(lines, proof, "shown")
                        *_, (k, there), (_, read) = ((k, m) for k, line in enumerate(lines) if (m := re.search(FRAME, line)))
                        lines[k] = lines[k][:there.start(2)] + read[2] + lines[k][there.end(2):]    # The last use of the frame reads `t[0]`.
                        self.says(lines, proof, "refused|need ")

    def test_attack_an_arm_fills_another_array(self):
        """Both arms fill `t`, so it is known after them. In the attack an arm fills `u`, of which nothing is known there: `u` is filled later."""
        for known, (ty, fill, _, value) in OWN.items():
            if known == "words": continue            # Each arm makes terms of its own for them: they are not known after the join.
            if known == "a mutable array": continue    # `set_one(mut u)` would be refused by itself, as nothing is known of `u`.
            t, u = (fill.replace("@", a) for a in "tu")
            src = _program("k: u64 in 0..8, x: vartime u64", f"result == {value}", f"var t: {ty}\n var u: {ty}\n if x == 0 {{ {t} }} else {{ {t} }}\n join invariant x == x\n "
                           f"let r: u64 = t[0]\n {u}\n return r")
            for arch in ARCHES:
                lines, proof = _statement_and_proof(src, "both", arch)
                self.says(lines, proof, "shown")
                uses = [(k, m) for k, line in enumerate(lines) if (m := re.search(FRAME, line))]
                n, rest = divmod(len(uses) - 1, 3)    # `t` is filled, and again; then `t[0]` is read; then `u` is filled.
                self.assertEqual(rest, 0, lines)
                *_, keep = (k for k, line in enumerate(proof) if line.startswith("keep "))
                for arm, want in ((1, "refused"), (2, r"refused: at (the )?join place \d+ (something written|stack slot|a (trace-clean )?local buffer)")):
                    with self.subTest(known, arm=arm, arch=arch):
                        (k, there), (_, other) = uses[arm * n - 1], uses[-1]
                        changed = [*lines[:k], lines[k][:there.start(2)] + other[2] + lines[k][there.end(2):], *lines[k + 1:]]
                        address = re.search(r"\.(?:lea|add_of_sp) \.(\w+)", lines[k])    # A register that holds the address does so no more: the place does not keep it.
                        kept = proof[keep].replace(f" {address[1]} ", " ") if address else proof[keep]
                        self.says(changed, [*proof[:keep], kept, *proof[keep + 1:]], want)

    def test_attack_a_place_says_what_is_not_so(self):
        for name in ("two loops", "a loop says the whole array again", "a join says what both arms have written"):
            for arch in ARCHES:
                lines, proof = _statement_and_proof(_program(*GOOD[name]), "both", arch)
                lines.append("def threes = (each (num 3) v0 (num 0) (num 32))")
                for k, line in enumerate(proof):
                    said = re.match(r"array (a\d) \(num 0\) (.*) \((call f\d)\)$", line)
                    if said is None: continue
                    run, end, f = said.groups()
                    with self.subTest(name, arch=arch, line=line):
                        for changed in {line.replace(f, "call threes"), line.replace(end, "(num 32)")} - {line}:
                            self.says(lines, [*proof[:k], changed, *proof[k + 1:]], "refused|need ")
                        also = [x.replace(f, "call threes") if x.startswith(f"ensures {run} ") else x for x in lines]    # as the contract says too
                        self.says(also, [*proof[:k], line.replace(f, "call threes"), *proof[k + 1:]], "refused|need ")

    def test_attack_the_arms_make_other_words(self):
        for arch, add, xor in (("x86_64", ".xpaddd ", ".xpxor "), ("arm64", ".add4s ", ".eor ")):
            with self.subTest(arch=arch):
                lines, proof = _statement_and_proof(_program(*GOOD["the arms make the same words"]), "both", arch)
                first, second = (k for k, line in enumerate(lines) if add in line)
                for k in (first, second):
                    self.says([*lines[:k], lines[k].replace(add, xor), *lines[k + 1:]], proof, "the table of words changed|not known to hold|not seen to be the ones that it says|proof ended early|need ")

    def test_attack_a_called_function_promises_another_bound(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                lines, proof = _statement_and_proof(PAIR, "both", arch)
                k = lines.index(below("o", 0, 8, 16)[1])
                for changed in ([], below("o", 0, 8, 17)[1:], below("o", 8, 8, 16), below("o", 0, 4, 16)):
                    self.says([*lines[:k], *changed, *lines[k + 1:]], proof, "proof ended early|need |refused")

                # A bound on one byte is none on eight, nor on a larger byte beside it.
                step = "out r: [8]u8", "r == [i for i in 0..8]", "step8(r)"
                lines, proof = _statement_and_proof(_program(*step), "both", arch)
                k = lines.index("arg o out 8") + 1
                lines = [*lines[:k], *below("o", 0, 1, 1), *lines[k:]]
                k = lines.index("arg a0 out 8") + 1
                self.says([*lines[:k], *below("a0", 0, 1, 1), *lines[k:]], proof, "shown")
                self.says([*lines[:k], *below("a0", 0, 8, 1), *lines[k:]], proof, "proof ended early|need ")
                self.says([*lines[:k], *below("a0", 1, 1, 1), *lines[k:]], proof, "proof ended early|need ")
                # Where the list itself says what every byte is, a bound that follows from it is shown without a promise of it.
                eights = "out r: [8]u8", "r == eights()", "eight(r)"
                lines, proof = _statement_and_proof(_program(*eights), "both", arch)
                k = lines.index("arg a0 out 8") + 1
                self.says([*lines[:k], *below("a0", 1, 1, 9), *lines[k:]], proof, "shown")

                # The bytes are known as words, and of these no bound is.
                lines, proof = _statement_and_proof(_program(*GOOD["the arms make the same words"]), "both", arch)
                k = lines.index("arg a0 out 16") + 1
                self.says([*lines[:k], *below("a0", 0, 4, 9), *lines[k:]], proof, "proof ended early|need ")

    def test_a_kept_byte_stays_out_of_the_trace(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                lines, proof = _statement_and_proof(LEAK, "leak", arch)
                self.says(lines, proof, "shown")
                self.says([*lines, "hidden a1"], proof, "trace")


if __name__ == "__main__":
    unittest.main()
