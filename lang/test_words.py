#!/usr/bin/env python3
"""What a program does with `u32` values, scalars and elements of arrays, can be proved as it is written.

Each expression here is both the contract and the code, so it says what a newcomer may expect to work. Each is also held
against a contract that differs from it in one place, which must not be shown."""
from concurrent.futures import ProcessPoolExecutor
import os
import re
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in (HERE, ROOT / "proof-core", ROOT / "core", ROOT / "kcheck", ROOT / "arm64", ROOT / "advice"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import ode_tool

# (an expression of the words x, y, z and k, another that is not the same. As a parameter each is a `u64`: see `held`)
SCALARS = (
    ("x +% y", "x -% y"), ("x -% y", "y -% x"), ("x *% y", "x *% x"), ("~x", "x"), ("x +% y +% y", "x +% y"),
    ("x ^ y", "x | y"), ("x & y", "x | y"), ("x | y", "x ^ y"),
    ("u32(x << 5)", "u32(x << 6)"), ("x >> 5", "x >> 4"), ("x >>> 7", "x >>> 25"),
    ("(x ^ y) >>> 7", "x ^ (y >>> 7)"), ("(x +% y) >>> 16", "(x +% y) >>> 15"), ("((x +% y) ^ z) >>> 8", "((x +% z) ^ y) >>> 8"),
    ("(x & y) ^ (~x & z)", "(x & z) ^ (~x & y)"), ("(x & y) ^ (x & z) ^ (y & z)", "(x & y) ^ (x & z)"),
    ("(x >>> 2) ^ (x >>> 13) ^ (x >>> 22)", "(x >>> 2) ^ (x >>> 13) ^ (x >>> 21)"), ("(x >>> 7) ^ (x >>> 18) ^ (x >> 3)", "(x >>> 7) ^ (x >>> 18) ^ (x >>> 3)"),
    ("(x ^ (x >> 16)) *% 2246822507", "(x ^ (x >> 16)) *% 2246822509"), ("x ^ u32(x << 13)", "x ^ (x >>> 19)"),
    ("((x >>> 8) & 4278255360) | ((x >>> 24) & 16711935)", "((x >>> 24) & 4278255360) | ((x >>> 8) & 16711935)"),
    ("x -% y +% z", "x -% (y +% z)"), ("x *% 31 +% y", "x *% 33 +% y"),
)
ARRAYS = (
    ("a[i] +% b[i]", "a[i] ^ b[i]"), ("a[i] -% b[i]", "b[i] -% a[i]"), ("a[i] *% b[i]", "a[i] *% a[i]"), ("~a[i]", "~b[i]"),
    ("a[i] ^ b[i]", "a[i] | b[i]"), ("a[i] & b[i]", "a[i] | b[i]"), ("a[i] | b[i]", "a[i] ^ b[i]"), ("a[i] ^ k", "a[i] ^ b[i]"),
    ("u32(a[i] << 3)", "u32(a[i] << 2)"), ("a[i] >> 3", "a[i] >>> 3"), ("a[i] >>> 7", "a[i] >>> 8"),
    ("a[i] *% 3", "a[i] *% 5"), ("a[i] +% a[i]", "a[i]"), ("a[i] +% k +% k", "a[i] +% k"), ("a[i] *% 31 +% b[i]", "b[i] *% 31 +% a[i]"),
    ("a[i] -% 5", "a[i] +% 5"), ("a[i] ^ 5", "a[i] ^ 4"), ("a[i] | 7", "a[i] | 3"), ("a[i] & 255", "a[i] & 127"),
    ("a[i] & 4278255360", "a[i] & 16711935"), ("(a[i] ^ b[i]) >>> 7", "a[i] ^ (b[i] >>> 7)"), ("(a[i] +% 1) >>> 7", "(a[i] >>> 7) +% 1"),
    ("((a[i] +% b[i]) ^ k) >>> 16", "((a[i] +% k) ^ b[i]) >>> 16"), ("(a[i] ^ (a[i] >> 16)) *% 2246822507", "(a[i] ^ (a[i] >> 15)) *% 2246822507"),
    ("(a[i] & b[i]) ^ (~a[i] & k)", "(a[i] & k) ^ (~a[i] & b[i])"), ("a[i] ^ u32(a[i] << 13)", "a[i] ^ (a[i] >>> 19)"),
    ("(a[i] >>> 2) ^ (a[i] >>> 13) ^ (a[i] >>> 22)", "(a[i] >>> 2) ^ (a[i] >>> 13) ^ (a[i] >> 22)"),
)
# (a program that writes words, a part of its contract, and that part saying something else)
WHOLE = (
    ("""extern "C" fn f(out o: [2]u32, a: [2]u32) -> u32
    ensures o == [a[1], a[0]], result == a[0]
    stack(0)
{ o[0] := a[1]
  o[1] := a[0]
  return a[0] }
""", "result == a[0]", "result == a[1]"),
    ("""spec fn mix(x: u32, y: u32) -> u32 { (x +% y) >>> 7 }
extern "C" fn f(out o: [2]u32, a: [2]u32) -> u32
    ensures o == [a[1], a[0]], result == mix(a[0], a[1])
    stack(0)
{ o[0] := a[1]
  o[1] := a[0]
  return (a[0] +% a[1]) >>> 7 }
""", "mix(a[0], a[1])", "mix(a[0], a[0])"),
    ("""extern "C" fn f(mut o: [2]u32, a: [2]u32) -> u32
    ensures o == [a[1], a[0]], result == old(o)[0]
    stack(0)
{ let x = o[0]
  o[0] := a[1]
  o[1] := a[0]
  return x }
""", "old(o)[0]", "old(o)[1]"),
    ("""spec fn two(a: [2]u32) -> [2]u32 { [a[i] for i in 0..2] }
spec fn turned(a: [2]u32) -> [2]u32 { [a[1 - i] for i in 0..2] }
fn copy2(out o: [2]u32, a: [2]vartime u32)
    ensures o == two(a)
{ o[0] := a[0]
  o[1] := a[1] }
extern "C" fn f(out o: [2]u32, a: [2]vartime u32)
    ensures o == two(a)
    stack(32)
{ copy2(out o, a) }
""", "[2]vartime u32)\n    ensures o == two(a)\n    stack(32)\n{ copy2", "[2]vartime u32)\n    ensures o == turned(a)\n    stack(32)\n{ copy2"),
)


def held(text):
    return re.sub(r"\b[xyzk]\b", r"u32(\g<0>)", text)


def scalar(says, does):
    says, does = held(says), held(does)
    return f'extern "C" fn f(x: u64 in 0..4294967296, y: u64 in 0..4294967296, z: u64 in 0..4294967296) -> u32\n    ensures result == {says}\n    stack(0)\n{{\n    return {does}\n}}\n'


def each(says, does):
    says, does = held(says), held(does)
    return (f'extern "C" fn f(out d: [2]u32, a: [2]u32, b: [2]u32, k: u64 in 0..4294967296)\n    ensures d == [{says} for i in 0..2]\n    stack(0)\n'
            f"{{\n    unroll i in 0..2 {{ d[i] := {does} }}\n}}\n")


def one(says, does):
    says, does = held(says).replace("[i]", "[1]"), held(does).replace("[i]", "[1]")
    return f'extern "C" fn f(a: [2]u32, b: [2]u32, k: u64 in 0..4294967296) -> u32\n    ensures result == {says}\n    stack(0)\n{{\n    return {does}\n}}\n'


def verdict(job):
    text, arch = job
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "words.ode"
        p.write_text(text)
        try:
            return ode_tool.run_check(str(p), fn_names=["f"], target=arch, verifier="both")["verdict"]
        except Exception as e:
            return f"error: {e}"


class TestWords(unittest.TestCase):
    def verdicts(self, wrong):
        jobs = [(what, (form(pair[1] if wrong else pair[0], pair[0]), arch))
                for what, form, pairs in (("scalars", scalar, SCALARS), ("arrays", each, ARRAYS), ("an element", one, ARRAYS))
                for pair in pairs for arch in ("x86_64", "arm64")]
        with ProcessPoolExecutor(min(16, os.cpu_count() or 4)) as pool:
            return list(zip(jobs, pool.map(verdict, [j for _, j in jobs])))

    def test_01_what_is_written_is_shown(self):
        bad = [f"{what}, {arch}: {v}\n{text}" for (what, (text, arch)), v in self.verdicts(False) if v != "shown"]
        self.assertFalse(bad, "\n".join(bad[:6]))

    def test_02_another_contract_is_not(self):
        bad = [f"{what}, {arch}: {v}\n{text}" for (what, (text, arch)), v in self.verdicts(True) if v == "shown" or v.startswith("error")]
        self.assertFalse(bad, "\n".join(bad[:6]))

    def test_03_a_turn_wants_a_u32_and_a_number(self):
        for text, want in ((scalar("x", "u16(x) >>> 3"), "`u32(u16(u32(x))) >>> 3`"), (scalar("x", "x >>> 33"), "0..32"),
                           (scalar("x", "u64(x) >>> 65"), "0..64"), (scalar("x", "rotl(x, 7)"), "x >>> 25"),
                           ('spec fn f(n: nat) -> u32 { n >>> 3 }\nextern "C" fn g() -> u32 ensures result == f(1) stack(0) { return 0 }\n', "`u32(n) >>> 3`")):
            self.assertIn(want, verdict((text, "x86_64")))
        self.assertEqual(verdict((scalar("x >>> 32", "x >>> 32"), "x86_64")), "shown")


    def test_04_byte_projection_passed_to_word_callee(self):
        """A byte read from a byte array (`buf[1]`) matches `flatKey` when passed to a callee promising words."""
        tmpl = """spec fn mix(b: u8, a: [2]u32) -> [2]u32 {{
    [a[0] +% u32(b), a[1] ^ u32(b)]
}}
fn leaf(out d: [2]u32, b: u8, a: [2]u32)
    ensures d == mix(b, a)
    stack(0)
{{
    d[0] := a[0] +% u32(b)
    d[1] := a[1] ^ u32(b)
}}
extern "C" fn caller(out d: [2]u32, buf: [4]u8, a: [2]u32)
    ensures d == mix(buf[{want}], a)
    stack(32)
{{
    let b: u8 = buf[1]
    leaf(out d, b, a)
}}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory() as d:
                for want, expect in ((1, "shown"), (2, "not shown")):
                    p = Path(d) / f"pb_{want}.ode"
                    p.write_text(tmpl.format(want=want))
                    v = ode_tool.run_check(str(p), fn_names=["leaf", "caller"], target=arch, verifier="both")["verdict"]
                    if expect == "shown":
                        self.assertEqual(v, "shown", (arch, want, v))
                    else:
                        self.assertNotEqual(v, "shown", (arch, want, v))


    def test_05_dynamic_byte_index_in_word_mode(self):
        """Dynamic byte indexing `buf[i]` on fixed arrays and slices works in word-mode specs."""
        arr_tmpl = """spec fn mix(b: u8, a: [2]u32) -> [2]u32 {{
    [a[0] +% u32(b), a[1] ^ u32(b)]
}}
fn leaf(out d: [2]u32, b: u8, a: [2]u32)
    ensures d == mix(b, a)
    stack(0)
{{
    d[0] := a[0] +% u32(b)
    d[1] := a[1] ^ u32(b)
}}
extern "C" fn caller(out d: [2]u32, buf: [8]vartime u8, i: vartime u64 in 0..7, a: [2]u32)
    ensures d == mix(buf[{idx}], a)
    stack(32)
{{
    let b: u8 = buf[i]
    leaf(out d, b, a)
}}
"""
        slice_tmpl = """spec fn mix(b: u8, a: [2]u32) -> [2]u32 {{
    [a[0] +% u32(b), a[1] ^ u32(b)]
}}
fn leaf(out d: [2]u32, b: u8, a: [2]u32)
    ensures d == mix(b, a)
    stack(0)
{{
    d[0] := a[0] +% u32(b)
    d[1] := a[1] ^ u32(b)
}}
extern "C" fn caller_dyn(out d: [2]u32, buf: []vartime u8, i: vartime u64, a: [2]u32)
    requires i + 1 < buf.len
    ensures d == mix(buf[{idx}], a)
    stack(32)
{{
    let b: u8 = buf[i]
    leaf(out d, b, a)
}}
extern "C" fn caller_const(out d: [2]u32, buf: []vartime u8, a: [2]u32)
    requires buf.len >= 4
    ensures d == mix(buf[{cidx}], a)
    stack(32)
{{
    let b: u8 = buf[2]
    leaf(out d, b, a)
}}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory() as d:
                for idx, expect in (("i", "shown"), ("i + 1", "not shown")):
                    p = Path(d) / f"arr_{expect.replace(' ', '_')}.ode"
                    p.write_text(arr_tmpl.format(idx=idx))
                    v = ode_tool.run_check(str(p), fn_names=["leaf", "caller"], target=arch, verifier="both")["verdict"]
                    if expect == "shown":
                        self.assertEqual(v, "shown", ("arr", arch, idx, v))
                    else:
                        self.assertNotEqual(v, "shown", ("arr", arch, idx, v))
                for idx, cidx, expect in (("i", 2, "shown"), ("i + 1", 2, "not shown"), ("i", 3, "not shown")):
                    p = Path(d) / f"sl_{idx.replace(' ', '')}_{cidx}.ode"
                    p.write_text(slice_tmpl.format(idx=idx, cidx=cidx))
                    v = ode_tool.run_check(str(p), fn_names=["leaf", "caller_dyn", "caller_const"], target=arch, verifier="both")["verdict"]
                    if expect == "shown":
                        self.assertEqual(v, "shown", ("slice", arch, idx, cidx, v))
                    else:
                        self.assertNotEqual(v, "shown", ("slice", arch, idx, cidx, v))


    def test_06_chained_bytes_of_local_frame_to_byte_callee(self):
        """Chaining two byte-output callees through local stack frames says what the first one's words are."""
        tmpl = """spec fn f1(x: [8]u8) -> [8]u8 {{
    [u8(x[0] ^ 3), x[1], x[2], x[3], x[4], x[5], x[6], x[7]]
}}
spec fn f2(x: [8]u8) -> [8]u8 {{
    [x[0], u8(x[1] ^ 5), x[2], x[3], x[4], x[5], x[6], x[7]]
}}
spec fn put0(d: [8]u8, x: [8]u8) -> [8]u8 {{
    d with [0: x[0], 1: x[1]]
}}
fn step1(out d: [8]u8, x: [8]u8)
    ensures d == f1(x)
    stack(0)
{{
    d[0] := x[0] ^ 3
    unroll i in 1..8 {{ d[i] := x[i] }}
}}
fn step2(out d: [8]u8, x: [8]u8)
    ensures d == f2(x)
    stack(0)
{{
    d[0] := x[0]
    d[1] := x[1] ^ 5
    unroll i in 2..8 {{ d[i] := x[i] }}
}}
fn byte_leaf(mut d: [8]u8, x: [8]u8)
    ensures d == put0(old(d), x)
    stack(0)
{{
    d[0] := x[0]
    d[1] := x[1]
}}
extern "C" fn caller(mut d: [8]u8, x: [8]u8)
    ensures d == put0(old(d), {want})
    stack(64)
{{
    var tmp1: [8]u8
    var tmp2: [8]u8
    step1(out tmp1, x)
    step2(out tmp2, tmp1)
    byte_leaf(mut d, tmp2)
}}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory() as d:
                for want, expect in (("f2(f1(x))", "shown"), ("f1(f1(x))", "not shown")):
                    p = Path(d) / f"chain_{expect.replace(' ', '_')}.ode"
                    p.write_text(tmpl.format(want=want))
                    v = ode_tool.run_check(
                        str(p), fn_names=["step1", "step2", "byte_leaf", "caller"],
                        target=arch, verifier="both",
                    )["verdict"]
                    if expect == "shown":
                        self.assertEqual(v, "shown", (arch, want, v))
                    else:
                        self.assertNotEqual(v, "shown", (arch, want, v))

    def test_07_words_written_beside_a_word_returned_or_handed_on(self):
        """A function that writes words may also return one, and may hand on an array of words that its trace may depend on."""
        for text, says, else_ in WHOLE:
            self.assertEqual(text.count(says), 1, says)
            for arch in ("x86_64", "arm64"):
                self.assertEqual(verdict((text, arch)), "shown", (arch, text))
                v = verdict((text.replace(says, else_), arch))
                self.assertFalse(v == "shown" or v.startswith("error"), (arch, else_, v))

    def test_08_a_word_and_its_complement(self):
        """`t +% ~t` has every bit set. Both verifiers know that number for a word by the same fact, "it is no less than 2^32 - 1", and so ask for the same proof."""
        text = """extern "C" fn f(out o: [3]u32, y: vartime u64 in 0..4294967296) -> u32
    ensures result == (u32(y) -% 3) +% ~(u32(y) -% 3)
    ensures o == [u32(y), ~(u32(y) -% 3), (u32(y) -% 3) +% ~(u32(y) -% 3)]
    stack(64)
{
    let a: u32 = u32(y)
    let t: u32 = a -% 3
    let n: u32 = ~t
    let all: u32 = t +% n
    o[0] := a
    o[1] := n
    o[2] := all
    return all
}
"""
        for arch in ("x86_64", "arm64"):
            self.assertEqual(verdict((text, arch)), "shown", arch)
            self.assertNotEqual(verdict((text.replace("result == (u32(y) -% 3)", "result == (u32(y) -% 2)"), arch)), "shown", arch)


if __name__ == "__main__":
    unittest.main()
