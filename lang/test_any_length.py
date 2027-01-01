#!/usr/bin/env python3
"""Arrays of any length that a function changes (`paper/PROPOSALS/arrays-of-any-length.md`).

Each program of `PROGRAMS` is shown by both verifiers for both processors, with elements of 1, 2, 4 and 8 bytes, and does what its model in Python does. Each
change of it that is listed makes it wrong, and is refused. A statement and its proof are also changed at random: the two verifiers, which are written apart,
answer alike."""
import ctypes
import os
from pathlib import Path
import platform
import random
import re
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
for d in (HERE, HERE.parent / "proof-core"):
    if str(d) not in sys.path: sys.path.insert(0, str(d))

import ode2_acc
import ode2_type
import ode_tool
from test_array_parts import ARCHES, TestArrayParts, pack, type_check, verdicts

# name: (the source, what can be wrong: (what, the text, the text instead), what it makes of its arrays and numbers, where an element is below `m`)
PROGRAMS = {
    "fill": ("""\
extern "C" fn fill(out a: []u8, b: u64)
    ensures a == [u8(b) for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len
        invariant a[0..i] == [u8(b) for j in 0..i]
    {
        a[i] := b
    }
}
""", [("all but the first", "for i in 0..a.len\n", "for i in 1..a.len\n"),
      ("one too many", "for i in 0..a.len\n", "for i in 0..a.len + 1\n"),
      ("an invariant that goes one too far", "a[0..i] == [u8(b) for j in 0..i]", "a[0..i + 1] == [u8(b) for j in 0..i + 1]"),
      ("another byte", "a[i] := b", "a[i] := b + 1")],
        lambda m, a, b: [b % m] * len(a)),
    "copy": ("""\
extern "C" fn copy(mut a: []u8, src: []u8)
    requires a.len == src.len
    ensures a == [src[i] for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len
        invariant a[0..i] == [src[j] for j in 0..i]
    {
        a[i] := src[i]
    }
}
""", [("nothing of the lengths", "    requires a.len == src.len\n", ""),
      ("one too many", "for i in 0..a.len\n", "for i in 0..a.len + 1\n"),
      ("always the first", "a[i] := src[i]", "a[i] := src[0]")],
        lambda m, a, src: src),
    "copy_n": ("""\
extern "C" fn copy_n(mut a: []u8, src: []u8, n: vartime u64)
    requires n <= a.len, n <= src.len
    ensures a[0..n] == src[0..n], a[n..a.len] == old(a)[n..a.len]
    stack(0)
{
    for i in 0..n
        invariant a[0..i] == [src[j] for j in 0..i]
        invariant a[i..a.len] == old(a)[i..a.len]
    {
        a[i] := src[i]
    }
}
""", [("all of it", "for i in 0..n\n", "for i in 0..a.len\n"),
      ("one less", "for i in 0..n\n", "for i in 0..n - 1\n"),
      ("nothing of the other length", ", n <= src.len", "")],
        lambda m, a, src, n: src[:n] + a[n:]),
    "add1": ("""\
extern "C" fn add1(mut a: []u8)
    ensures a == [u8(old(a)[i] + 1) for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len
        invariant a[0..i] == [u8(old(a)[j] + 1) for j in 0..i]
        invariant a[i..a.len] == old(a)[i..a.len]
    {
        a[i] := a[i] +% 1
    }
}
""", [("two", "a[i] := a[i] +% 1", "a[i] := a[i] +% 2"),
      ("nothing of the rest in the loop", "        invariant a[i..a.len] == old(a)[i..a.len]\n", "")],
        lambda m, a: [(x + 1) % m for x in a]),
    "xor_into": ("""\
extern "C" fn xor_into(mut a: []u8, src: []u8)
    requires a.len == src.len
    ensures a == [old(a)[i] ^ src[i] for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len
        invariant a[0..i] == [old(a)[j] ^ src[j] for j in 0..i]
        invariant a[i..a.len] == old(a)[i..a.len]
    {
        a[i] := a[i] ^ src[i]
    }
}
""", [("another operation", "a[i] := a[i] ^ src[i]", "a[i] := a[i] & src[i]")],
        lambda m, a, src: [x ^ y for x, y in zip(a, src)]),
    "reverse": ("""\
extern "C" fn reverse(mut a: []u8)
    ensures a == [old(a)[a.len - 1 - i] for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len / 2
        invariant 2 * i <= a.len
        invariant a[0..i] == [old(a)[a.len - 1 - j] for j in 0..i]
        invariant a[i..a.len - i] == old(a)[i..a.len - i]
        invariant a[a.len - i..a.len] == [old(a)[a.len - 1 - j] for j in a.len - i..a.len]
    {
        let x = a[i]
        let y = a[a.len - 1 - i]
        a[i] := y
        a[a.len - 1 - i] := x
    }
}
""", [("the one half twice", "a[a.len - 1 - i] := x", "a[a.len - 1 - i] := y"),
      ("the place beside it", "let y = a[a.len - 1 - i]", "let y = a[a.len - 2 - i]")],
        lambda m, a: a[::-1]),
    "shift": ("""\
extern "C" fn shift(mut a: []u8, k: vartime u64)
    requires k <= a.len
    ensures a[0..a.len - k] == [old(a)[i + k] for i in 0..a.len - k], a[a.len - k..a.len] == [0 for i in a.len - k..a.len]
    stack(0)
{
    for i in 0..a.len - k
        invariant a[0..i] == [old(a)[j + k] for j in 0..i]
        invariant a[i..a.len] == old(a)[i..a.len]
    {
        a[i] := a[i + k]
    }
    for i in a.len - k..a.len
        invariant a[0..a.len - k] == [old(a)[j + k] for j in 0..a.len - k]
        invariant a[a.len - k..i] == [0 for j in a.len - k..i]
    {
        a[i] := 0
    }
}
""", [("no place down", "a[i] := a[i + k]", "a[i] := a[i]"),
      ("more places than there are", "    requires k <= a.len\n", ""),
      ("nothing of the first loop in the second", "        invariant a[0..a.len - k] == [old(a)[j + k] for j in 0..a.len - k]\n", "")],
        lambda m, a, k: a[k:] + [0] * k),
    "move": ("""\
extern "C" fn move(mut a: []u8, src: []u8)
    requires may_overlap(a, src), a.len == src.len
    ensures a == [src[i] for i in 0..a.len]
    stack(0)
{
    if a.start <= src.start {
        for i in 0..a.len
            invariant a[0..i] == [src[j] for j in 0..i]
            invariant a[i..a.len] == old(a)[i..a.len]
        {
            a[i] := src[i]
        }
    } else {
        for i in 0..a.len
            invariant a[0..a.len - i] == old(a)[0..a.len - i]
            invariant a[a.len - i..a.len] == [src[j] for j in a.len - i..a.len]
        {
            a[a.len - 1 - i] := src[a.len - 1 - i]
        }
    }
}
""", [("each way where the other one is right", "a.start <= src.start", "src.start <= a.start"),
      ("upwards only", "if a.start <= src.start", "if a.len == src.len"),
      ("nothing of the rest in the loop", "            invariant a[i..a.len] == old(a)[i..a.len]\n", "")],
        lambda m, a, src: src),
}
WIDTHS = (8, 16, 32, 64)
WIDEN = """\
extern "C" fn widen(out a: []u32, src: []u8)
    requires a.len == src.len
    ensures a == [src[i] + 256 for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len
        invariant a[0..i] == [src[j] + 256 for j in 0..i]
    {
        a[i] := src[i] + 256
    }
}
"""
# Each way to read an array: (the function that is called, the kind of both arrays, what is read, the line that reads it; and the last one into `a`)
READS = {
    "a byte": ("", "[16]u8", "u64(b[0])", "let x = b[0]"),
    "four bytes": ("", "[16]u8", "b.u32(0)", "let x = b.u32(0)"),
    "an element of four": ("", "[4]u32", "b[0]", "let x = b[0]"),
    "in a called function": ("fn first(c: [16]u8) -> u64\n    ensures result == u64(c[0])\n    stack(0)\n{\n    return c[0]\n}\n", "[16]u8", "u64(b[0])", "let x = first(b)"),
    "words in a called function": ("fn word(c: [4]u32) -> u32\n    ensures result == c[0]\n    stack(0)\n{\n    return c[0]\n}\n", "[4]u32", "b[0]", "let x = word(b)"),
    "a part in a called function": ("fn upto(c: []u8) -> u64\n    requires 1 <= c.len\n    ensures result == u64(c[0])\n    stack(0)\n{\n    return c[0]\n}\n", "[]u8", "u64(b[0])", "let x = upto(b)"),
    "by a copy": ("fn copy16(out c: [16]u8, d: [16]u8)\n    ensures c == [d[i] for i in 0..16]\n    stack(0)\n{\n    unroll i in 0..16 { c[i] := d[i] }\n}\n", "[16]u8", "u64(b[0])",
                  "frame var t: [16]u8\n    copy16(t, b)\n    let x = t[0]"),
    "a vector": ("", "[4]u32", None, "let v = b.u32x4(0)"),
}
TOKEN = re.compile(r"[\w.]+|[^\w\s]|\s+")


def wide(source, bits):
    """The same of elements of so many bits."""
    return re.sub(r"\bu8\b", "u%d" % bits, source)


def run(obj, symbol, arrays, *more):
    """Calls the function with these arrays, [(the bits of an element, the elements)], each with its length, and then with these numbers: what stands in the
    first one then, which is all that it may have changed."""
    so = obj.with_suffix(".so"); subprocess.run(["gcc", "-shared", "-o", str(so), str(obj)], check=True) if not so.exists() else None
    call = getattr(ctypes.CDLL(str(so)), symbol); call.restype = None; args, all_ = [], []
    for bits, a in arrays:
        kind = getattr(ctypes, "c_uint%d" % bits); there = (kind * (len(a) + 32))(*[7] * 16, *a, *[9] * 16)
        all_.append((there, a)); args += [ctypes.byref(there, 2 * bits), ctypes.c_uint64(len(a))]
    call(*args, *map(ctypes.c_uint64, more))
    for k, (there, a) in enumerate(all_): assert list(there[:16]) == [7] * 16 and list(there[-16:]) == [9] * 16 and (k == 0 or list(there[16:-16]) == a)
    return list(all_[0][0][16:-16])


def checked(source, arch):
    with tempfile.TemporaryDirectory(prefix="ode_any_") as td:
        path = Path(td) / "m.ode"; path.write_text(source, encoding="utf-8")
        return ode_tool.run_check(str(path), target=arch, verifier="both")


def changed(r, text):
    """`text` with a number, a name or a whole line of it changed. (No number in it is larger than the verifier in Rust reads in that place.)"""
    lines = text.splitlines(); i = r.randrange(len(lines)); x = r.random()
    if x < 0.1: del lines[i]
    elif x < 0.2: lines.insert(r.randrange(len(lines) + 1), lines[i])
    else:
        t = TOKEN.findall(lines[i]); words = [k for k, w in enumerate(t) if not w.isspace()]; k = r.choice(words or [0])
        if re.fullmatch(r"\d+", t[k]):
            most = 2**63 - 1 if t[0] in ("i", "stack") else 2**64 - 1; there = map(int, re.findall(r"\b\d+\b", lines[r.randrange(len(lines))]))
            t[k] = str(min(most, r.choice([int(t[k]) + 1, max(0, int(t[k]) - 1), 0, 1, 2, most, *there])))
        else: t[k] = r.choice([w for w in TOKEN.findall(lines[r.randrange(len(lines))]) if not w.isspace()] or [t[k]])
        lines[i] = "".join(t)
    return "\n".join(lines) + "\n"


class AnyLength(unittest.TestCase):
    job = TestArrayParts.job

    @classmethod
    def setUpClass(cls): cls.cache = os.environ.pop("ODE_PROOF_CACHE", None); os.environ["ODE_PROOF_CACHE"] = "0"

    @classmethod
    def tearDownClass(cls):
        del os.environ["ODE_PROOF_CACHE"]
        if cls.cache is not None: os.environ["ODE_PROOF_CACHE"] = cls.cache

    def test_each_is_shown_and_does_what_it_says(self):
        r = random.Random(1)
        for name, (source, _, model) in PROGRAMS.items():
            for bits in WIDTHS:
                for arch in ARCHES:
                    with self.subTest(name, bits=bits, arch=arch), tempfile.TemporaryDirectory(prefix="ode_any_") as td:
                        obj, res = pack(td, wide(source, bits), name, arch)
                        self.assertEqual(res["verdict"], "shown", res)
                        if platform.system() != "Linux" or arch != platform.machine(): continue
                        for n in [0, 1, 2, 3, 7, 8, 9, 100] * 4:
                            arrays = [[r.getrandbits(bits) for _ in range(n)] for _ in range(1 + ("src" in source))]
                            more = {"copy_n": [r.randrange(n + 1)], "shift": [r.randrange(n + 1)], "fill": [r.getrandbits(64)]}.get(name, [])
                            self.assertEqual(run(obj, res["symbol"], [(bits, a) for a in arrays], *more), model(2**bits, *arrays, *more), (name, bits, n, more))

    def test_arrays_that_overlap(self):
        """`move`, where the one array begins so many elements after the other."""
        r = random.Random(3)
        for bits in WIDTHS:
            for arch in ARCHES:
                if platform.system() != "Linux" or arch != platform.machine(): continue
                with self.subTest(bits=bits), tempfile.TemporaryDirectory(prefix="ode_any_") as td:
                    obj, res = pack(td, wide(PROGRAMS["move"][0], bits), "move", arch); self.assertEqual(res["verdict"], "shown", res)
                    so = obj.with_suffix(".so"); subprocess.run(["gcc", "-shared", "-o", str(so), str(obj)], check=True)
                    call = getattr(ctypes.CDLL(str(so)), res["symbol"]); call.restype = None
                    for n in (0, 1, 2, 3, 8, 9):
                        for far in range(-n - 1, n + 2):
                            was = [r.getrandbits(bits) for _ in range(40)]; there = (getattr(ctypes, "c_uint%d" % bits) * 40)(*was); at = lambda k: ctypes.byref(there, k * bits // 8)
                            call(at(15), ctypes.c_uint64(n), at(15 + far), ctypes.c_uint64(n))
                            self.assertEqual(list(there), was[:15] + was[15 + far:15 + far + n] + was[15 + n:], (n, far))

    def test_each_way_to_read_an_array_that_another_one_may_overlap(self):
        """The proof was made for arrays that are apart. Each verifier is asked about it where they may have bytes in common: it is right if `b` is read first, and wrong if `a` is written first."""
        for what, (called, kind, value, read) in READS.items():
            for arch in ARCHES:
                for first in (True, False):
                    body = "\n    ".join([read, "a[0] := 7"][::1 if first else -1] + ["a.u32x4(0) := v" if value is None else "return x"])
                    source = called + 'extern "C" fn f(mut a: %s, b: %s)%s\n%s    ensures %s\n%s    stack(64)\n{\n    %s\n}\n' % (
                        kind.replace("[]u8", "[16]u8"), kind, "" if value is None else " -> " + ("u32" if value in ("b[0]", "b.u32(0)") else "u64"), "    requires 1 <= b.len\n" * (kind == "[]u8"),
                        "a == [b[i] for i in 0..4]" if value is None else "a == old(a) with [0: 7], result == " + value, "    needs(avx)\n" * (value is None and arch == "x86_64"), body)
                    with tempfile.TemporaryDirectory(prefix="ode_any_") as td: rows, proof = self.job(td, source, re.findall(r"fn (\w+)", source), arch)
                    for said, want in (("disjoint a b 1", True), ("same_or_disjoint a b", first), ("may_overlap a b", first)):
                        with self.subTest(what, arch=arch, first=first, said=said):
                            self.assertEqual(rows.count("disjoint a b 1"), 1)
                            got = verdicts(arch, [said if r == "disjoint a b 1" else r for r in rows], proof)
                            self.assertEqual([ok for ok, _ in got.values()], [want, want], got)
                            if not want: self.assertTrue(all(re.search("may have bytes in common|not known as one array|is not followed", says) for _, says in got.values()), got)

    def test_where_an_array_begins(self):
        """Code compares it with where another one begins. Nothing else speaks of it."""
        source = 'extern "C" fn f(mut a: [8]u8, b: [8]u8, n: u64) -> u64\n    requires may_overlap(a, b)%s\n    ensures a == old(a), result == 1\n    stack(0)\n{\n    %s\n    return 1\n}\n'
        for arch in ARCHES: self.assertEqual(checked(source % ("", "if b.start < a.start { return 1 }"), arch)["verdict"], "shown")
        for requires, code in (("", "if b.start < n { return 1 }"), ("", "if a.start + 1 < b.start { return 1 }"), ("", "if a.start == b.start { return 1 }"), ("", "let p = a.start"), (", a.start <= b.start", ""),
                               ("", "for i in 0..n\n        invariant a == old(a), a.start <= b.start\n    {\n    }")):
            with self.subTest(requires + code), self.assertRaisesRegex(ode2_type.Ode2TypeErr, "`[ab].start` is where the array begins: code can compare it"): type_check(source % (requires, code))

    def test_arrays_of_two_widths(self):
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory(prefix="ode_any_") as td:
                obj, res = pack(td, WIDEN, "widen", arch)
                self.assertEqual(res["verdict"], "shown", res)
                if platform.system() != "Linux" or arch != platform.machine(): continue
                src = list(range(0, 256, 5)); self.assertEqual(run(obj, res["symbol"], [(32, [1] * len(src)), (8, src)]), [x + 256 for x in src])
        self.assertNotEqual(checked(WIDEN.replace("a[i] := src[i] + 256", "a[i] := src[i]"), "x86_64")["verdict"], "shown")

    def test_what_is_wrong_is_refused(self):
        for name, (source, wrong, _) in PROGRAMS.items():
            for what, a, b in wrong:
                for bits in (8, 32):
                    with self.subTest(name, what=what, bits=bits):
                        self.assertEqual(source.count(a), 1)
                        self.assertNotEqual(checked(wide(source.replace(a, b), bits), "x86_64")["verdict"], "shown")

    def test_the_promises_make_up_all_of_it(self):
        head, body = 'extern "C" fn m(mut a: []u8, n: vartime u64)\n    requires n <= a.len\n    ensures ', "\n    stack(0)\n{\n}\n"
        for ensures in ("a[0..n] == old(a)[0..n]", "a[n..a.len] == old(a)[n..a.len]", "a[0..n] == old(a)[0..n], a[n + 1..a.len] == old(a)[n + 1..a.len]",
                        "a[0..n] == old(a)[0..n], a[0..a.len] == old(a)[0..a.len]"):
            with self.subTest(ensures), self.assertRaises((ode2_type.Ode2TypeErr, ode2_acc.AccErr)): type_check(head + ensures + body)
        self.assertEqual(checked(head + "a[0..n] == old(a)[0..n], a[n..a.len] == old(a)[n..a.len]" + body, "x86_64")["verdict"], "shown")

    def test_a_statement_that_says_too_much_is_refused(self):
        """No source says these. The code of `copy` writes as many elements as `a_len` says to `a`, and only reads `src`."""
        for arch in ARCHES:
            for bits in (8, 32):
                with tempfile.TemporaryDirectory(prefix="ode_any_") as td: rows, proof = self.job(td, wide(PROGRAMS["copy"][0], bits), ["copy"], arch)
                size = "a_len" if bits == 8 else "a_len 4"; end = "(name a_len)" if bits == 8 else "(bin * (num 4) (name a_len))"
                for was, now in (("arg a inout " + size, "arg a bytes " + size),       # it may only read it
                                 ("arg a inout " + size, "arg a inout 8"),             # it has 8 bytes, whatever `a_len` is
                                 ("arg a inout a_len", "arg a inout b_len"),           # its length is given by nobody
                                 ("arg a inout a_len", "arg a inout src"),             # or by an address
                                 ("arg a inout " + size, "arg a inout a_len 2"),       # its elements have another size
                                 ("arg a inout " + size, "arg a inout a_len 3"),       # or one that no element has
                                 ("ask (bin == (name a_len) (name src_len))", "ask (bin <= (name src_len) (name a_len))"),      # `src` may be shorter
                                 ("ensures a (num 0) %s" % end, "ensures a (num 0) (num 18446744073709551615)")):               # more than all of it
                    with self.subTest(now, arch=arch, bits=bits):
                        self.assertEqual("\n".join(rows).count(was), 1)
                        said = verdicts(arch, "\n".join(rows).replace(was, now).splitlines(), proof)
                        self.assertEqual([ok for ok, _ in said.values()], [False, False], said)

    def test_the_two_verifiers_answer_alike(self):
        """Also where no compiler has written what is asked: parts that overlap, that run backwards or that go beyond the end."""
        r, asked = random.Random(2), 0
        for name, (source, _, _) in PROGRAMS.items():
            for arch in ARCHES:
                with tempfile.TemporaryDirectory(prefix="ode_any_") as td: rows, proof = self.job(td, wide(source, r.choice(WIDTHS)), [name], arch)
                statement = "\n".join(rows) + "\n"
                self.assertTrue(all(ok for ok, _ in verdicts(arch, rows, proof).values()))
                for _ in range(int(os.environ.get("ODE_ANY_CHANGES", "40"))):
                    st, pf = statement, proof
                    for _ in range(r.choice([1, 1, 2])):
                        if r.random() < 0.5: st = changed(r, st)
                        else: pf = changed(r, pf)
                    said = verdicts(arch, st.splitlines(), pf); asked += 1
                    self.assertEqual(len({ok for ok, _ in said.values()}), 1, (said, st, pf))
        self.assertGreater(asked, 500)

    def test_calls(self):
        """Stage 3: calls passing a dynamic array (whole or sub-slice) to be written or read, fixed/frame to dynamic, and `f(a, a)` under shared clauses."""
        fill = '''fn fill(out a: []u8, b: u64)
    ensures a == [u8(b) for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len
        invariant a[0..i] == [u8(b) for j in 0..i]
    {
        a[i] := b
    }
}
'''
        inc32 = '''fn inc(mut a: []u32)
    ensures a == [u32(old(a)[i] + 1) for i in 0..a.len]
    stack(0)
{
    for i in 0..a.len
        invariant a[0..i] == [u32(old(a)[j] + 1) for j in 0..i]
        invariant a[i..a.len] == old(a)[i..a.len]
    {
        a[i] := a[i] + 1
    }
}
'''
        xor_to = '''fn xor_to(mut dst: []u8, src: []u8, key: u64)
    requires dst.len == src.len, same_or_disjoint(dst, src)
    ensures dst == [u8(old(src)[i] ^ key) for i in 0..dst.len]
    stack(0)
{
    for i in 0..dst.len
        invariant dst[0..i] == [u8(old(src)[j] ^ key) for j in 0..i]
        invariant dst[i..dst.len] == old(dst)[i..dst.len]
    {
        dst[i] := src[i] ^ key
    }
}
'''
        copy_ov = '''fn copy_ov(mut dst: []u8, src: []u8)
    requires dst.len == src.len, may_overlap(dst, src)
    ensures dst == [old(src)[i] for i in 0..dst.len]
    stack(0)
{
    if dst.start <= src.start {
        for i in 0..dst.len
            invariant dst[0..i] == [old(src)[j] for j in 0..i]
            invariant dst[i..dst.len] == old(dst)[i..dst.len]
        {
            dst[i] := src[i]
        }
    } else {
        for i in 0..dst.len
            invariant dst[0..dst.len - i] == old(dst)[0..dst.len - i]
            invariant dst[dst.len - i..dst.len] == [old(src)[j] for j in dst.len - i..dst.len]
        {
            dst[dst.len - 1 - i] := src[dst.len - 1 - i]
        }
    }
}
'''
        copy_disjoint = '''fn copy_disjoint(out dst: []u8, src: []u8)
    requires dst.len == src.len
    ensures dst == [src[i] for i in 0..dst.len]
    stack(0)
{
    for i in 0..dst.len
        invariant dst[0..i] == [src[j] for j in 0..i]
    {
        dst[i] := src[i]
    }
}
'''
        first_byte = '''fn first_byte(a: []u8) -> u64
    requires a.len > 0
    ensures result == a[0]
    stack(0)
{
    return a[0]
}
'''
        cases = [
            ("wipe", fill + 'extern "C" fn wipe(out a: []u8)\n    ensures a == [0 for i in 0..a.len]\n    stack(64)\n{\n    fill(a, 0)\n}\n',
             8, lambda a: [0] * len(a), lambda n: []),
            ("split_fill", fill + 'extern "C" fn split_fill(out a: []u8, n: vartime u64, x: u64, y: u64)\n    requires 0 < n, n < a.len\n    ensures a[0..n] == [u8(x) for i in 0..n], a[n..a.len] == [u8(y) for i in n..a.len]\n    stack(64)\n{\n    fill(a[0..n], x)\n    fill(a[n..a.len], y)\n}\n',
             8, lambda a, n, x, y: [x & 255] * n + [y & 255] * (len(a) - n), lambda n: [max(1, n // 3), 0x5a, 0xa5] if n >= 2 else None),
            ("inc_tail", inc32 + 'extern "C" fn inc_tail(mut a: []u32, n: vartime u64)\n    requires n < a.len\n    ensures a[0..n] == old(a)[0..n], a[n..a.len] == [u32(old(a)[i] + 1) for i in n..a.len]\n    stack(64)\n{\n    inc(a[n..a.len])\n}\n',
             32, lambda a, n: a[:n] + [(x + 1) & 0xffffffff for x in a[n:]], lambda n: [n // 2] if n >= 1 else None),
            ("xor_self", xor_to + 'extern "C" fn xor_self(mut a: []u8, key: u64)\n    ensures a == [u8(old(a)[i] ^ key) for i in 0..a.len]\n    stack(64)\n{\n    xor_to(a, a, key)\n}\n',
             8, lambda a, k: [(x ^ k) & 255 for x in a], lambda n: [0x3c]),
            ("xor_tail", xor_to + 'extern "C" fn xor_tail(mut a: []u8, n: vartime u64, key: u64)\n    requires n < a.len\n    ensures a[0..n] == old(a)[0..n], a[n..a.len] == [u8(old(a)[i] ^ key) for i in n..a.len]\n    stack(64)\n{\n    xor_to(a[n..a.len], a[n..a.len], key)\n}\n',
             8, lambda a, n, k: a[:n] + [(x ^ k) & 255 for x in a[n:]], lambda n: [n // 2, 0x7e] if n >= 1 else None),
            ("shift_right", copy_ov + 'extern "C" fn shift_right(mut a: []u8)\n    requires a.len >= 2\n    ensures a[0..1] == old(a)[0..1], a[1..a.len] == [old(a)[i - 1] for i in 1..a.len]\n    stack(64)\n{\n    copy_ov(a[1..a.len], a[0..a.len - 1])\n}\n',
             8, lambda a: [a[0]] + a[:-1], lambda n: [] if n >= 2 else None),
            ("copy_halves", copy_disjoint + 'extern "C" fn copy_halves(mut a: []u8, n: vartime u64)\n    requires 0 < n, 2 * n <= a.len\n    ensures a[0..n] == [old(a)[n + i] for i in 0..n], a[n..a.len] == old(a)[n..a.len]\n    stack(64)\n{\n    copy_disjoint(a[0..n], a[n..2 * n])\n}\n',
             8, lambda a, n: a[n:2 * n] + a[n:], lambda n: [n // 2] if n >= 2 else None),
        ]
        r = random.Random(7)
        for name, source, bits, model, mk_more in cases:
            for arch in ARCHES:
                with self.subTest(name, arch=arch), tempfile.TemporaryDirectory(prefix="ode_st3_") as td:
                    obj, res = pack(td, source, name, arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    if platform.system() != "Linux" or arch != platform.machine(): continue
                    for n in (0, 1, 2, 3, 7, 16, 33):
                        more = mk_more(n)
                        if more is None: continue
                        a = [r.getrandbits(bits) for _ in range(n)]
                        self.assertEqual(run(obj, res["symbol"], [(bits, a)], *more), model(a, *more), (name, n, more))
        # Fixed array -> dynamic callee, stack frame -> dynamic callee, and mutable sub-slice -> read-only callee.
        extra = [
            ("clear8", wide(fill, 32) + 'extern "C" fn clear8(out a: [8]u32)\n    ensures a == [0 for i in 0..8]\n    stack(64)\n{\n    fill(a, 0)\n}\n'),
            ("local_fill", fill + 'extern "C" fn local_fill(v: u64) -> u64\n    ensures result == u8(v)\n    stack(128)\n{\n    var buf: [16]u8\n    fill(buf, v)\n    return buf[7]\n}\n'),
            ("peek_slice", first_byte + 'extern "C" fn peek_slice(mut a: []u8, n: vartime u64) -> u64\n    requires n < a.len\n    ensures a == [old(a)[i] for i in 0..a.len], result == old(a)[n]\n    stack(64)\n{\n    return first_byte(a[n..a.len])\n}\n'),
        ]
        for name, source in extra:
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    self.assertEqual(checked(source, arch)["verdict"], "shown")
        # Refusals: overlapping sub-slices under `same_or_disjoint`, overlapping sub-slices without `may_overlap`,
        # and passing a modified mutable array to an `inout` callee.
        bad = [
            ("bad_same_overlap", xor_to + 'extern "C" fn bad_xor(mut a: []u8, key: u64)\n    requires a.len >= 2\n    ensures a[0..1] == old(a)[0..1], a[1..a.len] == [u8(old(a)[i - 1] ^ key) for i in 1..a.len]\n    stack(64)\n{\n    xor_to(a[1..a.len], a[0..a.len - 1], key)\n}\n'),
            ("bad_disjoint_overlap", copy_disjoint + 'extern "C" fn bad_copy(mut a: []u8)\n    requires a.len >= 2\n    ensures a[0..1] == old(a)[0..1], a[1..a.len] == [old(a)[i - 1] for i in 1..a.len]\n    stack(64)\n{\n    copy_disjoint(a[1..a.len], a[0..a.len - 1])\n}\n'),
            ("bad_dirty_inout", inc32 + 'extern "C" fn bad_inc(mut a: []u32)\n    requires a.len >= 1\n    ensures a == [u32(old(a)[i] + 1) for i in 0..a.len]\n    stack(64)\n{\n    a[0] := a[0] + 1\n    inc(a)\n}\n'),
        ]
        for name, source in bad:
            for arch in ARCHES:
                with self.subTest(name, arch=arch):
                    self.assertNotEqual(checked(source, arch)["verdict"], "shown")
        # Random statement/proof mutations on two Stage 3 callers: both verifiers answer alike.
        for name, source in (("inc_tail", cases[2][1]), ("shift_right", cases[5][1])):
            for arch in ARCHES:
                with tempfile.TemporaryDirectory(prefix="ode_st3_") as td:
                    rows, proof = self.job(td, source, re.findall(r"fn (\w+)", source), arch)
                statement = "\n".join(rows) + "\n"
                self.assertTrue(all(ok for ok, _ in verdicts(arch, rows, proof).values()))
                for _ in range(int(os.environ.get("ODE_ANY_CHANGES", "25"))):
                    st, pf = statement, proof
                    if r.random() < 0.5: st = changed(r, st)
                    else: pf = changed(r, pf)
                    said = verdicts(arch, st.splitlines(), pf)
                    self.assertEqual(len({ok for ok, _ in said.values()}), 1, (name, arch, said))


del TestArrayParts          # (its own tests are in its own file)

if __name__ == "__main__":
    unittest.main()
