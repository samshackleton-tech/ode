#!/usr/bin/env python3
"""An array is its bytes, whatever the width of its elements (`paper/PROPOSALS/one-kind-of-array.md`).

So a promise about an array of `u8`, `u16`, `u32` or `u64` is shown in every way in which it can be written, and each
program here is also held against a promise that differs from it in one place, which must not be shown. The verifiers are
asked without the search for a counterexample that comes before them (`ODE_PREFILTER=0`): it is their answer that counts."""
from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in (HERE, ROOT / "proof-core", ROOT / "core", ROOT / "kcheck", ROOT / "arm64", ROOT / "advice"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import ode_audit
import ode_fit
import ode_proof_view
import ode_tool
from test_array_parts import verdicts

ARCHES = ("x86_64", "arm64")
WIDTHS = (8, 16, 32, 64)


def given(name, bits):
    """A number of so many bits as a parameter of an exported function, which takes numbers as `u64`."""
    return f"{name}: u64" if bits == 64 else f"{name}: u64 in 0..{2 ** bits}"


def spelled(b):
    """One promise in six ways, each with its false twin: (what, program, a part of its contract, that part saying something else)."""
    T = f"u{b}"
    defs = (f"spec fn changed(a: [4]{T}) -> [4]{T} {{ a with [1: a[1] ^ 5, 2: a[2] +% 1] }}\n"
            f"spec fn through(a: [4]{T}) -> [4]{T} {{\n    let b = a with [1: a[1] ^ 5]\n    let c = b with [2: b[2] +% 1]\n    c\n}}\n"
            f"spec fn chosen(a: [4]{T}, n: nat) -> [4]{T} {{ if n == 0 {{ changed(a) }} else {{ through(a) }} }}\n")
    ways = {"a list": "[old(a)[0], old(a)[1] ^ 5, old(a)[2] +% 1, old(a)[3]]",
            "with": "old(a) with [1: old(a)[1] ^ 5, 2: old(a)[2] +% 1]",
            "a definition": "changed(old(a))",
            "let": "through(old(a))",
            "if": "chosen(old(a), n)",
            "each element": "[if i == 1 { old(a)[i] ^ 5 } else { if i == 2 { old(a)[i] +% 1 } else { old(a)[i] } } for i in 0..4]"}
    for way, says in ways.items():
        text = (f'{defs}extern "C" fn f(mut a: [4]{T}, n: vartime u64)\n    ensures a == {says}\n    stack(64)\n'
                f"{{\n    let x: {T} = a[1]\n    a[1] := x ^ 5\n    let y: {T} = a[2]\n    a[2] := y +% 1\n}}\n")
        yield f"[4]{T}, {way}", text, "+% 1", "+% 2"


def parts(b):
    """Promises of parts of an array, where a function returns and where one is called."""
    T, x = f"u{b}", f"u{b}(x)"
    defs = f"spec fn low(x: {T}) -> [2]{T} {{ [x, x ^ 1] }}\nspec fn high(x: {T}) -> [2]{T} {{ [x +% 1, 7] }}\n"
    body = "{\n    o[0] := x\n    o[1] := x ^ 1\n    o[2] := x +% 1\n    o[3] := 7\n}\n"
    two = f"fn two(out o: [4]{T}, x: {T})\n    ensures o[0..2] == low(x), o[2..4] == high(x)\n    stack(0)\n{body}"
    head = f'extern "C" fn f(out o: [4]{T}, {given("x", b)})\n'
    call = f"    stack(64)\n{{\n    let v: {T} = {x}\n    two(o, v)\n}}\n"
    yield f"[4]{T}, parts at a call", f"{defs}{two}{head}    ensures o == [{x}, {x} ^ 1, {x} +% 1, 7]\n{call}", "+% 1, 7]\n    stack", "+% 1, 6]\n    stack"
    yield f"[4]{T}, parts at a return", f"{defs}{two}{head}    ensures o[0..2] == low({x}), o[2..4] == high({x})\n{call}", f"high({x})", f"low({x})"
    alike = f"fn alike(out o: [4]{T}, x: {T})\n    ensures o[0..2] == low(x), o[2..4] == low(x)\n    stack(0)\n{body.replace(' +% 1', '').replace('7', 'x ^ 1')}"
    yield f"[4]{T}, two parts alike", f"{defs}{alike}{head}    ensures o[0..2] == low({x}), o[2..4] == low({x})\n{call.replace('two(', 'alike(')}", f"o[2..4] == low({x})", f"o[2..4] == high({x})"


def turns(b):
    """An array changed by three calls, one after another: each writes over the value that the one before it gave."""
    T = f"u{b}"
    text = (f"spec fn turn(a: [4]{T}) -> [4]{T} {{ [a[1], a[2], a[3], a[0] ^ a[1]] }}\n"
            f"spec fn many(a: [4]{T}) -> [4]{T} {{ turn(turn(turn(a))) }}\n"
            f"fn step(mut a: [4]{T})\n    ensures a == turn(old(a))\n    stack(0)\n{{\n    let p: {T} = a[0]\n    let q: {T} = a[1]\n"
            f"    let r: {T} = a[2]\n    let s: {T} = a[3]\n    a[0] := q\n    a[1] := r\n    a[2] := s\n    a[3] := p ^ q\n}}\n"
            f'extern "C" fn f(mut a: [4]{T})\n    ensures a == many(old(a))\n    stack(64)\n{{\n    step(a)\n    step(a)\n    step(a)\n}}\n')
    yield f"[4]{T}, three calls", text, "turn(turn(turn(a)))", "turn(turn(a))"


def bounds(b):
    """A bound on one element: of an array that the caller gives, of one that is written, and one that a called function asks for."""
    if b == 16: return      # (no instruction of the tables reads a `u16`: it is read as two bytes, and no rule says what a bound on both says of each)
    T = f"u{b}"
    text = (f"fn third(a: [4]{T}) -> u64 in 0..9\n    requires a[3] < 9\n    ensures result == u64(a[3])\n    stack(0)\n{{\n    return u64(a[3])\n}}\n"
            f'extern "C" fn f(out o: [2]{T}, a: [4]{T}) -> u64 in 0..9\n    requires a[3] < 9\n    ensures o == [a[3], a[0]], o[0] < 9, result == u64(a[3])\n    stack(64)\n'
            f"{{\n    o[0] := a[3]\n    o[1] := a[0]\n    let r: u64 = third(a)\n    return r\n}}\n")
    yield f"[4]{T}, a bound that the caller sees to", text, "requires a[3] < 9\n    ensures o", "requires a[3] < 10\n    ensures o"
    yield f"[4]{T}, a bound of what is written", text, "o[0] < 9", "o[0] < 8"


def masks():
    """A word cut by a mask with gaps, which is one unknown beside a promise of words and the sum of its pieces beside one of bytes."""
    for mask, other in ((0xDF, 0xDD), (0xFF00FF00, 0xFF00FF01)):
        text = (f'extern "C" fn f(out o: [2]u32, a: [2]u32)\n    ensures o == [a[0] & {mask}, a[1]]\n    stack(0)\n'
                f"{{\n    let c: u32 = a[0] & {mask}\n    o[0] := c\n    o[1] := a[1]\n}}\n")
        yield f"a mask of {mask}", text, f"& {mask}, a[1]]", f"& {other}, a[1]]"


def twice():
    """A cut sum of two 64-bit numbers that is put in two places, and an array far longer than any memory."""
    for y in ("y", "z"):
        s = f"u32((y +% {y}))"
        yield f"a sum of y and {y} in two places", (
            f'extern "C" fn f(y: u64, z: u64, mut a: [3]u32) -> u32\n    ensures result == {s}\n    ensures a == old(a) with [1: {s}, 2: {s}]\n    stack(64)\n'
            f"{{\n    let t: u32 = u32(y +% {y})\n    a[1] := t\n    a[2] := t\n    return t\n}}\n"), f"2: {s}]", "2: u32(y)]"
    yield "an element of 2^32", 'extern "C" fn f(a: [4294967296]u32) -> u32\n    ensures result == a[3]\n    stack(0)\n{\n    return a[3]\n}\n', "== a[3]", "== a[2]"


def sums(b, plus, times):
    """(what, a promise of a sum or a product, a program that gives the number wrapped to an element). With `+` and `*` it may not fit one."""
    T, x, y = f"u{b}", f"u{b}(x)", f"u{b}(y)"
    add, mul = (f"{T}({x} {op} {y})" if b < 32 else f"{x} {op} {y}" for op in ("+%", "*%"))
    args = f"{given('x', b)}, {given('y', b)}"
    fn = f'extern "C" fn f({args}) -> {T}\n'
    out = f'extern "C" fn f(out o: [2]{T}, {args})\n'
    mut = f'extern "C" fn f(mut a: [4]{T})\n    ensures a == g(old(a))\n    stack(0)\n'
    put = f"    stack(0)\n{{\n    o[0] := {add}\n    o[1] := {y}\n}}\n"
    s = "a[1] +% a[2]" if b >= 32 else f"{T}(a[1] +% a[2])"
    yield "a result", f"{fn}    ensures result == {x} {plus} {y}\n    stack(0)\n{{\n    return {add}\n}}\n"
    yield "a result by a definition", f"spec fn g(x: {T}, y: {T}) -> {T} {{ x {plus} y }}\n{fn}    ensures result == g({x}, {y})\n    stack(0)\n{{\n    return {add}\n}}\n"
    yield "a product", f"{fn}    ensures result == {x} {times} {y}\n    stack(0)\n{{\n    return {mul}\n}}\n"
    yield "a list", f"{out}    ensures o == [{x} {plus} {y}, {y}]\n{put}"
    yield "a list as an argument", f"spec fn g(a: [2]{T}) -> [2]{T} {{ a }}\n{out}    ensures o == g([{x} {plus} {y}, {y}])\n{put}"
    yield "each element", (f'extern "C" fn f(out o: [4]{T}, a: [4]{T}, {given("y", b)})\n    ensures o == [a[i] {plus} {y} for i in 0..4]\n    stack(0)\n'
                           f"{{\n    unroll i in 0..4 {{ o[i] := {add.replace(x, 'a[i]')} }}\n}}\n")
    yield "with", f"spec fn g(a: [4]{T}) -> [4]{T} {{ a with [1: a[1] {plus} a[2]] }}\n{mut}{{\n    a[1] := {s}\n}}\n"
    yield "with, and then written over", f"spec fn g(a: [4]{T}) -> [4]{T} {{\n    let c = a with [1: a[1] {plus} a[2]]\n    c with [1: 7]\n}}\n{mut}{{\n    a[1] := 7\n}}\n"
    if b > 8:
        yield "the bytes of a list", (f'extern "C" fn f(out o: [{b // 4}]u8, {args})\n    ensures o == le_bytes({b // 8}, [{x} {plus} {y}, {y}])\n    stack(0)\n'
                                      f"{{\n    let s: {T} = {add}\n    let t: {T} = {y}\n    unroll i in 0..{b // 8} {{\n        o[i] := u8(s >> 8 * i)\n        o[{b // 8} + i] := u8(t >> 8 * i)\n    }}\n}}\n")


def verdict(job):
    text, arch = job
    os.environ.update(ODE_PREFILTER="0", ODE_PROOF_CACHE="0")
    with tempfile.TemporaryDirectory(prefix="ode_arrays_") as d:
        p = Path(d) / "arrays.ode"
        p.write_text(text)
        try:
            return ode_tool.run_check(str(p), fn_names=["f"], target=arch, verifier="both")["verdict"]
        except Exception as e:
            return f"error: {type(e).__name__}: {e}"


def verdict_without_fit(job):
    """The same, where `ode_fit` does not say before a verifier does that a value is too large for its type."""
    with mock.patch.object(ode_fit, "check", lambda *_, **__: None):
        return verdict(job)


def asked(jobs, ask=verdict):
    """[(what, program, target)] -> the verdict of each."""
    with ProcessPoolExecutor(min(16, os.cpu_count() or 4)) as pool:
        return list(pool.map(ask, [(text, arch) for _, text, arch in jobs]))


def told(jobs, answers, good):
    return "\n".join(f"{what}, {arch}: {v[:300]}\n{text}" for (what, text, arch), v in list(zip(jobs, answers)) if not good(v))[:6000]


class TestOneKindOfArray(unittest.TestCase):
    def cases(self):
        yield from (c for b in WIDTHS for form in (spelled, parts, turns, bounds) for c in form(b))
        yield from masks()
        yield from twice()

    def test_01_each_way_to_write_a_promise_is_shown(self):
        jobs = [(what, text, arch) for what, text, _, _ in self.cases() for arch in ARCHES]
        self.assertEqual("", told(jobs, asked(jobs), lambda v: v == "shown"))

    def test_02_and_another_promise_is_not(self):
        jobs = []
        for what, text, part, other in self.cases():
            contract, brace, body = text.rpartition("\n{\n")
            self.assertIn(part, contract, what)
            jobs += [(what, contract.replace(part, other) + brace + body, arch) for arch in ARCHES]
        self.assertEqual("", told(jobs, asked(jobs), lambda v: v != "shown" and not v.startswith("error")))

    def test_03_an_element_that_does_not_fit_has_no_value(self):
        """`x + y` may be more than an element holds, and then nothing is promised that a program could keep. With `+%` in its place, each is shown."""
        for plus, times, good in (("+", "*", lambda v: v != "shown" and not v.startswith("error")), ("+%", "*%", lambda v: v == "shown")):
            jobs = [(f"u{b}, {what}", text, arch) for b in WIDTHS for what, text in sums(b, plus, times) for arch in ARCHES]
            self.assertEqual("", told(jobs, asked(jobs, verdict_without_fit), good))

    def packed(self, folder, text, arch):
        """The statement and the proof of the function `f`, as lines and as text."""
        path, obj = Path(folder) / "f.ode", Path(folder) / "f.o"
        path.write_text(text)
        res = ode_audit.pack_verified(str(path), str(obj), fn_name="f", target=arch, verifier="both")
        self.assertEqual(res["verdict"], "shown", res)
        rows, proof = ode_proof_view.statement_of(obj)
        return list(rows), "\n".join(proof) + "\n"

    def test_04_at_the_verifiers_own_door(self):
        """The readers of a contract refuse an element that does not fit. A verifier may be asked by somebody else, so it refuses it too, with either way of showing the array."""
        for b in WIDTHS:
            for says in ("old(a) with [1: 5]", "[old(a)[0], 5, old(a)[2], old(a)[3]]"):
                text = f'extern "C" fn f(mut a: [4]u{b})\n    ensures a == {says}\n    stack(0)\n{{\n    a[1] := 5\n}}\n'
                with self.subTest(bits=b, says=says), tempfile.TemporaryDirectory(prefix="ode_arrays_") as d:
                    rows, proof = self.packed(d, text, "x86_64")
                    self.assertEqual([ok for ok, _ in verdicts("x86_64", rows, proof).values()], [True, True])
                    at = [i for i, r in enumerate(rows) if "(num 5)" in r]
                    self.assertTrue(at, rows)
                    for more in (2 ** b + 5, 2 ** (b + 1) + 5, 5 - 2 ** b):
                        lines = [r.replace("(num 5)", f"(num {more})") if i in at else r for i, r in enumerate(rows)]
                        for way in ("t words", "t value"):
                            for name, (ok, words) in verdicts("x86_64", lines, re.sub(r"(?m)^t (words|value)$", way, proof)).items():
                                self.assertFalse(ok, (name, more, way))
                                self.assertTrue(words.startswith(("refused", "need ")), (name, words))

    def test_05_an_array_only_to_be_written_is_not_lent_to_be_changed(self):
        """What an `out` array holds at the entry is nobody's promise. A function that takes the array as `mut` speaks of just that."""
        text = ("fn turned(mut a: [2]u64)\n    ensures a == [old(a)[1], old(a)[0]]\n    stack(0)\n{\n    let x = a[0]\n    a[0] := a[1]\n    a[1] := x\n}\n"
                'extern "C" fn f(MODE a: [2]u64)\n    ensures a == [WHAT[1], WHAT[0]]\n    stack(64)\n{\n    turned(a)\n}\n')
        with tempfile.TemporaryDirectory(prefix="ode_arrays_") as d:
            self.assertEqual("no proof found", verdict((text.replace("MODE", "out").replace("WHAT", "a"), "x86_64")))
            for arch in ARCHES:
                rows, proof = self.packed(d, text.replace("MODE", "mut").replace("WHAT", "old(a)"), arch)
                last = max(i for i, r in enumerate(rows) if re.fullmatch(r"arg \S+ inout 16", r))
                rows[last] = rows[last].replace("inout", "out")
                for name, (ok, words) in verdicts(arch, rows, proof).items():
                    self.assertFalse(ok, name)
                    self.assertIn("is given an array to change that this function is given only to write", words, name)

    def test_06_a_definition_is_given_the_array_that_it_takes(self):
        """The elements of a `[N]u32` are not the bytes of a `[N]u8`. A contract or an invariant that gives a definition the one for the other is told so, with the line."""
        text = ("spec fn total(a: [8]u32, i: nat) -> u64\n    decreases i\n{ if i == 0 { 0 } else { total(a, i - 1) +% u64(a[i - 1]) } }\n"
                'extern "C" fn f(a: [8]ELEM) -> u64\n    ensures PROMISE\n    stack(0)\n{\n    var sum: u64 := 0\n    for i in 0..8\n        invariant sum == total(a, i)\n'
                "    {\n        let e: u64 = a[i]\n        sum := sum +% e\n    }\n    return sum\n}\n")
        for arch in ARCHES:
            self.assertEqual("shown", verdict((text.replace("ELEM", "u32").replace("PROMISE", "result == total(a, 8)"), arch)))
        for promise, line in (("result == total(a, 8)", 5), ("result <= 2040", 10)):
            said = verdict((text.replace("ELEM", "u8").replace("PROMISE", promise), "x86_64"))
            self.assertIn(f"line {line}: `total` takes an array of `u32`, and `a` is an array of `u8` (its words are `words(a)`)", said)


if __name__ == "__main__":
    unittest.main()
