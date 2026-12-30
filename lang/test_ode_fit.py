#!/usr/bin/env python3
"""What `ode_fit.py` says of a contract is so.

It is relied on for this: where it has no objection, each value has its declared type, and each recursion ends. All of that rests on the least and the
greatest value that it gives to an expression. So these are held against `meaning.py`, which works an expression out, for random expressions and
arguments. Each of the mistakes that are planted in the tool has to be found by that."""
from pathlib import Path
from fractions import Fraction
from itertools import combinations
import random
import re
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import ode2_parse as P
import ode_canon
import ode_fit
from meaning import Meaning, NoValue, type_of

NUMBERS = (0, 1, 2, 3, 7, 8, 100, 255, 256, 65535, 2 ** 32 - 1, 2 ** 32, 2 ** 64 - 1)
TYPES = ("u8", "u16", "u32", "u64", "nat")
CONTRACT = "\ncontract () -> u64 {\n    ensures result == 0\n    stack(0)\n}\n"


HELPERS = """const C0: u8 = 255

const C1: u32 = 0

const C2: u64 = 10

spec fn f1(a0: u8) -> u8
{
    a0 +% 1
}

spec fn f2(a0: nat) -> []u8
{
    [v0 for v0 in 0..a0 % 9]
}

spec fn f3(a0: []u8) -> nat
{
    a0.len
}

"""
BITS = " + ".join(f"{1 << k} * (a0 / {1 << k} % 2)" for k in range(64))


class Writer:
    """Random definitions, in canonical form: few names and the same parts again and again, so that what is known of one part matters for another."""

    def __init__(self, seed):
        self.r, self.parts, self.wraps, self.lets, self.kinds = random.Random(seed), [], [], 0, None
        self.names = {"a0": self.r.choice(TYPES), "a1": self.r.choice(TYPES), "C0": None, "C1": None, "C2": None}

    def number(self, depth):
        r = self.r
        if self.parts and r.random() < .3: return r.choice(self.parts)
        if depth == 0 or r.random() < .1: return r.choice([*self.names, *self.names, str(r.choice(NUMBERS)), str(r.randrange(10)), "a2.len", "a2[a0 % 4]", "a3.len", "a3[a1]", "f3(a3)"])
        n, k = lambda: self.number(depth - 1), str(r.choice((1, 2, 3, 8, 10, 255, 256)))
        ways = (
            lambda: f"({n()} + {n()})", lambda: f"({n()} - {n()})", lambda: f"({n()} - {n()})", lambda: f"({n()} * {k})", lambda: f"({n()} * {n()})",
            lambda: f"({n()} / {k})", lambda: f"({n()} % {k})", lambda: f"({n()} / {n()})", lambda: f"({n()} % {n()})",
            self.wrap, self.wrap, lambda: f"({n()} & {n()})", lambda: f"({n()} | {n()})",
            lambda: f"({n()} ^ {n()})", lambda: f"({n()} >> {r.randrange(9)})", lambda: f"({n()} << {r.randrange(9)})", lambda: f"({n()} << ({n()} % 9))", lambda: f"(u32({n()}) >>> {r.randrange(33)})",
            lambda: f"{r.choice(('u8', 'u16', 'u32', 'u64', 'bits'))}({n()})", lambda: f"(~{r.choice(('u8', 'u32', 'u64'))}({n()}))",
            lambda: f"u8({n()} % 256 + {k})",
            lambda: f"[{n()}, {n()}][{r.randrange(2)}]", lambda: f"([{n()}, {n()}] with [1: {n()}])[1]",
            lambda: f"[v0 + {n()} for v0 in 0..3][{r.randrange(3)}]", lambda: f"[v0 for v0 in {n()} % 9..{n()} % 9].len", lambda: f"[v0 for v0 in {n()} % 9..{n()} % 9][{n()}]",
            lambda: f"([v0 for v0 in {k}..{n()} % 9].len + {k})", lambda: "(a3[{0}] % 1 + a3.len - {0})".format(self.number(0)), lambda: "({1} / {0} + {0})".format(self.number(0), n()),
            lambda: f"a3[{n()}]", lambda: f"a3[{n()}..{n()}].len", lambda: f"a3[{n()}..{n()}][{n()}]", lambda: f"([{n()}, {n()}] with [{n()}: {n()}])[{n()}]",
            lambda: f"f1({n()})", lambda: f"f1(u8({n()}))", lambda: f"f2({n()})[{n()}]", lambda: f"f2({n()}).len", lambda: f"(~{r.choice(('C0', 'C1', 'C2'))})",
            lambda: f"select({self.truth(depth - 1)}, {n()}, {n()})", lambda: self.either(n, depth), lambda: self.either(n, depth))
        self.kinds = self.kinds or [*r.sample(range(len(ways) - 3), 6), len(ways) - 1, len(ways) - 2]               # (few kinds in one text, so that they meet)
        e = ways[r.choice(self.kinds)]()
        self.parts.append(e)
        return e

    def wrap(self):
        """An operation that wraps, and now and then the same one at another width."""
        if self.wraps and self.r.random() < .5: x, op, y = self.r.choice(self.wraps)
        else: x, op, y = self.number(0), self.r.choice(("+%", "-%", "*%")), self.number(0); self.wraps.append((x, op, y))
        return f"({self.r.choice(('', 'u32', 'u64', 'u32', 'u64'))}({x}) {op} {y})"

    def either(self, n, depth):
        """What is known in one arm is not known in the other, nor behind them."""
        kept = list(self.parts); c = self.truth(depth - 1); a = n(); self.parts = list(kept); b = n(); self.parts = kept
        return f"(if {c} {{ {a} }} else {{ {b} }})"

    def truth(self, depth):
        r, n = self.r, lambda: self.number(max(depth, 0))
        if depth > 0 and r.random() < .5: return r.choice((f"({self.truth(depth - 1)} && {self.truth(depth - 1)})", f"({self.truth(depth - 1)} || {self.truth(depth - 1)})", f"!({self.truth(depth - 1)})"))
        return f"{n()} {r.choice(('<', '<=', '>', '>=', '==', '!='))} {n()}"

    def definition(self, result="nat"):
        r, lets = self.r, ""
        parameters = ", ".join([f"{x}: {t}" for x, t in self.names.items() if t] + [f"a2: [{r.choice((4, 8))}]{r.choice(('u8', 'u32'))}", "a3: []u8"])
        while r.random() < .4:
            t = r.choice(TYPES); lets += f"    let w{self.lets}" + r.choice((" = ", f": {t} = ", f": {t} = {t if t != 'nat' else ''}")) + f"({self.number(2)})\n"
            self.names[f"w{self.lets}"] = None; self.lets += 1
            if r.random() < .5: lets += f"    let q{self.lets}: [2]u8 = [({self.number(1)}) % 256, {r.randrange(256)}]\n"; self.names |= {f"q{self.lets}[0]": None, "({0}[0] + {0}[1] - ({0}[0] +% {0}[1]))".format(f"q{self.lets}"): None}
        return f"{HELPERS}spec fn f0({parameters}) -> {result}\n{{\n{lets}    {self.number(3)}\n}}\n"


def argument(r, m, t):
    if isinstance(t, tuple): return t, [argument(r, m, t[1])[1] for _ in range(r.randrange(9) if t[2] is None else m.number(t[2], {}))]
    top = 2 ** t - 1 if isinstance(t, int) else 2 ** 66
    return t, min(top, r.choice((*NUMBERS, r.randrange(10), r.randrange(300), r.randrange(top + 1), top, top - 1)))


def disagreement(tool, seeds, tries=24):
    """An expression and arguments for which it has a value that `tool` says it cannot have. And how many expressions had one that it can."""
    right = 0
    for seed in seeds:
        text = Writer(seed).definition() + CONTRACT
        consts, defs, _ = ode_canon._parse_acc_ast(text)
        d = defs["f0"]; reader, rows = tool.Reader(consts, defs), []; reader.here = d
        env = {p.name: reader.any(p.ty, p.name, rows) for p in d.params}
        try: low, high = tool.bounds(reader.value(d.body, env, rows)[2], rows)
        except tool.Unfit: continue
        m, r = Meaning(text), random.Random(seed)
        for _ in range(tries):
            given = {p.name: argument(r, m, type_of(p.ty)) for p in d.params}
            try: v = m.value(d.body, given)[1]
            except NoValue: continue
            if low is not None and v < low or high is not None and v > high: return (seed, text, given, v, (low, high)), right
            right += 1
    return None, right


def broken(tool, seeds, tries=12):
    """A definition that `tool` lets pass, and arguments for which something in it is not of its declared type. And how many values were worked out."""
    right = 0
    for seed in seeds:
        text = Writer(seed).definition(TYPES[seed % 5])
        if objection(text, tool=tool) is not None: continue
        m, r = Meaning(text + CONTRACT), random.Random(seed); d = m.defs["f0"]
        for _ in range(tries):
            given = [argument(r, m, type_of(p.ty)) for p in d.params]
            try: m.call("f0", given); right += 1
            except NoValue as x:
                if "is not a value of its type" in str(x) or "elements and not" in str(x): return (seed, text, given, str(x)), right
    return None, right


def endless(tool, seeds):
    """A recursion that `tool` says ends, and arguments for which it takes more calls than its measure. And how many it lets pass."""
    right = 0
    for seed in seeds:
        r = random.Random(seed); some = lambda: r.choice(("a0", "a1", "a0", "a1", "a0 + a1", "2 * a0", "a1 - a0", "a0 - a1", "a0 / 2", str(r.randrange(9))))
        step = lambda x: r.choice((x, x, f"{x} - {r.randrange(1, 4)}", f"{x} + {r.randrange(1, 4)}", f"{x} / {r.randrange(1, 4)}", some()))
        measure, truth = some(), f"{some()} {r.choice(('<', '<=', '>', '>=', '==', '!='))} {some()}"
        text = f"spec fn f0(a0: nat, a1: nat) -> nat\n    decreases {measure}\n{{\n    if {truth} {{ 0 }} else {{ 1 + f0({step('a0')}, {step('a1')}) }}\n}}\n"
        if objection(text, tool=tool) is not None: continue
        right += 1; m = Meaning(text + CONTRACT); d = m.defs["f0"]
        for _ in range(12):
            given = [("nat", r.choice((*range(9), 40))) for _ in d.params]
            env = dict(zip(("a0", "a1"), given)); calls = 0
            try:
                most = m.value(d.decreases, env)[1]
                while not m.value(d.body.tail_expr.cond, env)[1]:
                    env = dict(zip(("a0", "a1"), [m.value(a, env) for a in d.body.tail_expr.else_blk.tail_expr.rhs.args])); calls += 1
                    if calls > most: return (seed, text, given), right
            except NoValue: pass
    return None, right


def uncalled(tool, seeds):
    """A contract for which `tool` found a call, and that call does not meet a `requires`. And how many calls it found."""
    right = 0
    for seed in seeds:
        r = random.Random(seed); number = lambda: str(r.choice((0, 1, 2, 5, 8, 255, 256, 2 ** 32, r.randrange(20))))
        sum_ = lambda: r.choice((lambda: r.choice(("a0", "a1", "a2.len")), lambda: f"{r.randrange(1, 4)} * {r.choice(('a0', 'a1'))}", lambda: "a0 + a1", lambda: f"a2[{r.randrange(6)}]", lambda: f"a2.u16({r.randrange(5)})",
                                 lambda: f"a2.u32({r.randrange(5)})", lambda: f"a3[{r.randrange(3)}]", lambda: f"a3.u16({r.randrange(4)})", number))()
        asks = [f"{sum_()} {r.choice(('<', '<=', '>', '>=', '==', '==', '!='))} {r.choice((sum_, number))()}" for _ in range(r.randrange(1, 5))]
        text = "contract (a0: u64, a1: u64 in 0..256, a2: []u8, a3: [2]u32) -> u64 {\n" + "".join(f"    requires {a}\n" for a in asks) + "    ensures result == 0\n    stack(0)\n}\n"
        consts, defs, contracts = ode_canon._parse_acc_ast(text)
        try: numbers, held = tool.Reader(consts, defs).contract(next(iter(contracts.values())), ())
        except tool.Unfit: continue
        if numbers["a2.len"] > 1000: continue            # (that is not written out here)
        right += 1; at = lambda a, n: bytes(held.get((a, k), 0) for k in range(n))
        a2, a3 = at("a2", numbers["a2.len"]), at("a3", 8)
        env = {"a0": (64, numbers["a0"]), "a1": (8, numbers["a1"]), "a2": (("array", 8, None), list(a2)), "a3": (("array", 32, None), [int.from_bytes(a3[k:k + 4], "little") for k in (0, 4)])}
        for a in asks:
            for name, b in (("a2", a2), ("a3", a3)):            # (what a view reads, written as a number)
                a = re.sub(rf"{name}\.u(\d+)\((\d+)\)", lambda v: str(int.from_bytes(b[int(v[2]):int(v[2]) + int(v[1]) // 8], "little")) if int(v[2]) + int(v[1]) // 8 <= len(b) else "a2[99]", a)
            try: ok = Meaning(text).value(P.parse_ode2_expr(a), env)[1]
            except NoValue: ok = False
            if not ok: return (seed, text, numbers, held, a), right
    return None, right


def objection(definitions, contract=CONTRACT, tool=ode_fit):
    """What the tool has against a text, or None."""
    consts, defs, contracts = ode_canon._parse_acc_ast(definitions + contract)
    try:
        reader = tool.Reader(consts, defs)
        for d in defs.values(): reader.definition(d)
        reader.contract(next(iter(contracts.values())), ())
    except tool.Unfit as x: return str(x)


# Changes of the tool, each of which makes it accept something false, by what finds it.
PLANTED = {disagreement: (
    (": {bits(w)})", ")"),                                                                     # a wrap at 32 bits is one at 64
    ("(1 << max(b, d).bit_length()) - 1", "max(b, d)"),                                        # `1 | 2` is at most 2
    ('if op == "-":\n            d = plus(x, y, -1)', 'if op == "-":\n            d = plus(y, x, -1)'),
    ("(yes + yes2, []) if c.op == \"&&\"", "(yes + yes2, no + no2) if c.op == \"&&\""),         # not both, so neither
    ("else ([], no + no2)", "else (yes + yes2, no + no2)"),                                    # one of them, so both
    ("other = [less] if low == 0", "other = [less] if low is not None"),                       # not equal, so less
    ("plus(number(c - 1), r, -1)", "plus(number(c - 2), r, -1)"),                              # a remainder is never `c - 1`
    ("c = d = 1 << c", "c = d = c"),                                                           # a shift is by as many places, not by that factor
    ("high >> w == 0", "high >> w <= 1"),                                                      # u8(300) is 300
    ("hull([bounds(x[2], yes), bounds(y[2], no)])", "bounds(x[2], yes)"),                      # an `if` is its first arm
    ("between = hull([between, one])", "pass"),                                 # a new element is like the old ones
    ("(0, None if high is None else high.bit_length())", "(0, 63)"),
    ("i = min((i for i in", "i = max((i for i in"),                                            # more of a row than there is
    ("None if left[m] else goal", "goal"),                                                     # a goal that is no sum of rows
    ("if fewest is None or fewest < 0: n", "if False: n"),                                     # from 5 up to 3 there are -2 numbers
    ("number(1), -1), rows)\n            if between", "number(2), -1), rows)\n            if between"),       # the last element is not there
    ("self.holds(plus(high, low, -1), rows)", "self.holds(plus(high, plus(low, number(1)), -1), rows)"),    # no slice is empty
    ("self.holds(plus(y, number(1), -1), rows)", "self.holds(plus(y, number(2), -1), rows)"),  # nothing is divided by 1
    ("return (\"array\", t[1], name, between, length)", "return v"),                           # an array that is given a type keeps its own
), broken: (
    ("return (\"number\", t, v[2])", "return v"),                                              # a constant has no width
    ("self.fits(v, p.ty, rows, f\"`{p.name}` of `{f}`\")", "pass"),                            # arguments are not looked at
), endless: (
    ("if any((bounds(x, rows)[0] or 0) < 1 for x in", "if any((bounds(x, rows)[0] or 0) < 0 for x in"),     # the measure may stay as it is
    ("for x in (now, plus(now, then, -1))", "for x in (plus(now, then, -1),)"),                # and be below zero
), uncalled: (
    ("if held.setdefault((array, first + k), b) != b: return None", "held.setdefault((array, first + k), b)"),                # two reads of one byte differ
    ("i.get(\"\", 0) * bits(t) // 8", "i.get(\"\", 0)"),                                       # an element is one byte
    ("all(compare(row, op, call)", "all(op == \"!=\" or compare(row, op, call)"),
    ("plus(i, number(w // 8)), -1), rows)", "i, -1), rows)"),                                  # a view past the end
)}


class TestFit(unittest.TestCase):
    def test_01_by_hand(self):
        for text, why in (
            ("spec fn f0() -> u8\n{\n    300\n}\n", "the result can be 300, and `u8` ends at 255"),
            ("spec fn f0(a0: u8, a1: u8) -> u8\n{\n    a0 + a1\n}\n", "the result can be 510, and `u8` ends at 255"),
            ("spec fn f0(a0: u8, a1: u8) -> u8\n{\n    a0 +% a1\n}\n", None),
            ("spec fn f0(a0: u8, a1: u8) -> u8\n{\n    if a0 + a1 < 256 { a0 + a1 } else { 0 }\n}\n", None),
            ("spec fn f0(a0: nat) -> u8\n{\n    if a0 < 256 { a0 } else { 0 }\n}\n", None),
            ("spec fn f0(a0: nat) -> u8\n{\n    if a0 <= 256 { a0 } else { 0 }\n}\n", "the result can be 256, and `u8` ends at 255"),
            ("spec fn f0(a0: nat) -> [2]u8\n{\n    [a0 % 256, a0 / 256]\n}\n", "an element of the result can be any number, and `u8` ends at 255"),
            ("spec fn f0() -> [3]u8\n{\n    [1, 2]\n}\n", "the result is not seen to have 3 elements"),
            ("spec fn f0(a0: []u8) -> [4]u8\n{\n    a0[2..6]\n}\n", None),
            ("spec fn f0(a0: []u8) -> [4]u8\n{\n    a0\n}\n", "the result is not seen to have 4 elements"),
            # bytes of wider elements are written out
            ("spec fn f0(a0: [2]u32) -> [8]u8\n{\n    a0\n}\n", "an element of the result can be 4294967295, and `u8` ends at 255 (the bytes of these elements are `le_bytes(4, ...)`)"),
            ("spec fn f0(a0: [2]u32) -> [8]u8\n{\n    le_bytes(4, a0)\n}\n", None),
            # what a definition is given
            ("spec fn f0(a0: u8) -> nat\n{\n    a0\n}\n\nspec fn f1() -> nat\n{\n    f0(300)\n}\n", "`a0` of `f0` can be 300, and `u8` ends at 255"),
            ("spec fn f0() -> nat\n{\n    let v0: u8 = 256\n    v0\n}\n", "`v0` can be 256, and `u8` ends at 255"),
            # one name for two widths: 2^64 - 1 and 2^32 - 1 are not equal
            ("spec fn f0() -> u8\n{\n    let v0: u32 = 0\n    let v1: u64 = 0\n    (v1 -% 1) - (v0 -% 1)\n}\n", "the result can be 18446744073709551615, and `u8` ends at 255"),
            # recursions
            ("spec fn f0(a0: nat) -> nat\n    decreases a0\n{\n    if a0 == 0 { 0 } else { f0(a0 - 1) }\n}\n", None),
            ("spec fn f0(a0: nat) -> nat\n    decreases a0\n{\n    if a0 == 0 { 0 } else { f0(a0 / 2) }\n}\n", None),
            ("spec fn f0(a0: nat) -> nat\n    decreases a0\n{\n    if a0 >= 10 { 5 } else { f0(a0 + 1) }\n}\n", "`decreases a0` is not seen to fall where it calls itself"),
            ("spec fn f0(a0: nat) -> nat\n    decreases a0\n{\n    f0(a0 - 1)\n}\n", None),            # (0 - 1 has no value)
            ("spec fn f0(a0: []u8, a1: nat) -> bool\n    decreases a0.len - a1\n{\n    if a1 >= a0.len { true } else { f0(a0, a1 + 1) }\n}\n", None),
            ("spec fn f0(a0: []u8, a1: nat) -> bool\n    decreases a0.len - a1\n{\n    if a1 == a0.len { true } else { f0(a0, a1 + 1) }\n}\n",
             "`decreases a0.len - a1` is not seen to fall where it calls itself"),
            ("spec fn f0(a0: nat) -> nat\n    decreases a0\n{\n    if a0 == 0 { 0 } else { f1(a0) }\n}\n\nspec fn f1(a0: nat) -> nat\n    decreases a0\n{\n    f0(a0)\n}\n",
             "it and `f1` call each other"),
            # many names meet
            ("spec fn f0(a0: u64) -> u64\n{\n    if " + BITS + " == 0 { 0 } else { " + BITS + " }\n}\n", None),
            ("spec fn f0(a0: nat) -> nat\n{\n    if a0 == 0 { 0 } else { f0(a0 - 1) }\n}\n", "it calls itself, and has no `decreases`"),
            ("spec fn f0(a0: []u8, a1: nat) -> nat\n    decreases a0.len - a1\n{\n    if a0[a1] == 0 { a1 } else { f0(a0, a1 + 1) }\n}\n", None),     # (past the end is no value)
            ("spec fn f0(a0: nat) -> nat\n    decreases f1(a0)\n{\n    if a0 == 0 { 0 } else { f0(a0 - 1) }\n}\n\nspec fn f1(a0: nat) -> nat\n{\n    f0(a0)\n}\n", "it and `f1` call each other"),
            # a type gives the width, and an array has fewer than 2^63 elements
            ("const C0: u32 = 0\n\nspec fn f0() -> u8\n{\n    18446744073709551615 - ~C0\n}\n", "the result can be 18446744069414584320, and `u8` ends at 255"),
            ("const C0: u8 = 255\n\nspec fn f0() -> u8\n{\n    256 - (C0 +% 1)\n}\n", "the result can be 256, and `u8` ends at 255"),
            ("spec fn f0() -> u8\n{\n    let v0: [2]u8 = [255, 1]\n    256 - (v0[0] +% v0[1])\n}\n", "the result can be 256, and `u8` ends at 255"),
            ("spec fn f0(a0: nat) -> []u8\n{\n    [0 for v0 in 0..a0]\n}\n", "the result can have any number of elements, and an array has fewer than 2^63"),
            ("spec fn f0(a0: u32) -> []u8\n{\n    [0 for v0 in 0..a0]\n}\n", None),
            ("spec fn f0(a0: nat, a1: u64) -> nat\n{\n    le_bytes(a0, [a1]).len\n}\n", "`le_bytes` writes 1, 2, 4 or 8 bytes for each element"),
        ):
            with self.subTest(text):
                said = objection(text)
                self.assertEqual(said if why is None else (said or "").split(": ", 1)[-1], why)

    def test_01_numbers_truth_values_and_arrays_do_not_mix(self):
        """Each of these had an ID once, or stopped the tool with a fault of its own, and no code could be shown to keep it, or not the code that was meant."""
        said = lambda text: ode_canon.canonicalize(text)["canonical"]
        contract = lambda given, back, clause: f"contract ({given}) -> {back} {{ {clause} stack(0) }}"
        for text, why in (
            (contract("x: u64", "u64", "ensures 0 < result < 10"), "comparisons do not chain"),
            (contract("x: u64", "u64", "ensures (0 < result) < 10"), "`<` does not compare what is true or false"),
            (contract("x: u64", "u64", "ensures result == if (x < 3) == x { 1 } else { 0 }"), "`x < 3` is true or false, and `x` is a number"),
            (contract("x: u64", "u64", "ensures result == (x < 3) + 1"), "`x < 3` is true or false, where a number is needed"),
            (contract("x: u64", "u64", "ensures result == (x < 3)"), "`result` is a number, and `x < 3` is true or false"),
            (contract("x: u64", "bool", "ensures result == x"), "`result` is true or false, and `x` is a number"),
            (contract("x: u64", "u64", "ensures result == if x { 1 } else { 0 }"), "`x` is a number, where true or false is needed"),
            (contract("y: u64", "u64", "ensures result == if y == 1 { 1 } else { false }"), "one arm of an `if` is a number, and the other is true or false"),
            (contract("x: u64, y: u64", "bool", "ensures result == (x && y == 1)"), "`x` is a number, where true or false is needed"),
            (contract("a: [2]u8, b: [2]u8", "bool", "ensures result == (a == b)"), "`==` does not compare what is an array"),
            (contract("a: [2]u8", "u8", "ensures result == [true, a[0]][1]"), "`true` is true or false, and `a[0]` is a number"),
            (contract("a: [2]u8", "u8", "ensures result == (a with [a: 3])[0]"), "`a` is an array, where a number is needed"),
            (contract("x: u64", "u64", "ensures result == -x"), "no numbers below zero"),
            (contract("x: u64, y: u64 in 0..8", "u64", "ensures result == x >> y"), "`x >> y` shifts by what is no constant from 0 to 64"),
            ("executable { ensures stdout == [true] stack(0) }", "`stdout` is an array, and `[true]` is an array of truth values"),
            ("contract (out o: [2]u64, x: [16]u8) { ensures o == x stack(0) }", "`o` never has as many elements as `x`"),
            (contract("q: [2]u64", "u64", "ensures result == q.u64(0)"), "`q.u64(0)` reads an array of bytes, and `q` is none"),
            (contract("a: [2]u8", "u8", "ensures result == old(a)[0]"), "`old(a)`: `old` is of the name of a `mut` array, in an `ensures`"),
            ("contract (mut a: [2]u8) { ensures a == [old(a[0]), 1] stack(0) }", "`old(a[0])`: `old` is of the name of a `mut` array, in an `ensures`"),
            ("contract (mut a: [2]u8) { requires old(a)[0] < 5 ensures a == [1, 1] stack(0) }", "`old(a)`: `old` is of the name of a `mut` array, in an `ensures`"),
            (contract("x: u64", "vartime u64", "ensures result == x"), "the result is marked `vartime`, and it depends on `x`, which is kept out of the trace"),
        ):
            with self.subTest(text): self.assertRaisesRegex(ValueError, re.escape(why), said, text)
        for text, form in (
            (contract("x: u64, y: u64", "bool", "ensures result == ((x == 3) == (y == 1))"), "result == ((a0 == 3) == (a1 == 1))"),
            (contract("a: [2]u8, b: [2]u8", "bool", "ensures result == [true, a[0] == b[1]][1]"), "result == [true, a0[0] == a1[1]][1]"),
            (contract("x: vartime u64", "vartime u64", "ensures result == x"), "result == a0"),
            (contract("x: u64", "vartime u64", "reveal x ensures result == x"), "result == a0"),
            ("contract (out o: [2]u8, a: [4]u8) { ensures o == a[..2] stack(0) }", "a0 == a1[0..2]"),
            ("contract (out o: [2]u8, a: [4]u8) { ensures o == a[2..] stack(0) }", "a0 == a1[2..a1.len]"),
        ):
            with self.subTest(text): self.assertIn(f"ensures {form}\n", said(text)); self.assertEqual(said(said(text)), said(text))

    def test_02_some_call_meets_the_requires(self):
        contract = lambda *clauses: "\ncontract (a0: u64, a1: u64, a2: []u8) -> u64 {\n" + "".join(f"    requires {c}\n" for c in clauses) + "    ensures result == 0\n    stack(0)\n}\n"
        for clauses, ok in ((("a0 > 10", "a0 < 5"), False), (("a0 > 10", "a0 < 12"), True), (("2 * a0 == a1", "a1 >= 1"), True), (("2 * a0 == 5",), False),
                            (("a0 + a1 <= a2.len", "a2.len <= 7", "a0 >= 4", "a1 >= 4"), False), (("a0 + a1 <= a2.len", "a2.len <= 8", "a0 >= 4", "a1 >= 4"), True),
                            (("a2.len == 0", "a2.u64(0) == 0"), False), (("a2.u64(0) == 0", "a2.u32(0) == 1"), False), (("a2.u64(0) == 1", "a2.u32(0) == 1"), True), (("a2[3] < 10",), True),
                            (("a2.len <= 3", "a2[3] < 10"), False), (("a0 != 0", "a0 != a1"), True), (("a0 != a0",), False), (("aligned(a2, 64)", "a2.len >= 9"), True), (("disjoint(a2, a2, 1)", "a2.len >= 9"), False),
                            (("a2.len >= 9223372036854775807",), False), (("a0 >= 18446744073709551615",), True), (("a0 >= 18446744073709551615", "a1 > a0"), False)):
            with self.subTest(clauses): self.assertEqual(objection("", contract(*clauses)) is None, ok)

    def test_03_what_it_says_is_so(self):
        for find, seeds, least in ((disagreement, 4000, 20000), (broken, 4000, 5000), (endless, 6000, 600), (uncalled, 4000, 1000)):
            with self.subTest(find.__name__):
                wrong, right = find(ode_fit, range(seeds))
                self.assertIsNone(wrong)
                self.assertGreater(right, least)

    def test_04_the_least_value_is_at_a_corner(self):
        """Where the rows leave something, a sum has its least value at a point where as many of them are zero as there are names: all these are tried."""
        r, seen = random.Random(4), {True: 0, False: 0}
        def solved(rows, names):                        # the one point where all of these are zero, or None
            a = [[Fraction(row.get(x, 0)) for x in names] + [Fraction(-row.get("", 0))] for row in rows]
            for k in range(len(names)):
                if (i := next((i for i in range(k, len(a)) if a[i][k]), None)) is None: return None
                a[k], a[i] = a[i], a[k]; a[k] = [v / a[k][k] for v in a[k]]
                a = [line if i == k else [v - line[k] * w for v, w in zip(line, a[k])] for i, line in enumerate(a)]
            return {**{x: line[-1] for x, line in zip(names, a)}, "": 1}
        for _ in range(3000):
            names = "xyz"[:r.choice((1, 2, 3))]
            rows = [{x: 1} for x in names] + [{x: -1, "": r.randrange(12)} for x in names] + [{**{x: r.randrange(-4, 5) for x in names}, "": r.randrange(-9, 12)} for _ in range(r.randrange(5))]
            goal = {**{x: r.randrange(-5, 6) for x in names}, "": r.randrange(-5, 6)}
            at = lambda row, p: sum(c * p[x] for x, c in row.items())
            corners = [p for some in combinations(rows, len(names)) if (p := solved(some, names)) and all(at(row, p) >= 0 for row in rows)]
            self.assertEqual(ode_fit.least(goal, rows), min(at(goal, p) for p in corners) if corners else ode_fit.NOWHERE, (goal, rows))
            seen[bool(corners)] += 1
        self.assertGreater(min(seen.values()), 300)

    def test_05_planted_mistakes_are_found(self):
        source = (HERE / "ode_fit.py").read_text(encoding="utf-8")
        for find, old, new in ((find, *change) for find, changes in PLANTED.items() for change in changes):
            with self.subTest(old):
                self.assertEqual(source.count(old), 1)
                tool = type(sys)("planted"); exec(compile(source.replace(old, new), "planted", "exec"), tool.__dict__)
                self.assertIsNotNone(find(tool, range(6000))[0])


if __name__ == "__main__":
    unittest.main()
