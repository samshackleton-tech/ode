#!/usr/bin/env python3
"""A contract means what its text says.

Three programs translate contracts into the statement that is verified: `ode2_acc.py` for the prover, `AccordRead.lean`
and `accord_read.rs` (with what reads a function's contract, and a program's) for the two verifiers. A mistake there is the worst kind, because the proof then
goes through, about something else than the text says. So all three are held against `meaning.py`, which has only the
parser in common with the first of them and nothing with the others: by hand, on random contracts, on the contracts of
this repository, and with pairs of programs, one right and one wrong."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in (HERE, ROOT / "proof-core", ROOT / "core", ROOT / "kcheck", ROOT / "arm64", ROOT / "advice"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import meaning
from meaning import BOOL, NoValue, little, type_of
import ode
import ode2_acc
import ode2_parse as P
import ode2_type
import ode_canon
import ode_fit
import ode_tool
import odec
from refute_conc import _parse_arg_kind, _to_int

VERIFIERS = {"lean": ROOT / "proof-core" / ".lake" / "build" / "bin" / "accord-verify-lean",
             "rust": ROOT / "proof-core" / "verify2-rs" / "target" / "release" / "accord-verify-rust"}
NO_VALUE = (ode.Err, RecursionError, TypeError, KeyError, ValueError, OverflowError, AttributeError)

# What an expression is worth for x: u8 = 200, y: u8 = 100 and a: [2]u16 = [513, 7]; None where it has no value.
BY_HAND = (
    ("x + y", 300), ("x +% y", 44), ("u8(x + y)", 44), ("u64(x +% y)", 44), ("(x +% y) >> 1", 22), ("x -% y", 100), ("y -% x", 156),
    ("x * y", 20000), ("x *% y", 32), ("~x", 55), ("u64(~x)", 55), ("~u64(x)", 2**64 - 201), ("x << 4", 3200), ("x +% u16(y)", 300),
    ("x +% 100", 44), ("1 -% 2", 2**64 - 1), ("u32(y) >>> 4", 0x40000006), ("u32(y) >>> 32", 100),
    ("u64(y) >>> 4", (4 << 60) | 6), ("u64(y) >>> 64", 100), ("u64(y) >>> 65", None), ("x >>> 4", None), ("a[1]", 7), ("a.len", 2), ("[a[1], a[0]][1]", 513),
    ("le_bytes(2, a)[1]", 2), ("le_bytes(2, a).len", 4), ("bytes_of([u32(x)])[0]", 200), ("(a with [1: 9])[1]", 9), ("a[1..2][0]", 7),
    ("if x +% y < x { 1 } else { 2 }", 1), ("y - x", None), ("x / (y - 100)", None), ("a[2]", None),
    ("u64(if x < y { u32(u64(x)) } else { u64(y) << 32 })", 100 << 32), ("(if x > y { u32(4294967295) } else { u64(y) }) +% 1", 2 ** 32),
    ("(if x > y { u32(4294967295) } else { u64(y) }) +% 1", 2 ** 32), ("(if x > y { [u32(x)] } else { [u64(y)] })[0] +% 18446744073709551615", 199),
    ("le_bytes(2, a).u16(1)", 1794), ("le_bytes(2, a).u32(0)", 459265), ("le_bytes(2, a)[1..4].u16(y - 99)", 7), ("le_bytes(2, a).u16(3)", None),
    ("le_bytes(2, a).u16(0) +% 65535", 512),
    # An array in an array is what it is anywhere else.
    ("[a, a][1][0]", 513), ("[a, a][1][1]", 7), ("[a, [9, 8]][0][0]", 513), ("[a, [9, 8]][1][1]", 8), ("[[9, 8], a][1].len", 2), ("[[9, 8], [6, 5]][1][0]", 6),
    ("[a for i in 0..2][1][1]", 7), ("[[a[i], 3] for i in 0..2][0][0]", 513), ("[a, a][1..2][0][0]", 513), ("[a, a][0][1..2][0]", 7), ("[le_bytes(2, a), [1, 2, 3, 4]][0][1]", 2),
    ("(if x > y { [a] } else { [[1, 2]] })[0][0]", 513), ("(if x < y { [a] } else { [[1, 2]] })[0][1]", 2), ("([a, a] with [1: [5, 6]])[1][1]", 6), ("([a, a] with [1: [5, 6]])[0][0]", 513),
    ("[a, [9, 8]][0].len", 2), ("le_bytes(2, [[9, 8], a][1])[1]", 2), ("[[a, a], [a, [9, 8]]][1][1][1]", 8))

# Such an array has a meaning, but not every reader knows it: they say so, and never read another. (Its elements written out, `[a[0], a[1]]`, all read.)
NOT_READ = ("bytes_of(a)[4]", "words(a).len", "le_bytes(4, a)[4]")

# How a number of `w` bits may be written, and how often. {A} is another number of that width and {X} one that is the same at both
# places, {B} has any width, {C} is true or false, {K} a small literal, {S} a shift below the width, {N} what has a width of its own.
NUMBER = ((6, "({A} +% {A})"), (4, "({A} -% {A})"), (4, "({A} *% {A})"), (3, "(~{N})"), (6, "({A} >> {S})"), (6, "u{w}({B})"),
          (2, "({A} & {A})"), (2, "({A} | {A})"), (2, "({A} ^ {A})"), (1, "({X} - {X} % 7)"), (1, "({A} / 3)"), (1, "({A} % 100)"),
          (1, "u{w}({A} + {A})"), (1, "u{w}({A} * {A})"), (1, "u{w}({A} << {S})"), (3, "(if {C} {{ {A} }} else {{ {A} }})"),
          (2, "u{w}(({A} + {A}) >> {S})"), (1, "u{w}(({A} * {A}) >> {S})"), (1, "u{w}(({A} << {S}) / 3)"), (1, "u{w}(({A} + {K}) % 7)"),
          (1, "u{w}((u64({u64}) + {K}) >> {S})"), (2, "u{w}(if {C} {{ {B} }} else {{ {B} }})"),
          (2, "u{w}((if {C} {{ {B} }} else {{ {B} }}) +% {B})"), (1, "u{w}((if {C} {{ {B} }} else {{ {B} }}) *% {B})"),
          (1, "u{w}(if {C} {{ u32({u64}) }} else {{ {u64} }})"),
          (1, "u{w}((if {C} {{ [{u32}, {u32}] }} else {{ [{u64}, {u64}] }})[1] +% {B})"),
          (1, "[[{A}, {A}], [{A}, {A}]][1][0]"), (2, "{V}"))
WORD = ((4, "({A} >>> {S})"), (1, "u32(u64({u64}))"), (1, "u32((u64({u64}) + {K}) >> 32)"), (1, "u32({u64})"), (1, "u32(({u64} + {K}) >> 32)"),
        (1, "words(bytes_of([{A}, {A}]))[1]"))

# How what is true or false may be written.
TRUTH = ((9, "{A} {op} {A}"), (2, "!({C})"), (2, "({C}) && ({C})"), (2, "({C}) || ({C})"), (1, "true"), (1, "false"), (1, "({C}) == ({C})"),
         (1, "({C}) != ({C})"), (2, "if {C} {{ {C} }} else {{ {C} }}"), (1, "[{C}, {C}][1]"), (1, "([{C} for i in 0..2])[0]"))


def named(t):
    """A type as it is written. Here a type is a width, BOOL, or (width, length); the length None is that of a `[]u8`."""
    return t if t == BOOL else f"u{t}" if isinstance(t, int) else "[]u8" if t[1] is None else f"[{t[1]}]u{t[0]}"


def given(t):
    """The type of a parameter that is to hold such a value: a number that a caller gives is a `u64`."""
    return named(t) if isinstance(t, tuple) else "u64" if t == 64 else f"u64 in 0..{2 if t == BOOL else 2 ** t}"


def held(x, t):
    """The parameter `x` as a value of this type."""
    return x if isinstance(t, tuple) or t == 64 else f"({x} == 1)" if t == BOOL else f"u{t}({x})"


def hole(t):
    return "{%s}" % ("C" if t == BOOL else f"u{t}" if isinstance(t, int) else f"u{t[0]}x{t[1]}")


class Writer:
    """Random contracts. The types always fit; a value may not, and then the contract says nothing for that input."""

    def __init__(self, seed, depth):
        self.r, self.depth, self.defs = random.Random(seed), depth, []

    def type(self):
        if self.r.random() < .15: return BOOL
        w = self.r.choice((8, 16, 32, 64))
        return (w, self.r.choice((1, 2, 4))) if self.r.random() < .45 else w

    def fill(self, rows, env, w, d):
        """One of the rows, its holes filled with expressions that are at most `d` operations deep."""
        r, same = self.r, []
        width = lambda: r.choice((8, 16, 32, 64))
        class Holes(dict):
            def __missing__(_, name):
                if name == "w": return w
                if name == "A": return self.number(env, w, d - 1)
                if name == "B": return self.number(env, width(), d - 1)
                if name == "K": return r.choice((0, 1, 2, 3, 7, 8, 15, 31))
                if name == "S": return r.randrange(w)
                if name == "V":
                    if w == 8: return self.number(env, w, d - 1)
                    n = w // 8 * r.choice((1, 2)); h = r.choice((1, 2)); return f"le_bytes({h}, {self.array(env, (8 * h, n // h), d - 1)}).u{w}({r.randrange(n - w // 8 + 1)})"
                if name == "N": return r.choice([x for x, t in env.items() if t == w] or [f"u{w}(7)"])
                if name == "C": return self.truth(env, d - 1)
                if name == "op": return r.choice(("<", "<=", "==", "!=", ">", ">="))
                if name == "X": same.append(same[0] if same else self.number(env, w, d - 1)); return same[0]
                v, _, n = name[1:].partition("x")
                return self.number(env, int(v), d - 1) if not n else self.array(env, (int(v), None if n == "None" else int(n)), d - 1)
        return r.choices([t for _, t in rows], [n for n, _ in rows])[0].format_map(Holes())

    def number(self, env, w, d):
        r, rows = self.r, [(1, "{K}")]
        for x, t in env.items():
            if t == w: rows.append((4, x))
            elif isinstance(t, tuple) and t[0] == w and t[1]: rows.append((4, f"{x}[{r.randrange(t[1])}]"))
        if d > 0:
            rows += NUMBER + (WORD if w == 32 else ((3, "u64({A})"),) if w == 64 else ())
            rows += [(4, use) for use, t in self.defs if t == w]
            rows += [(4, f"{use}[{r.randrange(t[1])}]") for use, t in self.defs if isinstance(t, tuple) and t[0] == w]
            for x, t in env.items():
                if t == (8, None): i = r.randrange(6); rows += [(2, f"u{w}({x}.len)"), (2, f"u{w}(if {i} < {x}.len {{{{ {x}[{i}] }}}} else {{{{ 7 }}}})")]
                elif isinstance(t, tuple):
                    rows.append((1, f"u{w}(le_bytes({t[0] // 8}, {x})[{r.randrange(t[1] * t[0] // 8)}])"))
                    if t[0] == w and t[1] > 1: rows.append((1, f"{x}[1..{t[1]}][{r.randrange(t[1] - 1)}]"))
            n = r.choice((1, 2, 4)); a, at = "{u%dx%d}" % (w, n), f"[{r.randrange(n)}]"          # an array in an array
            rows += [(2, f"[{a}, {a}][{r.randrange(2)}]{at}"), (1, f"[{a} for i in 0..2][1]{at}"), (1, f"([{a}, {a}] with [1: {a}])[{r.randrange(2)}]{at}"),
                     (1, f"(if {{C}} {{{{ [{a}, {a}] }}}} else {{{{ [{a}, {a}] }}}})[{r.randrange(2)}]{at}")]
        return self.fill(rows, env, w, d)

    def truth(self, env, d):
        r, rows = self.r, [(4, x) for x, t in env.items() if t == BOOL]
        if d > 0: rows += [(4, use) for use, t in self.defs if t == BOOL]
        return self.fill(rows + [*(TRUTH if d > 0 else TRUTH[:1])], env, r.choice((8, 16, 32, 64)), max(d, 1))

    def array(self, env, t, d):
        r, (w, n) = self.r, t
        if n is None: return r.choice([x for x, u in env.items() if u == t] or ["[1, 2, 3]"])
        rows = [(3, "[" + ", ".join(["{A}"] * n) + "]"), (2, "[{A} for i in 0..%d]" % n)]
        for x, u in env.items():
            if not isinstance(u, tuple) or u[0] != w or not u[1] or u[1] < n: continue
            k = r.randrange(u[1] - n + 1)
            rows += [(4, x), (2, f"({x} with [{k}: {{A}}])")] if u == t else [(2, f"{x}[{k}..{k + n}]")]
            rows.append((3, f"[({x}[i] {r.choice(('+%', '^', '&'))} {{A}}) for i in 0..{n}]"))
        if d > 0:
            rows += [(4, use) for use, u in self.defs if u == t]
            if t == (8, 4): rows += [(2, "bytes_of([{u32}])"), (2, "le_bytes(2, [{u16}, {u16}])")]
            if t == (32, 2): rows += [(2, "words({u8x8})"), (2, "words(le_bytes(8, [{u64}]))")]
        return self.fill(rows, env, w, max(d, 1))

    def of(self, env, t, d):
        return self.truth(env, d) if t == BOOL else self.number(env, t, d) if isinstance(t, int) else self.array(env, t, d)

    def definitions(self, slices):
        out, r = [], self.r
        for k in range(r.choice((0, 1, 1, 2, 3))):
            types = [self.type() for _ in range(r.randint(1, 3))] + [(8, None)] * (slices and r.random() < .3)
            env, t, let = {f"a{i}": u for i, u in enumerate(types)}, self.type(), ""
            head = f"spec fn f{k}({', '.join(f'{x}: {named(u)}' for x, u in env.items())}) -> {named(t)}"
            if r.random() < .35: u = self.type(); let = f"let t: {named(u)} = {self.of(env, u, self.depth)}\n    "; env["t"] = u
            if r.random() < .2:
                u = (r.choice((8, 16, 32, 64)), r.choice((2, 4)))
                let += f"let m = [{self.array(env, u, self.depth)}, {self.array(env, u, self.depth)}]\n    "; env.update({"m[0]": u, "m[1]": u})
            out.append(f"{head} {{\n    {let}{self.of(env, t, self.depth)}\n}}\n")
            self.defs.append((f"f{k}({', '.join(map(hole, types))})", t))
        return "\n".join(out) + "\n" * bool(out)

    def of_a_function(self):
        r, text = self.r, self.definitions(False)
        env = {f"p{i}": self.type() for i in range(r.randint(1, 2))}
        if r.random() < .4: env["s"] = (8, None)
        params, t, back = [f"{x}: {given(u)}" for x, u in env.items()], self.type(), ""
        env = {held(x, u): u for x, u in env.items()}
        if r.random() < .25:                                  # an array changed in place, promised whole or in two parts
            w, n = r.choice((8, 16, 32, 32, 32, 64)), r.choice((2, 4))
            params.insert(0, f"mut o: {named((w, n))}"); env = {"old(o)": (w, n), **env}
            k = r.randrange(1, n) if w == 32 and r.random() < .5 else n
            e = f"o == {self.array(env, (w, n), self.depth)}" if k == n else \
                f"o[0..{k}] == {self.array(env, (w, k), self.depth)}, o[{k}..{n}] == {self.array(env, (w, n - k), self.depth)}"
        elif isinstance(t, tuple): params.insert(0, f"out o: {named(t)}"); e = f"o == {self.array(env, t, self.depth)}"
        else: back = f" -> {named(t)}"; e = f"result == ({self.of(env, t, self.depth)})"
        return f"{text}contract ({', '.join(params)}){back} {{\n    ensures {e}\n    stack(0)\n}}\n"

    def of_an_executable(self):
        text, w, n = self.definitions(True), self.r.choice((8, 16, 32, 64)), self.r.choice((1, 2, 4))
        e = self.array({"stdin": (8, None)}, (w, n), self.depth)
        if w != 8: e = f"bytes_of({e})" if w == 32 and self.r.random() < .5 else f"le_bytes({w // 8}, {e})"
        return f"{text}executable {{\n    ensures stdout == {e}\n    stack(4096)\n}}\n"


def raw(r, w):
    """A number of `w` bits: mostly at or near an end, where a wrap shows."""
    top = (1 << w) - 1
    near = r.randrange(min(top, 300) + 1)
    return r.choice((0, top, near, near, top - near, r.randrange(top + 1), r.randrange(top + 1)))


class Function:
    """The contract of a function: what `meaning.py` says of it, and what was made of it for the verifiers."""

    def __init__(self, text, src="<acc>"):
        self.m, self.spec = meaning.Meaning(text, src), ode.Spec(text)
        self.d, (self.c, *_) = self.m.contracts[0], self.spec.contracts.values()
        self.types = {p.name: type_of(p.ty) for p in self.d.params}
        self.kinds = {n: _parse_arg_kind(k) for n, k in self.c["args"]}

    def length(self, t):
        return None if t[2] is None else self.m.number(t[2], {})

    def inputs(self, r):
        out = {}
        for p in self.d.params:
            t, b = self.types[p.name], p.ty.base
            if t == BOOL: out[p.name] = r.random() < .5; continue
            if isinstance(t, tuple): n = self.length(t); out[p.name] = [raw(r, t[1]) for _ in range(r.choice((0, 1, 5, 8, 64, 65)) if n is None else n)]; continue
            lo, hi = 0, 1 << meaning.bits(t)
            if isinstance(b, P.IntType) and b.hi is not None:
                lo, hi = self.m.number(b.lo, {}) if b.lo is not None else 0, self.m.number(b.hi, {}) + bool(b.inclusive)
            v = raw(r, meaning.bits(t)) if r.random() < .6 else lo + r.randrange(80)      # (a length or an index is small)
            out[p.name] = v if lo <= v < hi else r.randrange(lo, max(hi, lo + 1))
        return out

    def meant(self, values):
        """{what is promised: its bytes, or the number returned}; NoValue where the contract asks for other arguments."""
        env, out = {x: (self.types[x], v) for x, v in values.items()}, {}
        for clause in self.d.contracts:
            for e in ode2_type.split_conj_clauses(clause.items) if clause.kind in ("requires", "ensures") else ():
                if clause.kind == "requires":
                    if isinstance(e, P.CallExpr) and e.callee.name in ("disjoint", "aligned"): continue
                    if not self.m.value(e, env)[1]: raise NoValue("not to be called with these")
                elif isinstance(e, P.BinExpr) and e.op == "==":
                    left, part = e.lhs, None
                    if isinstance(left, P.SliceExpr): left, part = left.base, (self.m.number(left.lo, {}), self.m.number(left.hi, {}))
                    if not isinstance(left, P.IdentExpr): continue
                    if left.name not in self.types: out["result"] = int(self.m.fits(type_of(self.d.ret), self.m.value(e.rhs, env)[1], "the result"))
                    elif isinstance(self.types[left.name], tuple): out[left.name, part] = self.bytes(self.types[left.name], part, self.m.value(e.rhs, env)[1])
        return out

    def bytes(self, t, part, v):
        """The bytes of an array of type `t`, or of a part of it, whose elements are promised to be `v`."""
        n = part[1] - part[0] if part else self.length(t)
        if n is not None and len(v) != n: raise NoValue("another length")
        return little(t[1], self.m.fits(("array", t[1], None), v, "a promise"))

    def translated(self, values):
        env = {}
        for x, v in values.items():
            k = self.kinds.get(x, ("number",))
            if isinstance(v, list):
                env[x] = [int(e) for e in v] if k[0] == "words" else little(self.types[x][1], v)
                env[x + "_len"] = len(v)
                if k[0] == "bytes" and isinstance(k[1], str): env[k[1]] = len(v)
            else: env[x] = int(v)
        out, given = {}, lambda e: self.spec.eval(ode.Numbers(), e, env)
        if self.c.get("returns") is not None: out["result"] = _to_int(given(self.c["returns"]))
        for leaf in self.c["leaves"]:
            if any(leaf.get(k) is not None for k in ("cond", "each", "index")): continue
            v = [_to_int(x) for x in given(leaf["expr"])]
            part = tuple(b[1] for b in leaf["part"]) if leaf.get("part") else None
            out[leaf["name"], part] = little(32, v) if self.kinds[leaf["name"]][0] == "words" else v
        return out


class Printed(Function):
    """The contract of a function or of a program, and what one verifier printed of it."""

    def __init__(self, text, printed):
        self.m = meaning.Meaning(text.replace("executable {", "contract (out stdout: []u8, stdin: []u8) {"))
        if printed.startswith("refused"): raise ValueError(printed)
        self.d, self.promises = self.m.contracts[0], []
        self.types = {p.name: type_of(p.ty) for p in self.d.params}
        self.spec = ode.Spec("contract (x: u64) -> u64 {\n    ensures result == x\n    stack(0)\n}\n")
        for what, rest in (line.split(" ", 1) for line in printed.splitlines() if " " in line):
            if what == "def":
                head, body = rest.split(" = ", 1)
                name, *params = head.split()
                self.spec.fns[name] = (params, [("expr", term(body))])
            elif what in ("returns", "stdout"): self.promises.append(({"returns": "result"}.get(what, what), None, term(rest)))
            elif what == "ensures":                                                       # (an array, from which byte to which, and its bytes)
                a, rest = rest.split(" ", 1); _, (first, end, e) = term(f"(list {rest})")
                if (first, end) != (("num", 0), ("num", self.length(self.types[a]) * self.types[a][1] // 8)): raise ValueError(printed)
                self.promises.append((a, None, e))
            elif what == "ensuresw":                                                      # (an array, a part of it perhaps: its first byte and how many, and its bytes)
                a, first, n, e = re.fullmatch(r"(\w+) (?:(\d+) (\d+) )?(.*)", rest).groups()
                self.promises.append((a, first and (int(first) // 4, (int(first) + int(n)) // 4), term(e)))

    def translated(self, values):
        env = {x: little(self.types[x][1], v) if isinstance(v, list) else int(v) for x, v in values.items()}
        env.update({x + "_len": len(v) for x, v in values.items() if isinstance(v, list)})
        out = {(a, part): self.spec.eval(ode.Numbers(), e, env) for a, part, e in self.promises}
        return {"result" if k[0] == "result" else k: [_to_int(x) for x in v] if isinstance(v, list) else _to_int(v) for k, v in out.items()}


def term(text):
    """The bracketed form that both verifiers print, as the terms of `kcheck/ode.py`."""
    stack = [[]]
    for t in re.findall(r"[()]|[^\s()]+", text):
        if t == "(": stack.append([])
        elif t == ")": x = stack.pop(); stack[-1].append(x)
        else: stack[-1].append(t)
    def of(x):
        k, *a = x
        if k == "num": return "num", int(a[0])
        if k == "name": return "name", a[0]
        if k == "bin": return "bin", a[0], of(a[1]), of(a[2])
        if k in ("ifx", "index", "slice"): return (k, *map(of, a))
        if k == "each": return "each", of(a[0]), a[1], of(a[2]), of(a[3])
        if k == "let": return "let", a[0], of(a[1]), of(a[2])
        if k == "call": return "call", a[0], [of(y) for y in a[1:]]
        if k == "list": return "list", [of(y) for y in a]
        if k == "with": return "with", of(a[0]), [(of(y), of(z)) for y, z in zip(a[1::2], a[2::2])]
        raise ValueError(k)
    return of(stack[0][0])


def hold(case, r, tries):
    """How many inputs were compared, and the first one for which the translation says something else (or nothing)."""
    n = 0
    for _ in range(tries):
        values = case.inputs(r)
        try: want = case.meant(values)
        except (NoValue, RecursionError): continue
        try: got = case.translated(values)
        except NO_VALUE as e: got = f"no value ({type(e).__name__}: {e})"
        if isinstance(want, dict) and isinstance(got, dict): got = {k: got.get(k) for k in want}
        if got != want: return n, f"for {str(values)[:300]}\n  the text says     {str(want)[:300]}\n  the verifier gets {str(got)[:300]}"
        n += bool(want)
    return n, None


def exactly(case, values):
    """What the text says when no number has to fit a width: {what is promised: its bytes, or the number}; of an array with an element that does not fit it, None."""
    def fits(self, t, v, what):
        if isinstance(v, int) and not isinstance(v, bool) and v < 0: raise NoValue(f"{what} is below zero")
        return v
    def into_bytes(self, t, part, v):
        n = part[1] - part[0] if part else self.length(t)
        if n is not None and len(v) != n: raise NoValue("another length")
        return little(t[1], v) if all(0 <= x < 1 << meaning.bits(t[1]) for x in v) else None
    with patch.object(meaning.Meaning, "fits", fits), patch.object(Function, "bytes", into_bytes): return case.meant(values)


def cut(case, r, tries):
    """How many inputs had something to compare, and the first for which the translation has a number that is not the exact one, but could be what is promised."""
    n = 0
    for _ in range(tries):
        values = case.inputs(r)
        try: want = exactly(case, values)
        except (NoValue, RecursionError, OverflowError, ValueError): continue             # (`le_bytes` of a number with more bytes, `words` of what are none)
        try: got = case.translated(values)
        except NO_VALUE: continue
        for k in want if isinstance(want, dict) else [None]:
            w, g = (want[k], got.get(k)) if isinstance(want, dict) else (want, got)
            if isinstance(g, list) and any(x > 255 for x in g): continue                  # (no byte: a promise that is refused)
            if w != g: return n, f"for {str(values)[:300]}\n  the text says, exactly, {str(w)[:300]}\n  the verifier gets       {str(g)[:300]}"
            n += 1
    return n, None


class Conditions:
    """A contract whose clauses are conditions: what its text says of some numbers, and what one verifier made of it."""
    NEAR = (0, 1, 2, 5, 8, 100, 255, 256, 257, 65535, 65536, 2 ** 32 - 1, 2 ** 32, 2 ** 63, 2 ** 64 - 1, 2 ** 64)

    def __init__(self, r):
        self.r, self.widths = r, {x: r.choice((8, 16, 32, 64, 64)) for x in "xyz"[:r.randint(1, 3)]}
        types = {x: r.choice((t, t, t, f"u64 in {r.choice(self.NEAR[:6])}..{r.choice(self.NEAR[5:8])}", f"{{ v: {t} | {self.condition(['v'], 1)} }}")) for x, w in self.widths.items() for t in [given(w)]}
        names, words = [*types, "s.len"], [*(held(x, w) for x, w in self.widths.items()), "s.len", "result"]
        asks = [r.choice((self.condition(names, 1), f"b[{r.randrange(16)}] < {r.choice((1, 9, 255))}", f"b.u16({r.randrange(15)}) <= {r.choice(self.NEAR[:10])}")) for _ in range(r.randint(0, 3))]
        says = f"result {r.choice(('<=', '>=', '!=', '<'))} {self.sum(names, 1)}"
        self.text = (f"contract ({', '.join(f'{x}: {t}' for x, t in types.items())}, s: []u8, b: [16]u8) -> u64 {{\n" + "".join(f"    requires {a}\n" for a in asks)
                     + f"    ensures {says} || {self.condition(words, 2, True)}\n    stack(0)\n}}\n")

    def sum(self, names, d, wide=False):
        """A sum of multiples of numbers; if `wide`, any number that can be worked out from them."""
        r, a = self.r, (lambda: self.sum(names, d - 1, wide))
        ways = [lambda: str(r.choice(self.NEAR)), lambda: f"{r.choice((2, 3, 8, 256))} * {r.choice(names)}", lambda: f"{a()} + {a()}", lambda: f"({a()} - {r.choice(names)})"]
        if wide: ways += [lambda: f"({a()} {r.choice(('+%', '-%', '*%', '&', '^', '/', '%', '*'))} {a()})", lambda: f"u{r.choice((8, 16, 32))}({a()})", lambda: f"({a()} >> {r.choice((1, 8, 31))})"]
        return r.choice(names) if d == 0 or r.random() < .4 else r.choice(ways)()

    def condition(self, names, d, wide=False):
        r, c = self.r, (lambda: self.condition(names, d - 1, wide))
        if d and r.random() < .5:
            return r.choice([lambda: f"({c()} && {c()})"] + ([lambda: f"({c()} || {c()})", lambda: f"!({c()})", lambda: f"(if {c()} {{ {c()} }} else {{ {c()} }})"] if wide else [lambda: f"!({self.condition(names, 0)})"]))()
        return f"{self.sum(names, 2, wide)} {r.choice(('<', '<=', '>', '>=', '==', '!=') if wide else ('<', '<=', '>', '>=', '=='))} {self.sum(names, 2, wide)}"

    def inputs(self):
        near = lambda w: (self.r.choice(self.NEAR) * self.r.choice((1, 1, 1, 3)) + self.r.choice((-1, 0, 0, 1))) % (1 << w) if self.r.random() < .6 else self.r.randrange(12)
        return {**{x: near(w) for x, w in self.widths.items()}, "s": [0] * self.r.choice((0, 1, 2, 5, 9, 100, 101)), "b": [self.r.choice((0, 0, 1, 8, 255)) for _ in range(16)], "result": near(64)}

    def meant(self, values, text=None):
        """(may it be called with these, or None where that has no value; is what it promises kept). Of another text, in which the parameters may have other names, the same."""
        m = meaning.Meaning(text or self.text); d = m.contracts[0]
        if text: values = {**dict(zip((p.name for p in d.params), values.values())), "result": values["result"]}
        env = {**{p.name: (type_of(p.ty), values[p.name]) for p in d.params}, "result": (64, values["result"])}
        def true(e, env):
            try: return bool(m.value(e, env)[1])
            except NoValue: return None
        asked = []
        for p in d.params:
            b = p.ty.base
            if isinstance(b, P.PredType): asked.append(true(b.pred, {b.var: env[p.name]}))
            elif isinstance(b, P.IntType) and (b.lo or b.hi): asked.append((b.lo.value if b.lo else 0) <= values[p.name] < (b.hi.value if b.hi else 1 << 64))
        asked += [true(e, env) for c in d.contracts if c.kind == "requires" for e in c.items]
        return None if None in asked else all(asked), all(m.kept(e, env) for c in d.contracts if c.kind == "ensures" for e in c.items)

    def made(self, printed, values):
        """The same of the lines that a verifier printed."""
        spec, env = ode.Spec("contract (x: u64) -> u64 {\n    ensures result == x\n    stack(0)\n}\n"), {**values, "s_len": len(values["s"])}
        asked = said = True
        def kept(e):                                                                      # (`Contract.Asserts`)
            if e[0] == "bin" and e[1] in ("&&", "||"): return (all if e[1] == "&&" else any)(map(kept, e[2:]))
            try: return bool(spec.eval(ode.Numbers(), e, env))
            except NO_VALUE: return False
        for what, *of in map(str.split, printed.splitlines()):
            if what == "below": asked &= env[of[0]] < int(of[1])
            elif what == "atleast": asked &= env[of[0]] >= int(of[1])
            elif what == "linpre": asked &= int(of[0]) + sum(env[x] * int(k) for x, k in zip(of[1::2], of[2::2])) >= 0
            elif what == "rbelow": asked &= int.from_bytes(bytes(env[of[0]][int(of[1]):int(of[1]) + int(of[2])]), "little") < int(of[3])
            elif what == "postfact": said &= kept(term(" ".join(of)))
        return asked, said


def renamed(text, r):
    """The text with other names, among them those that a canonical text has; and where names have become alike, one hides the other. Some numbers have a name, and some clauses are one."""
    ours, name = "a0 a1 a2 a3 v0 v1 v2 f0 f1 f2 C0 C1 C2 x".split(), r"(?<![\w.])[a-tv-z]\d*(?!\w)"
    found = sorted(set(re.findall(name, text)))
    new = dict(zip(found, r.sample([*ours, *(f"n{i}" for i in range(len(found)))], len(found)))) if r.random() < .5 else {n: r.choice(ours) if r.random() < .4 else n for n in found}
    text = re.sub(name, lambda m: new[m[0]], text)
    for const in r.sample(("C0", "C1", "a0", "v0"), r.randrange(3)):
        if places := [m for m in re.finditer(r"(?<= )\d+(?=[ ,;)\n])", text) if text[:m.start()].count("{") and ">>" not in text[m.start() - 5:m.start()] and int(m[0]) < 1 << 64]:
            m = r.choice(places)
            text = f"const {const}: u64 = {m[0]}\n{text[:m.start()]}{const}{text[m.end():]}"
    if r.random() < .5: text = re.sub(r"\n    (requires|ensures) ([^\n]*)\n    \1 ", r"\n    \1 \2, ", text)
    return text.replace("[0..", "[..") if r.random() < .5 else text


def replaced(text, r):
    """The contract with one, two or three of its operations, types and casts replaced by others."""
    kinds = ((r"(?<= )(\+%|-%|\*%|\+|-|\*|/|%|&|\||\^)(?= )", "+ - * / % +% -% *% & | ^".split()), (r"(?<= )(==|!=|<=|>=|<|>)(?= )", "== != < <= > >=".split()),
             (r"(?<=[\] ])u(8|16|32|64)(?=[ ,;)\n])", ["u8", "u16", "u32", "u64"]), (r"\bu(8|16|32|64)\((?=[^)])", ["(", "u8(", "u16(", "u32(", "u64("]))
    for _ in range(r.randint(1, 3)):
        what, others = r.choice(kinds)
        if places := list(re.finditer(what, text)):
            m = r.choice(places)
            text = text[:m.start()] + r.choice(others) + text[m.end():]
    return text


def read(texts):
    """What each verifier makes of the contracts of executables: {name: [what it printed]}."""
    with tempfile.TemporaryDirectory(prefix="ode_meaning_") as td, ThreadPoolExecutor(os.cpu_count()) as pool:
        files = [Path(td) / f"{i}.acc" for i in range(len(texts))]
        for f, t in zip(files, texts): f.write_text(t, encoding="utf-8")
        run = lambda job: subprocess.run([str(job[0]), "--read", str(job[1])], capture_output=True, text=True).stdout
        return {name: list(pool.map(run, [(exe, f) for f in files])) for name, exe in VERIFIERS.items()}


# (what goes wrong when the translation does, contract, right body, wrong body[, why the right one is not shown yet])
PAIRS = (
    ("the width of a sum inside a cast", "(x: u64, y: u64) -> u32\n    ensures result == u32((x +% y) >> 40)",
     "let s: u64 = x +% y\n    return u32(s >> 40)", "return 0"),
    ("a shift that wraps, as an operand", "(x: u64) -> u64\n    ensures result == x ^ u64(x << 13)", "return x ^ (x << 13)", "return x ^ (x << 12)"),
    ("a shift of what has wrapped", "(x: u64) -> u64\n    ensures result == (x +% x) *% u64((x +% x) << 8)",
     "let t: u64 = x +% x\n    let s: u64 = t << 8\n    return t *% s", "let t: u64 = x +% x\n    let s: u64 = x << 8\n    return t *% s"),
    ("a product of two u32, compared", "(x: u64 in 0..WORD, y: u64 in 0..WORD) -> bool\n    ensures result == (u32(x) *% u32(y) < y)", "let t: u32 = u32(x) *% u32(y)\n    return t < y",
     "let a: u64 = x\n    let b: u64 = y\n    let t: u64 = a *% b\n    return t < b"),
    ("a difference that is seen not to wrap", "(x: u64, z: u64) -> u64\n    requires 3 <= x\n    ensures result == z | (x -% 3)", "return z | (x -% 3)", "return z | (x -% 2)"),
    ("a word of an array in an exact sum", "(w: [4]u32, n: u64) -> u64\n    requires n < 1000\n    ensures result == n + w[1]", "let a: u32 = w[1]\n    return n + a", "let a: u32 = w[2]\n    return n + a"),
    ("how great a word of an array can be", "(w: [4]u32) -> u64\n    ensures result <= 4294967295", "let a: u32 = w[1]\n    return a", "let a: u32 = w[1]\n    let b: u64 = a\n    return b + 1"),
    ("a sum of u32 given as a u64", "(x: u64 in 0..WORD, y: u64 in 0..WORD) -> u64\n    ensures result == u64(u32(x) +% u32(y))",
     "return u64(u32(x) +% u32(y))", "let a: u64 = x\n    let b: u64 = y\n    return a +% b"),
    ("the same without a cast", "(x: u64 in 0..WORD, y: u64 in 0..WORD) -> u64\n    ensures result == u32(x) +% u32(y)",
     "return u64(u32(x) +% u32(y))", "let a: u64 = x\n    let b: u64 = y\n    return a +% b"),
    ("a product of u32", "(x: u64 in 0..WORD) -> u64\n    ensures result == u64(u32(x) *% 65537)",
     "return u64(u32(x) *% 65537)", "let a: u64 = x\n    return a *% 65537"),
    ("the complement of a u32", "(x: u64 in 0..WORD) -> u64\n    ensures result == u64(~u32(x))",
     "return u64(u32(~u32(x)))", "let a: u64 = x\n    return ~a"),
    ("a sum in a condition", "(x: vartime u64 in 0..WORD, y: vartime u64 in 0..WORD) -> vartime u64\n    ensures result == if u32(x) +% u32(y) == 0 { 1 } else { 0 }",
     "let s: vartime u32 = u32(x) +% u32(y)\n    if s == 0 { return 1 }\n    return 0",
     "let a: vartime u64 = x\n    let b: vartime u64 = y\n    let s = a +% b\n    if s == 0 { return 1 }\n    return 0"),
    ("an element of a definition's array", "(x: u64 in 0..WORD) -> u32\n    ensures result == second(x)", "return u32(x) +% 1", "return (x >> 8) & 255"),
    ("its length", "(x: u64 in 0..WORD) -> u32\n    ensures result == length(x)", "return 2", "return 8"),
    ("a written-out array of u16", "(out o: [2]u16, p: u64 in 0..65536)\n    ensures o == [p, 3]", "o[0] := p\n    o[1] := 3", "o[0] := p\n    o[1] := 0"),
    ("a written-out array of u32", "(out o: [2]u32, p: u64 in 0..WORD)\n    ensures o == [p, 3]", "o[0] := p\n    o[1] := 3", "o[0] := p\n    o[1] := 0"),
    ("a written-out array of u64", "(out o: [2]u64, p: u64)\n    ensures o == [p, 3]", "o[0] := p\n    o[1] := 3", "o[0] := p\n    o[1] := 0"),
    ("one of two arrays", "(out o: [1]u32, x: vartime u64 in 0..WORD)\n    ensures o == if x == 0 { [1] } else { [x] }",
     "if x == 0 { o[0] := 1 } else { o[0] := x }", "o[0] := x"),
    ("a sum of words", "(mut a: [2]u32)\n    ensures a == [old(a)[0] +% old(a)[1], old(a)[1]]",
     "let x: u32 = a[0]\n    let y: u32 = a[1]\n    a[0] := x +% y", "let x: u32 = a[0]\n    a[0] := x"),
    ("a 64-bit right rotation", "(x: u64) -> u64\n    ensures result == x >>> 24",
     "return x >>> 24", "return x >>> 25"),
    ("an array of u64 in an array", "(x: [2]u64, y: [2]u64) -> u64\n    ensures result == [x, y][1][0]", "return y[0]", "return y[0] & 255"),
    ("an array of u16 in a named array", "(x: [4]u16, y: [4]u16) -> u64\n    ensures result == of_two(x, y)", "return y[1]", "return (y[0] >> 8) & 255"),
    ("a number that has wrapped, by its bytes", "(mut a: [8]u8, y: u64)\n    ensures a == old(a) with [" + ", ".join(f"{i}: (y +% y) / {256 ** i} % 256" for i in range(8)) + "]",
     "a.u64(0) := y +% y", "a.u64(0) := y"),
)
DEFINITIONS = """\
spec fn two(x: u32) -> [2]u32 { [x, x +% 1] }
spec fn second(x: u32) -> u32 { two(x)[1] }
spec fn length(x: u32) -> nat { two(x).len }
spec fn of_two(x: [4]u16, y: [4]u16) -> u16 { let m = [x, y]
    m[1][1] }
"""


class TestMeaning(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cache = os.environ.get("ODE_PROOF_CACHE")
        os.environ["ODE_PROOF_CACHE"] = "0"

    @classmethod
    def tearDownClass(cls):
        if cls.cache is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = cls.cache

    def test_01_by_hand(self):
        head = "spec fn {} (x: u8, y: u8, a: [2]u16) -> nat {{ {} }}\n"
        for e, value in BY_HAND:
            with self.subTest(e):
                try: got = meaning.Meaning(head.format("f", e)).call("f", [(8, 200), (8, 100), (("array", 16, None), [513, 7])])[1]
                except NoValue: got = None
                self.assertEqual(got, value)
        known = [(e, v) for e, v in BY_HAND if v is not None]
        for e, value in known:
            case = Function(head.format("f", e) + "contract (x: u64 in 0..256, y: u64 in 0..256, a: [2]u16) -> u64 {\n    ensures result == f(x, y, a)\n    stack(0)\n}\n")
            self.assertEqual(case.translated({"x": 200, "y": 100, "a": [513, 7]}), {"result": value}, e)
        texts = [head.format("f", e) + "executable {\n    ensures stdout == le_bytes(8, [f(200, 100, [513, 7])])\n    stack(0)\n}\n" for e, _ in known]
        for name, printed in read(texts).items():
            for (e, value), text, out in zip(known, texts, printed):
                self.assertEqual(Printed(text, out).translated({"stdin": []}), {("stdout", None): little(64, [value])}, (name, e))
        for e in NOT_READ:
            with self.assertRaisesRegex(ode.Err, "of another width is needed here", msg=e): Function(head.format("f", e) + "contract (x: u64 in 0..256, y: u64 in 0..256, a: [2]u16) -> u64 {\n    ensures result == f(x, y, a)\n    stack(0)\n}\n")
        texts = [head.format("f", e) + "executable {\n    ensures stdout == le_bytes(8, [f(200, 100, [513, 7])])\n    stack(0)\n}\n" for e in NOT_READ]
        for name, printed in read(texts).items():
            for e, out in zip(NOT_READ, printed): self.assertIn("of another width is needed here", out, (name, e))

    def test_02_random_contracts_of_functions(self):
        compared = 0
        for first, count, depth in ((0, 6000, 1), (100000, 4000, 2), (200000, 1000, 3)):
            for seed in range(first, first + count):
                text = Writer(seed, depth).of_a_function()
                n, wrong = hold(Function(text), random.Random(seed), 12)
                self.assertIsNone(wrong, f"seed {seed}, depth {depth}\n{text}{wrong}")
                compared += n > 0
        self.assertGreater(compared, 10500)

    def test_03_what_both_verifiers_print_of_random_contracts(self):
        jobs = [(seed, depth) for first, count, depth in ((300000, 1200, 1), (400000, 800, 2)) for seed in range(first, first + count)]
        texts = [w.of_an_executable() if seed % 2 else w.of_a_function() for seed, w in ((job[0], Writer(*job)) for job in jobs)]
        for name, printed in read(texts).items():
            compared = 0
            for job, text, out in zip(jobs, texts, printed):
                self.assertFalse(out.startswith("refused"), (name, job, text, out))
                n, wrong = hold(Printed(text, out), random.Random(job[0]), 12)
                self.assertIsNone(wrong, f"{name}, seed {job[0]}, depth {job[1]}\n{text}{wrong}")
                compared += n > 0
            self.assertGreater(compared, 1850, name)

    def test_10_no_number_is_cut_silently(self):
        """The same contracts with exact sums and products in place of those that wrap: many speak of numbers that do not fit where they stand. A reader keeps
        such a number as it is, so that no code is shown to give it, or gives it no value. It never takes what is left of it."""
        exact = lambda text: text.replace("+%", "+").replace("*%", "*")
        compared = 0
        for seed in range(400000, 420000):
            text = exact(Writer(seed, 1 + seed % 2).of_a_function())
            n, wrong = cut(Function(text), random.Random(seed), 8)
            self.assertIsNone(wrong, f"seed {seed}\n{text}{wrong}")
            compared += n > 0
        self.assertGreater(compared, 19000)
        texts = [exact(Writer(seed, 1 + seed % 2).of_an_executable()) for seed in range(500000, 501000)]
        for name, printed in read(texts).items():
            for seed, (text, out) in enumerate(zip(texts, printed), 500000):
                if out.startswith("refused"): continue                                   # (a text that is no contract)
                n, wrong = cut(Printed(text, out), random.Random(seed), 8)
                self.assertIsNone(wrong, f"{name}, seed {seed}\n{text}{wrong}")

    def test_11_both_verifiers_read_a_changed_contract_alike(self):
        """Random contracts with a few operations, types and casts replaced by others: what the two verifiers print of one is the same, or both refuse it, and
        no number in it is cut."""
        r, texts = random.Random(11), []
        for seed in range(600000, 602400):
            w = Writer(seed, 1 + seed % 3)
            texts.append(replaced(w.of_an_executable() if seed % 2 else w.of_a_function(), r))
        lean, rust = read(texts).values()
        asked = 0
        for text, a, b in zip(texts, lean, rust):
            if a.startswith("refused") and b.startswith("refused"): continue
            self.assertEqual(a, b, text)
            n, wrong = cut(Printed(text, a), r, 4)
            self.assertTrue(wrong is None or "~" in text, f"{text}{wrong}")            # (`~` of a number that does not fit means nothing)
            asked += 1
        self.assertGreater(asked, 1800)

    def test_12_a_condition_is_read_as_what_it_says(self):
        """Of numbers near those in its text, a contract is read as asking and promising neither more nor less than the text does."""
        seen, cases = Counter(), [Conditions(random.Random(seed)) for seed in range(1500)]
        for case, *both in zip(cases, *read([c.text for c in cases]).values()):
            if all(b.startswith("refused") for b in both): continue
            self.assertEqual(*both, case.text)
            for _ in range(40):
                values = case.inputs()
                (asks, says), (asked, said) = case.meant(values), case.made(both[0], values)
                self.assertIn(asks, (asked, None), f"{case.text}{values}\n{both[0]}")
                if asked: self.assertEqual(said, says, f"{case.text}{values}\n{both[0]}")
                seen[asks, says if asked else ""] += 1
        for what in ((True, True), (True, False), (False, "")): self.assertGreater(seen[what], 2000, seen)

    def test_13_the_canonical_text_says_what_the_text_says(self):
        """An ID is the hash of the canonical text, and the verifiers read that text alone. So to write a contract in the canonical way changes nothing that it says, whatever its names are."""
        same = Counter()
        for seed in range(4000):
            r = random.Random(seed)
            case = Conditions(r) if seed % 2 else None
            text = renamed(case.text if case else Writer(seed, 1 + seed % 3).of_a_function(), r)
            try: of, canonical = Function(text), ode_canon.canonicalize(text)["canonical"]
            except (ValueError, ode.Err, RecursionError): continue                        # (names that have become alike can make a text that is no contract)
            names = [p.name for p in of.d.params]
            for _ in range(8):
                if case: values = dict(zip(names, case.inputs().values())); values["result"] = r.randrange(300); said = [[x is True for x in case.meant(values, t)] for t in (text, canonical)]
                else:
                    values, there = of.inputs(r), Function(canonical)
                    try: said = [of.meant(values)]
                    except (NoValue, RecursionError): continue
                    place = {f"a{i}": n for i, n in enumerate(names)}
                    said.append({k if k == "result" else (place[k[0]], k[1]): v for k, v in there.meant(dict(zip(place, values.values()))).items()})
                self.assertEqual(*said, f"seed {seed}, {values}\n{text}\n{canonical}")
                same[bool(case)] += 1
        self.assertGreater(min(same.values()), 10000, same)

    def test_04_the_contracts_in_this_repository(self):
        texts = {str(f.relative_to(ROOT)): f.read_text(encoding="utf-8") for f in sorted(ROOT.glob("examples/**/*.acc"))}
        programs = [f for f, t in texts.items() if "\nexecutable {" in "\n" + t]
        compared = 0
        for f in sorted(set(texts) - set(programs)):
            case = Function(texts[f], f)
            if sum(case.length(t) or 0 for t in case.types.values() if isinstance(t, tuple)) > 5000:
                continue                                      # (too long to try here; its statement is held in test_ode_canon.py)
            n, wrong = hold(case, random.Random(f), 4)
            self.assertIsNone(wrong, f"{f}\n{wrong}")
            compared += n > 0
        self.assertGreater(compared, 25)
        self.assertGreaterEqual(len(programs), 12)
        said = read([texts[f] for f in programs])
        for f, *both in zip(programs, *said.values()): self.assertEqual(len(set(both)), 1, (f, "the verifiers print it alike, its definitions in the same order"))
        for name, printed in said.items():
            for f, out in zip(programs, printed):
                n, wrong = hold(Printed(texts[f], out), random.Random(f), 3)
                self.assertIsNone(wrong, f"{name}, {f}\n{wrong}")
                self.assertGreater(n, 0, (name, f))

    def test_09_giving_an_array_changes_nothing_in_it(self):
        """An array of `u64` is never taken for its bytes, nor bytes for the elements that they could be: the text has to say `le_bytes`."""
        definitions = """spec fn wide() -> [2]u64 { [513, 7] }
spec fn narrow() -> [16]u8 { [i for i in 0..16] }
spec fn small(n: nat) -> [2]u8 { [n % 256, 3] }
spec fn length(b: []u8) -> nat { b.len }
spec fn first(w: []u64) -> nat { w[0] }
"""
        text = lambda e: f"{definitions}executable {{\n    ensures stdout == [{e}]\n    stack(0)\n}}\n"
        same = (("length(le_bytes(8, wide()))", 16), ("first(wide()) % 256", 1), ("length([u64(5), 7])", 2), ("first(narrow()) + 9", 9), ("first(small(261))", 5))
        for name, printed in read([text(e) for e, _ in same]).items():
            for (e, value), out in zip(same, printed): self.assertEqual(Printed(text(e), out).translated({"stdin": []}), {("stdout", None): [value]}, (name, e))
        # (each of the four bytes that `le_bytes` gives is one number of the array that is declared)
        taken = "spec fn taken() -> [4]u16 { le_bytes(2, [513, 7]) }\n"
        for name, printed in read([taken + text("taken()[1]"), taken + text("taken()[2]")]).items():
            for value, out in zip((2, 7), printed): self.assertEqual(Printed(taken + text("taken()[1]"), out).translated({"stdin": []}), {("stdout", None): [value]}, name)
        for e in ("length(wide())", "length([513, 7])"):
            with self.subTest(e):
                self.assertRaises(NoValue, Printed(text(e), "stdout (list (num 0))").meant, {"stdin": []})
                self.assertRaisesRegex(ode_fit.Unfit, "an element of `b` of `length` can be 513, and `u8` ends at 255" if "513" in e else r"and `u8` ends at 255 \(the bytes of these elements are `le_bytes\(8, ...\)`\)", ode_canon.canonicalize, text(e))
        for name, printed in read([text("length(wide())")]).items(): self.assertNotIn("stdout", printed[0], name)

    def test_05_a_right_program_is_shown_and_a_wrong_one_is_not(self):
        with tempfile.TemporaryDirectory(prefix="ode_meaning_") as td:
            path = Path(td) / "go.ode"
            for what, contract, right, wrong, *limit in PAIRS:
                for arch in ("x86_64", "arm64"):
                    for body, good in ((right, True), (wrong, False)):
                        path.write_text(f'{DEFINITIONS}\nextern "C" fn go{contract.replace("WORD", str(2 ** 32))}\n    stack(0)\n{{\n    {body}\n}}\n', encoding="utf-8")
                        res = ode_tool.run_check(str(path), fn_names=["go"], target=arch, verifier="both")
                        with self.subTest(what=what, arch=arch, program="right" if good else "wrong"):
                            if good and limit:                # (the verifiers cannot yet take that apart)
                                self.assertEqual(res["verdict"], "no proof found", str(res)[:600])
                                self.assertIn(limit[0], str(res))
                            elif good:
                                self.assertEqual(res["verdict"], "shown", str(res)[:600])
                            else:
                                self.assertNotEqual(res["verdict"], "shown", str(res)[:600])

    def test_06_a_wrap_of_bytes_is_cut_where_the_source_says_so(self):
        def check(body, ret="u64"):
            source = f'fn go(out o: [1]u8, x: u8, y: u8, w: u32) -> {ret}\n    ensures result == 0, o == [0]\n    stack(0)\n{{\n    o[0] := 0\n    {body}\n}}\n'
            ode2_type.check_module(P.parse_ode2(source, src="m.ode"))
        for body, op in (("let s: u8 = x +% y\n    return u64(s)", "x +% y"), ("return x *% 3", "x *% 3"),
                         ("return u64(x -% y) >> 1", "x -% y"), ("return u64((x +% y) +% w)", "x +% y")):
            with self.subTest(body), self.assertRaises(ode2_type.Ode2TypeErr) as cm:
                check(body)
            self.assertIn(f"`{op}` on `u8` values leaves more than 8 bits in the register, and nothing here cuts them off; "
                          f"write `u8({op})`", str(cm.exception))
        for body in ("return u64(u8(x +% y))", "o[0] := x +% y\n    return 0", "return u64((x +% y) & 255)", "return u64(~x)", "return u64(w +% w)"):
            with self.subTest(body):
                check(body)

    def test_07_a_wrap_of_words_is_one_instruction(self):
        """`+%`, `-%`, `*%` and `>>>` of `u32` values: one 32-bit instruction each, with or without `u32(...)` around it, and
        what the machine computes is what the contract says."""
        programs = {
            "add3": ("x +% y +% z", ["add", "add"]), "less": ("x -% y", ["sub"]), "times": ("x *% y", ["mul"]),
            "cut": ("u32(x +% y)", ["add"]), "step": ("x *% 1664525 +% 1013904223", ["mul", "add"]), "minus": ("x -% 7", ["sub"]),
            "mixed": ("(x ^ y) +% (z & 65535)", ["add"]), "wide": ("u32(u64(x) +% u64(y))", []), "turn": ("(x ^ y) >>> 7", ["ror"]),
        }
        for name, (expr, want) in programs.items():
            expr = re.sub(r"\b[xyz]\b", r"u32(\g<0>)", expr)
            source = f'extern "C" fn {name}(x: u64 in 0..{2 ** 32}, y: u64 in 0..{2 ** 32}, z: u64 in 0..{2 ** 32}) -> u32\n    ensures result == {expr}\n    stack(0)\n{{\n    return {expr}\n}}\n'
            with tempfile.TemporaryDirectory() as d:
                path = Path(d) / "w.ode"
                path.write_text(source, encoding="utf-8")
                for arch in ("x86_64", "arm64"):
                    with self.subTest(name, arch=arch):
                        *_, fns = odec.source(source, str(path), target=arch)
                        lines = [x for x in fns[0][2] if not x.endswith(":")]
                        narrow = [x for x in lines if x.split()[0] in ("add", "sub", "mul", "imul", "ror") and re.match(r"\w+ (e|w\d|r\d+d)", x)]
                        self.assertEqual([x.split()[0].replace("imul", "mul") for x in narrow], want, lines)
                        if want:
                            self.assertFalse(any(re.match(r"mov (e\w+|r\d+d|w\d+), (e|r\d+d|w)", x) for x in lines), lines)
                        res = ode_tool.run_check(str(path), fn_names=[name], target=arch, verifier="both")
                        self.assertEqual(res["verdict"], "shown", str(res)[:600])
        for wrong in ("u32(x) +% u32(y) +% 1", "u32(x) -% u32(y)"):              # (a contract that the sum does not keep)
            source = f'extern "C" fn off(x: u64 in 0..4294967296, y: u64 in 0..4294967296) -> u32\n    ensures result == {wrong}\n    stack(0)\n{{\n    return u32(x) +% u32(y)\n}}\n'
            with tempfile.TemporaryDirectory() as d:
                path = Path(d) / "w.ode"
                path.write_text(source, encoding="utf-8")
                for arch in ("x86_64", "arm64"):
                    self.assertNotEqual(ode_tool.run_check(str(path), fn_names=["off"], target=arch, verifier="both")["verdict"], "shown")

    def test_08_a_wrap_inside_a_sum_of_words_is_followed(self):
        """Each `+%` of the code wraps by itself; the contract has one sum. A verifier sees through every wrap inside
        the sum that a word is, also through one made from another."""
        sums = {"two": ("a[i] +% u32(k) +% 5", "a[i] +% u32(k + 5)"),
                "five": ("a[i] +% u32(k) +% b[i] +% 5 +% a[i]", "b[i] +% a[i] +% a[i] +% u32(k + 5)")}
        for name, (code, says) in sums.items():
            code = code.replace("a[i]", "a.u32(4 * i)").replace("b[i]", "b.u32(4 * i)")
            for off in ("", " +% 1"):
                source = (f"spec fn f(a: [2]u32, b: [2]u32, k: nat) -> [2]u32 {{ [{says}{off} for i in 0..2] }}\n"
                          f'extern "C" fn {name}(out d: [2]u32, a: [2]u32, b: [2]u32, k: vartime u64 in 0..{2 ** 32})\n    ensures d == f(a, b, k)\n'
                          f"    stack(0)\n{{\n    unroll i in 0..2 {{ d.u32(4 * i) := {code} }}\n}}\n")
                with tempfile.TemporaryDirectory() as d:
                    path = Path(d) / "s.ode"
                    path.write_text(source, encoding="utf-8")
                    for arch in ("x86_64", "arm64"):
                        with self.subTest(name + off, arch=arch):
                            res = ode_tool.run_check(str(path), fn_names=[name], target=arch, verifier="both")
                            self.assertEqual(res["verdict"] == "shown", not off, str(res)[:600])


if __name__ == "__main__":
    unittest.main()
