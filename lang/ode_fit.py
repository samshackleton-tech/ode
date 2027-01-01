#!/usr/bin/env python3
"""Can this contract be chosen? That is asked of its text alone, whatever file is said to keep it:

  - each value has the type that is declared for it: the result of a definition, what a definition is given, a `let` with a type;
  - each recursion ends: the number after `decreases` is smaller each time that a definition calls itself;
  - some call meets the `requires`;
  - `old(a)` is what a `mut` array held, where something is promised.

So a reader may take the types that he reads as true. The verifiers do not ask this again: nothing here decides whether a file keeps a contract.

How it is seen: what is known is a list of sums that are not below zero. The type of each name gives the first. Each comparison around an expression
gives one more, and so does what has a value only then: `a - b` where `a >= b`, and `a[i]` where `i < a.len`. What is no sum (a quotient, `a & b`, an
element of an array, a call) counts as one more name, with its least and its greatest value.
Then the least and the greatest value of any other sum are what linear programming gives. There is no search and no limit: a text that is refused once is
always refused, with the value that does not fit.
"""
from fractions import Fraction
from math import ceil
import re

import ode2_parse as P
from ode2_acc import _is_trace_type, format_expr, format_type

LONGEST = (1 << 63) - 1         # (an array has fewer than 2^63 elements)
NOWHERE = "nowhere"
INTS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64}
NAT, BOOL, BARE = "nat", "bool", "literal"


class Unfit(ValueError):
    """Why nobody can choose this contract."""

    def of(self, src, names):
        """The same of a source file, in its names."""
        return Unfit(f"{src}: " + re.sub(r"`(\w+)`", lambda m: f"`{names.get(m[1], m[1])}`", str(self)))


def type_of(ty):
    """The type written in the source, without what it says of the trace, alignment or how it is passed."""
    b = ty.base if isinstance(ty, P.TypeRef) else ty
    if isinstance(b, P.PredType): return type_of(b.base)
    if isinstance(b, P.RefType): return type_of(b.inner)
    if isinstance(b, P.IntType): return INTS[b.name]
    if isinstance(b, P.PrimType) and b.name in ("nat", "bool"): return b.name
    if isinstance(b, P.ArrayType): return ("array", type_of(b.elem), b.length)
    if isinstance(b, P.SliceType): return ("array", type_of(b.elem), None)
    raise Unfit(f"no values of type {b}")


def wider(a, b):
    """The type of an operation on two numbers, or of what may be either of two values."""
    if isinstance(a, tuple) and isinstance(b, tuple): return ("array", wider(a[1], b[1]), None)
    if isinstance(a, tuple) or isinstance(b, tuple): return a if isinstance(a, tuple) else b
    if isinstance(a, int) and isinstance(b, int): return max(a, b)
    if isinstance(a, int): return a
    if isinstance(b, int): return b
    if a == b: return a
    return NAT if NAT in (a, b) else BARE


def bits(t):
    return t if isinstance(t, int) else 64


# --- Sums: {name: how many times}, and the number under "". A row is a sum that is not below zero.

def number(n): return {"": n} if n else {}


def plus(a, b, times=1):
    out = dict(a)
    for x, c in b.items():
        out[x] = out.get(x, 0) + times * c
        if not out[x]: del out[x]
    return out


def least(goal, rows):
    """The least value of a sum where no row is below zero: the largest `t` for which `goal - t` is a sum of rows, each taken a number of times that is not
    below zero. (These two are the same, by the duality of linear programming; this is the simplex method, in fractions.) None if there is no such `t`, and
    `NOWHERE` if there is no largest: then the rows contradict each other."""
    names, m = sorted({x for r in (goal, *rows) for x in r if x}), len(rows)
    sign = lambda x: -1 if goal.get(x, 0) < 0 else 1
    table = [[sign(x) * r.get(x, 0) for r in (*rows, goal)] for x in names]         # (for each name: how often it is in each row, and in the goal)
    left, cost = [-sum(line[j] for line in table) for j in range(m + 1)], [r.get("", 0) for r in rows] + [0]
    taken = list(range(m, m + len(names)))
    while (j := next((j for j in range(m) if (left[j], cost[j]) < (0, 0)), None)) is not None:          # (first `left` goes to zero, then `cost` down)
        i = min((i for i in range(len(names)) if table[i][j] > 0), key=lambda i: (Fraction(table[i][m]) / table[i][j], taken[i]), default=None)
        if i is None: return NOWHERE
        if (k := table[i][j]) != 1: table[i] = [v and Fraction(v) / k for v in table[i]]
        row = table[i]
        taken[i] = j                                    # (the smallest `j` and `i` each time, after Bland: so it ends)
        for other in (*table, left, cost):
            if other is not row and (c := other[j]): other[:] = [v - c * w if w else v for v, w in zip(other, row)]
    return None if left[m] else goal.get("", 0) + cost[m]


def bounds(goal, rows):
    """The least and the greatest value of a sum; None where it has none. Where the rows contradict each other, the least is above the greatest."""
    if not goal.keys() - {""}: return goal.get("", 0), goal.get("", 0)
    near, names = [], set(goal) - {""}
    while more := [r for r in rows if r not in near and names & r.keys()]:          # (the rows that have to do with it)
        near += more
        for r in more: names |= r.keys() - {""}
    low, high = least(goal, near), least({x: -c for x, c in goal.items()}, near)
    if NOWHERE in (low, high) or None in (low, high) and least({}, near) == NOWHERE: return 1, 0
    return None if low is None else ceil(low), None if high is None else -ceil(high)


def solution(rows):
    """Whole numbers for the names, so that no row is below zero: each name gets its least value, one after the other. None if that leads nowhere."""
    often, found = lambda x: max(abs(r.get(x, 0)) for r in rows), {}
    for x in sorted({x for r in rows for x in r if x}, key=lambda x: (-often(x), x)):          # (of `n == 4 k`, first the `k`)
        low, high = bounds({x: 1}, rows)
        found[x] = low if low is not None else 0 if high is None else min(high, 0)
        rows = [plus({y: c for y, c in r.items() if y != x}, number(1), r.get(x, 0) * found[x]) for r in rows]
    return found if all(r.get("", 0) >= 0 for r in rows) else None


# --- Values: ("number", type, sum), TRUTH or ("array", type of an element, what it is called, (least, greatest) of an element, its length as a sum)

TRUTH = ("bool", BOOL)
KIND = {"number": "a number", "bool": "true or false", "array": "an array"}


class Reader:
    """The definitions and the contract of one text. `rows`, wherever it is passed on, is what is known there."""

    def __init__(self, consts, defs):
        self.consts, self._const_ast, self.defs, self.here, self.count, self.reads, self.dyn_reads, self.changed = {}, consts, defs, None, 0, {}, {}, ()
        self.calls = {f: {x.callee.name for e in (d.body, d.decreases) if e is not None for x in inside(e) if isinstance(x, P.CallExpr) and isinstance(x.callee, P.IdentExpr)} & defs.keys() for f, d in defs.items()}
        for name, c in consts.items(): self.consts[name] = self.fits(self.value(c.expr, {}, []), c.ty, [], f"`{name}`")

    # what a type says

    def limits(self, ty):
        """The least and the greatest number of a type; None: any number."""
        base = ty.base if isinstance(ty, P.TypeRef) else ty
        t = ty if isinstance(ty, (int, str)) else type_of(ty)
        low, high = 0, (1 << t) - 1 if isinstance(t, int) else None
        if isinstance(base, P.IntType):
            if base.lo is not None: low = self.value(base.lo, {}, [])[2].get("", 0)
            if base.hi is not None: high = self.value(base.hi, {}, [])[2].get("", 0) - (not base.inclusive)
        return low, high

    def any(self, ty, name, rows):
        """Any value of a type, under a name."""
        t = type_of(ty)
        if t == BOOL: return TRUTH
        if not isinstance(t, tuple): return ("number", t, self.named(name, self.limits(ty), rows))
        base = ty.base if isinstance(ty, P.TypeRef) else ty
        base = base.inner.base if isinstance(base, P.RefType) else base
        length = self.named(name + ".len", (0, LONGEST), rows) if t[2] is None else self.value(t[2], {}, rows)[2]
        return ("array", t[1], name, self.limits(base.elem), length)

    def named(self, name, between, rows):
        """A number that is no sum: its name, and what is known of it."""
        low, high = between
        if low is not None: self.holds(plus({name: 1}, number(low), -1), rows)
        if high is not None: self.holds(plus(number(high), {name: 1}, -1), rows)
        return {name: 1}

    def holds(self, row, rows):
        """Wherever this place is reached, and an expression in it has a value, the row is not below zero."""
        if row not in rows: rows.append(row)

    def read(self, name, array, first, i, width, between, rows):
        """An element of an array, or a view of its bytes. Where it is always the same, `contract` has to know which bytes: from the byte `first` on."""
        if isinstance(width, int) and not i.keys() - {""}: self.reads[name] = array, first, width // 8
        elif isinstance(width, int): self.dyn_reads[name] = array, i, (1 if "." in name else width // 8), width // 8
        return self.named(name, between, rows)

    def fresh(self, what):
        self.count += 1
        return f"{what}#{self.count}"

    def bad(self, message): raise Unfit(message if self.here is None else f"`{self.here.name}`: {message}")

    def fits(self, v, ty, rows, what):
        """`v` as a value of this type, if it always is one."""
        t = type_of(ty)
        if t == BOOL or isinstance(t, tuple) or v[0] != "number":
            if (v[0] == "bool") != (t == BOOL) or (v[0] == "array") != isinstance(t, tuple): self.bad(f"{what} is not of the type `{written(ty)}`")
            if v[0] == "bool": return v
            base = ty.base if isinstance(ty, P.TypeRef) else ty
            base = base.inner.base if isinstance(base, P.RefType) else base
            _, wide, name, between, length = v
            if between[0] == "array": between = self.fits(between, base.elem, rows, f"an element of {what}")
            else: self.within(between, base.elem, f"an element of {what}", f" (the bytes of these elements are `le_bytes({wide // 8}, ...)`)" if t[1] == 8 and isinstance(wide, int) and wide > 8 else "")
            if t[2] is None:
                fewest, most = bounds(length, rows)
                if (fewest, most) != (1, 0) and (most is None or most > LONGEST): self.bad(f"{what} can have {'any number of' if most is None else most} elements, and an array has fewer than 2^63")
            else:
                size = self.value(t[2], {}, [])[2]
                if bounds(plus(length, size, -1), rows) not in ((0, 0), (1, 0)): self.bad(f"{what} is not seen to have {size.get('', 0)} elements")
            return ("array", t[1], name, between, length)
        self.within(bounds(v[2], rows), ty, what)
        return ("number", t, v[2])

    def within(self, between, ty, what, more=""):
        (low, high), (least, most) = between, self.limits(ty)
        if None not in (low, high) and low > high: return            # (nothing reaches this place)
        if low is None or low < least: self.bad(f"{what} can be {'any number' if low is None else low}, and `{written(ty)}` begins at {least}{more}")
        if most is not None and (high is None or high > most):
            self.bad(f"{what} can be {'any number' if high is None else high}, and `{written(ty)}` ends at {most}{more}")

    # what an expression can be

    def of(self, kind, e, env, rows):
        """The value of an expression that has to be a number, an array, or true or false."""
        v = self.value(e, env, rows)
        if v[0] != kind: self.bad(f"`{format_expr(e)}` is {KIND[v[0]]}, where {KIND[kind]} is needed")
        return v

    def sum(self, e, env, rows): return self.of("number", e, env, rows)[2]

    def alike(self, e, x, f, y):
        """What stands for either of two expressions, or beside the other in an array or a comparison, is of the same kind."""
        kind = lambda v: "an array of truth values" if v[0] == "array" and v[1] == BOOL else KIND[v[0]]
        if kind(x) != kind(y): self.bad(f"`{format_expr(e)}` is {kind(x)}, and `{format_expr(f)}` is {kind(y)}")

    def compared(self, e, env, rows):
        """The two sides of a comparison: numbers, or for `==` and `!=` also what is true or false."""
        x = self.value(e.lhs, env, rows)
        if x[0] == "array" or x[0] == "bool" and e.op not in ("==", "!="): self.bad(f"`{e.op}` does not compare what is {KIND[x[0]]}: `{format_expr(e)}`")
        y = self.value(e.rhs, env, rows); self.alike(e.lhs, x, e.rhs, y)
        return x, y

    def value(self, e, env, rows):
        if isinstance(e, P.Block): return self.block(e, env, rows, self.value)
        if isinstance(e, P.IntLit): return ("number", BARE, number(e.value))
        if isinstance(e, P.IdentExpr):
            if e.name in env: return env[e.name]
            if e.name in self.consts: return self.consts[e.name]
            self.bad(f"nothing is called `{e.name}`")
        if isinstance(e, P.OldExpr) and not (isinstance(e.expr, P.IdentExpr) and e.expr.name in self.changed):
            self.bad(f"`{format_expr(e)}`: `old` is of the name of a `mut` array, in an `ensures`")
        if isinstance(e, (P.OldExpr, P.RefExpr)): return self.value(e.expr, env, rows)
        if isinstance(e, P.UnaryExpr) and e.op == "~":
            _, t, x = self.of("number", e.expr, env, rows)
            self.within(bounds(x, rows), bits(t), "what `~` turns round")
            return ("number", t, plus(number((1 << bits(t)) - 1), x, -1))
        if isinstance(e, P.IfExpr): return self.either(e.cond, e.then_blk, e.else_blk, env, rows)
        if isinstance(e, P.IndexExpr):
            _, t, name, between, length = self.of("array", e.base, env, rows)
            i = self.sum(e.idx, env, rows)
            self.holds(plus(plus(length, i, -1), number(1), -1), rows)
            if between[0] == "array": return between[:2] + (f"{name}[{text(i)}]",) + between[3:]
            if t == BOOL: return TRUTH
            return ("number", t, self.read(f"{name}[{text(i)}]", name, i.get("", 0) * bits(t) // 8, i, t, between, rows))
        if isinstance(e, P.SliceExpr):
            _, t, name, between, length = self.of("array", e.base, env, rows)
            low = self.sum(e.lo, env, rows) if e.lo is not None else {}
            high = self.sum(e.hi, env, rows) if e.hi is not None else length
            self.holds(plus(high, low, -1), rows); self.holds(plus(length, high, -1), rows)
            return ("array", t, f"{name}[{text(low)}..{text(high)}]", between, plus(high, low, -1))
        if isinstance(e, P.FieldExpr) and e.field == "len": return ("number", NAT, self.of("array", e.base, env, rows)[4])
        if isinstance(e, P.CompExpr):
            low, high = self.sum(e.lo, env, rows), self.sum(e.hi, env, rows)
            i = {self.fresh(e.var): 1}
            inside = rows + [plus(i, low, -1), plus(plus(high, i, -1), number(1), -1)]
            v = self.value(e.body, {**env, e.var: ("number", NAT, i)}, inside)
            n = plus(high, low, -1); fewest, most = bounds(n, rows)
            if fewest is None or fewest < 0: n = self.named(self.fresh("length"), (0, most and max(most, 0)), rows)         # (from 5 up to 3 there is nothing)
            return ("array", v[1], self.fresh("list"), self.span(v, inside), n)
        if isinstance(e, P.ListExpr):
            values = [self.value(x, env, rows) for x in e.elems]; t = values[0][1] if values else BARE
            for x, v in zip(e.elems, values): self.alike(e.elems[0], values[0], x, v); t = wider(t, v[1])
            return ("array", t, self.fresh("list"), hull([self.span(v, rows) for v in values]), number(len(e.elems)))
        if isinstance(e, P.WithExpr):
            _, t, _, between, length = self.of("array", e.base, env, rows)
            for i, x in e.puts:
                self.holds(plus(plus(length, self.sum(i, env, rows), -1), number(1), -1), rows)
                v = self.of("array" if between[0] == "array" else "bool" if t == BOOL else "number", x, env, rows); one = self.span(v, rows)
                self.within(one[3] if v[0] == "array" else one, t[1] if isinstance(t, tuple) else t, "a new element")
                between = hull([between, one])
            return ("array", t, self.fresh("list"), between, length)
        if isinstance(e, P.CallExpr): return self.call(e, env, rows)
        if isinstance(e, P.BinExpr) and e.op not in COMPARE: return self.operation(e, env, rows)
        self.split(e, env, rows)
        return TRUTH

    def span(self, v, rows):
        """An element: its least and its greatest value, or the array that it is."""
        return v if v[0] == "array" else (0, 1) if v[0] == "bool" else bounds(v[2], rows)

    def block(self, e, env, rows, tail):
        env = dict(env)
        for s in e.stmts:
            if not isinstance(s, P.LetStmt): return tail(s.expr, env, rows)
            v = self.value(s.expr, env, rows)
            env[s.name] = v if s.ty is None else self.fits(v, s.ty, rows, f"`{s.name}`")
        return tail(e.tail_expr, env, rows)

    def either(self, cond, a, b, env, rows):
        """The value of one of two expressions."""
        yes, no = self.split(cond, env, rows)
        yes, no = rows + yes, rows + no
        x, y = self.value(a, env, yes), self.value(b, env, no)
        if x[0] != y[0]: self.bad(f"one arm of an `if` is {KIND[x[0]]}, and the other is {KIND[y[0]]}")
        if x[0] == "bool": return x
        if x[0] == "array":
            same = bounds(plus(x[4], y[4], -1), rows) == (0, 0)
            return ("array", wider(x[1], y[1]), self.fresh("list"), hull([x[3], y[3]]), x[4] if same else self.named(self.fresh("length"), (0, LONGEST), rows))
        return ("number", wider(x[1], y[1]), x[2] if x[2] == y[2] else self.named(self.fresh("if"), hull([bounds(x[2], yes), bounds(y[2], no)]), rows))

    def split(self, c, env, rows):
        """What is known where a condition is true, and where it is not."""
        if isinstance(c, P.UnaryExpr) and c.op == "!": return self.split(c.expr, env, rows)[::-1]
        if isinstance(c, P.BinExpr) and c.op in ("&&", "||"):
            yes, no = self.split(c.lhs, env, rows)
            yes2, no2 = self.split(c.rhs, env, rows + (yes if c.op == "&&" else no))
            return (yes + yes2, []) if c.op == "&&" else ([], no + no2)
        if not (isinstance(c, P.BinExpr) and c.op in COMPARE):
            if not isinstance(c, P.BoolLit): self.of("bool", c, env, rows)
            return [], []
        x, y = self.compared(c, env, rows)
        if x[0] == "bool": return [], []
        up, down = plus(y[2], x[2], -1), plus(x[2], y[2], -1)               # y - x and x - y
        less, more, other = plus(up, number(1), -1), plus(down, number(1), -1), []
        if c.op in ("==", "!="): low, high = bounds(up, rows); other = [less] if low == 0 else [more] if high == 0 else []     # (one of them is never above the other)
        return {"<": ([less], [down]), ">=": ([down], [less]), ">": ([more], [up]), "<=": ([up], [more]), "==": ([up, down], other), "!=": (other, [up, down])}[c.op]

    def call(self, e, env, rows):
        if isinstance(e.callee, P.FieldExpr) and e.callee.field in INTS:            # `a.u64(8)`: eight bytes of an array
            (_, t, name, _, length), i, w = self.of("array", e.callee.base, env, rows), self.sum(e.args[0], env, rows), INTS[e.callee.field]
            if t != 8: self.bad(f"`{format_expr(e)}` reads an array of bytes, and `{format_expr(e.callee.base)}` is none")
            self.holds(plus(length, plus(i, number(w // 8)), -1), rows)
            return ("number", w, self.read(f"{name}.{w}({text(i)})", name, i.get("", 0), i, w, (0, (1 << w) - 1), rows))
        if not isinstance(e.callee, P.IdentExpr): self.bad(f"no definition of `{format_expr(e.callee)}`")
        f = e.callee.name
        args = [self.value(a, env, rows) if f in self.defs else self.of("array" if f in ("words", "bytes_of") or f == "le_bytes" and k else "number", a, env, rows) for k, a in enumerate(e.args)]
        if f in self.defs:
            d = self.defs[f]
            for p, v in zip(d.params, args): self.fits(v, p.ty, rows, f"`{p.name}` of `{f}`")
            if self.here is d: self.falls(d, args, rows)
            return self.any(d.ret_ty, f"{f}({', '.join(text(v[2]) if len(v) > 2 else self.fresh('truth') for v in args)})", rows)
        a = args[-1]
        if f in INTS:
            w = INTS[f]; low, high = bounds(a[2], rows)
            if high is not None and high >> w == 0: return ("number", w, a[2])
            return ("number", w, self.named(f"{f}({text(a[2])})", (0, (1 << w) - 1), rows))
        if f == "bits":
            high = bounds(a[2], rows)[1]
            return ("number", NAT, self.named(f"bits({text(a[2])})", (0, None if high is None else high.bit_length()), rows))
        if f == "words":
            n = bounds(a[4], rows)
            length = number(n[0] // 4) if n[0] == n[1] else {self.fresh("length"): 1}
            return ("array", 32, f"words({a[2]})", (0, (1 << 32) - 1), length)
        if f in ("bytes_of", "le_bytes"):               # (`le_bytes` has no value where an element is too large)
            n = 4 if f == "bytes_of" else args[0][2].get("", 0)
            if f == "bytes_of": self.within(a[3], 32, "an element of what `bytes_of` writes out")
            elif n not in (1, 2, 4, 8) or args[0][2].keys() - {""}: self.bad("`le_bytes` writes 1, 2, 4 or 8 bytes for each element")
            return ("array", 8, f"{f}({n}, {a[2]})", (0, 255), {x: n * c for x, c in a[4].items()})
        self.bad("`select` is an operation of code: here write `if c { a } else { b }`" if f == "select" else f"no definition of `{f}`")

    def falls(self, d, args, rows):
        """A definition calls itself. There its measure is above zero, and smaller in the call: so there are at most that many calls, one inside another."""
        if d.decreases is None: self.bad("it calls itself, and has no `decreases`")
        now, then = (self.value(d.decreases, {p.name: v for p, v in zip(d.params, values)}, list(rows))[2] for values in (self.entry, args))
        if any((bounds(x, rows)[0] or 0) < 1 for x in (now, plus(now, then, -1))):
            self.bad(f"`decreases {format_expr(d.decreases)}` is not seen to fall where it calls itself")

    def operation(self, e, env, rows):
        op, (_, s, x), (_, t, y) = e.op, self.of("number", e.lhs, env, rows), self.of("number", e.rhs, env, rows)
        w = wider(s, t); full = (1 << bits(w)) - 1; name = f"({text(x)} {op} {text(y)}: {bits(w)})"
        if op == "+": return ("number", w, plus(x, y))
        if op == "-":
            d = plus(x, y, -1); self.holds(d, rows)
            return ("number", w, d)
        c, d = bounds(y, rows)
        if op in ("<<", ">>") and (c != d or c is None or c > 64): self.bad(f"`{format_expr(e)}` shifts by what is no constant from 0 to 64")
        if op in ("<<", ">>"): c = d = 1 << c; op, w = "*" if op == "<<" else "/", s
        if op == "*" and c == d is not None: return ("number", w, plus({}, x, c))
        if op in ("/", "%") and c == d is not None and c > 0:        # a quotient by a number: `0 <= x - c q < c`
            q = self.named(f"({text(x)} / {c})", (0, None), rows); r = plus(x, q, -c)
            for row in (r, plus(number(c - 1), r, -1)): self.holds(row, rows)
            return ("number", w, q if op == "/" else r)
        a, b = bounds(x, rows)
        times = plus({}, x, c) if c == d is not None else plus({}, y, a) if a == b is not None else None
        if op == "*": return ("number", w, times if times is not None else self.named(name, (0, None if None in (b, d) else b * d), rows))
        if op in ("/", "%"): self.holds(plus(y, number(1), -1), rows)
        if op in ("/", "%"): return ("number", w, self.named(name, (0, b if op == "/" or None not in (b, d) and b < d else None if d is None else d - 1), rows))
        if op in ("+%", "*%") and None not in (b, d) and (b + d if op == "+%" else b * d) <= full and (op == "+%" or times is not None):
            return ("number", w, plus(x, y) if op == "+%" else times)
        if op in ("+%", "-%", "*%"): return ("number", w, self.named(name, (0, full), rows))
        if op == "&": return ("number", w, self.named(name, (0, min((n for n in (b, d) if n is not None), default=None)), rows))
        if op in ("|", "^"): return ("number", w, self.named(name, (0, None if None in (b, d) else (1 << max(b, d).bit_length()) - 1), rows))
        if op == ">>>":
            if s not in (32, 64, BARE):
                self.bad(f"`>>>` turns a `u32` or `u64`, not `{s}` (write `u32({format_expr(e.lhs)}) >>> {format_expr(e.rhs)}`)")
            bw = 64 if s == 64 else 32
            if c is None or c != d or not (0 <= c <= bw):
                self.bad(f"`>>>` on `u{bw}` requires a constant shift in 0..={bw}")
            self.within((a, b), bw, "what `>>>` turns")
            return ("number", bw, self.named(name, (0, (1 << bw) - 1), rows))
        self.bad(f"no operation `{op}`")

    # the questions

    def definition(self, d):
        self.here, rows = d, []
        if (f := self.circle(d.name)) is not None: self.bad(f"it and `{f}` call each other")
        self.entry = [self.any(p.ty, p.name, rows) for p in d.params]
        self.promised(d.body, dict(zip((p.name for p in d.params), self.entry)), rows, d.ret_ty)
        self.here = None

    def circle(self, name):
        """Another definition that is called from this one, and calls it."""
        reached, new = set(), self.calls[name] - {name}
        while new: reached |= new; new = {g for f in new for g in self.calls[f]} - reached
        return min((f for f in reached - {name} if name in self.calls[f]), default=None)

    def promised(self, e, env, rows, ty):
        """The result, branch by branch."""
        if isinstance(e, P.Block): return self.block(e, env, rows, lambda x, env, rows: self.promised(x, env, rows, ty))
        if isinstance(e, P.IfExpr):
            for known, b in zip(self.split(e.cond, env, rows), (e.then_blk, e.else_blk)): self.promised(b, env, rows + known, ty)
            return
        self.fits(self.value(e, env, rows), ty, rows, "the result")

    def _dnf(self, e, neg=False):
        if isinstance(e, P.Block) and not e.stmts: e = e.tail_expr
        if isinstance(e, P.UnaryExpr) and e.op == "!": return self._dnf(e.expr, not neg)
        if isinstance(e, P.BoolLit): return [[]] if e.value != neg else []
        if isinstance(e, P.BinExpr) and e.op in ("&&", "||"):
            if (e.op == "&&") != neg:
                return [p + q for p in self._dnf(e.lhs, neg) for q in self._dnf(e.rhs, neg)][:32]
            return (self._dnf(e.lhs, neg) + self._dnf(e.rhs, neg))[:32]
        if isinstance(e, P.IfExpr):
            th = self._dnf(e.then_blk, neg)
            el = self._dnf(e.else_blk, neg) if e.else_blk is not None else ([] if not neg else [[]])
            return ([p + q for p in self._dnf(e.cond, False) for q in th] + [p + q for p in self._dnf(e.cond, True) for q in el])[:32]
        if isinstance(e, P.BinExpr) and e.op in COMPARE[:6]:
            flip = {"==": "!=", "!=": "==", "<": ">=", "<=": ">", ">": "<=", ">=": "<"}
            return [[P.BinExpr(flip[e.op] if neg else e.op, e.lhs, e.rhs, e.line)]]
        return [[P.BinExpr("==", e, P.BoolLit(not neg, e.line), e.line)]]

    def _eval_concrete(self, e, cenv, budget):
        if budget[0] <= 0: raise LookupError
        budget[0] -= 1
        if isinstance(e, P.Block):
            sub = dict(cenv)
            for s in e.stmts:
                if not isinstance(s, P.LetStmt): return self._eval_concrete(s.expr, sub, budget)
                sub[s.name] = self._eval_concrete(s.expr, sub, budget)
            return self._eval_concrete(e.tail_expr, sub, budget)
        if isinstance(e, P.IntLit): return e.value
        if isinstance(e, P.BoolLit): return e.value
        if isinstance(e, P.IdentExpr):
            if e.name in cenv: return cenv[e.name]
            return self._eval_concrete(self._const_ast[e.name].expr, {}, budget)
        if isinstance(e, P.RefExpr): return self._eval_concrete(e.expr, cenv, budget)
        if isinstance(e, P.UnaryExpr):
            v = self._eval_concrete(e.expr, cenv, budget)
            if e.op == "!": return not v
            if e.op == "~":
                _, t, _ = self.value(e.expr, self._cur_env, [])
                return ((1 << bits(t)) - 1) - v
            raise LookupError
        if isinstance(e, P.IfExpr):
            return self._eval_concrete(e.then_blk if self._eval_concrete(e.cond, cenv, budget) else e.else_blk, cenv, budget)
        if isinstance(e, P.FieldExpr) and e.field == "len": return len(self._eval_concrete(e.base, cenv, budget))
        if isinstance(e, P.IndexExpr):
            arr, idx = self._eval_concrete(e.base, cenv, budget), self._eval_concrete(e.idx, cenv, budget)
            if not (0 <= idx < len(arr)): raise LookupError
            return arr[idx]
        if isinstance(e, P.SliceExpr):
            arr = self._eval_concrete(e.base, cenv, budget)
            lo = 0 if e.lo is None else self._eval_concrete(e.lo, cenv, budget)
            hi = len(arr) if e.hi is None else self._eval_concrete(e.hi, cenv, budget)
            if not (0 <= lo <= hi <= len(arr)): raise LookupError
            return arr[lo:hi]
        if isinstance(e, P.ListExpr): return [self._eval_concrete(x, cenv, budget) for x in e.elems]
        if isinstance(e, P.CompExpr):
            lo, hi = self._eval_concrete(e.lo, cenv, budget), self._eval_concrete(e.hi, cenv, budget)
            if hi - lo > 1024: raise LookupError
            return [self._eval_concrete(e.body, {**cenv, e.var: k}, budget) for k in range(lo, max(lo, hi))]
        if isinstance(e, P.WithExpr):
            arr = list(self._eval_concrete(e.base, cenv, budget))
            for i, x in e.puts:
                k, v = self._eval_concrete(i, cenv, budget), self._eval_concrete(x, cenv, budget)
                if not (0 <= k < len(arr)): raise LookupError
                arr[k] = v
            return arr
        if isinstance(e, P.CallExpr):
            if isinstance(e.callee, P.FieldExpr) and e.callee.field in INTS:
                arr, off, w = self._eval_concrete(e.callee.base, cenv, budget), self._eval_concrete(e.args[0], cenv, budget), INTS[e.callee.field] // 8
                if not (0 <= off and off + w <= len(arr)): raise LookupError
                return int.from_bytes(bytes(arr[off:off + w]), "little")
            f = e.callee.name
            vs = [self._eval_concrete(a, cenv, budget) for a in e.args]
            if f in self.defs:
                d = self.defs[f]
                return self._eval_concrete(d.body, {p.name: v for p, v in zip(d.params, vs)}, budget)
            if f in INTS: return vs[0] & ((1 << INTS[f]) - 1)
            if f == "bits": return vs[0].bit_length()
            if f == "words":
                b = bytes(vs[0])
                if len(b) % 4: raise LookupError
                return [int.from_bytes(b[k:k + 4], "little") for k in range(0, len(b), 4)]
            if f in ("bytes_of", "le_bytes"):
                n, xs = (4, vs[0]) if f == "bytes_of" else (vs[0], vs[1])
                if any(x < 0 or x >= (1 << (8 * n)) for x in xs): raise LookupError
                return [b for x in xs for b in x.to_bytes(n, "little")]
            raise LookupError
        if isinstance(e, P.BinExpr):
            if e.op == "&&": return self._assert_concrete(e.lhs, cenv, budget) and self._assert_concrete(e.rhs, cenv, budget)
            if e.op == "||": return self._assert_concrete(e.lhs, cenv, budget) or self._assert_concrete(e.rhs, cenv, budget)
            a, b = self._eval_concrete(e.lhs, cenv, budget), self._eval_concrete(e.rhs, cenv, budget)
            if e.op in ("==", "!="): return (a == b) if e.op == "==" else (a != b)
            if e.op in ("<", "<=", ">", ">="): return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[e.op]
            if e.op == "+": return a + b
            if e.op == "-":
                if a < b: raise LookupError
                return a - b
            if e.op == "*": return a * b
            if e.op in ("/", "%"):
                if b <= 0: raise LookupError
                return a // b if e.op == "/" else a % b
            if e.op in ("&", "|", "^"): return {"&": a & b, "|": a | b, "^": a ^ b}[e.op]
            if e.op in ("<<", ">>"): return a << b if e.op == "<<" else a >> b
            _, s, _ = self.value(e.lhs, self._cur_env, [])
            _, t, _ = self.value(e.rhs, self._cur_env, [])
            m = (1 << (64 if s == 64 else 32)) - 1 if e.op == ">>>" else (1 << bits(wider(s, t))) - 1
            if e.op == "+%": return (a + b) & m
            if e.op == "-%": return (a - b) & m
            if e.op == "*%": return (a * b) & m
            if e.op == ">>>":
                bw = 64 if s == 64 else 32
                k = b % bw
                return ((a & m) >> k) | (((a & m) << (bw - k)) & m) if k else (a & m)
        raise LookupError

    def _assert_concrete(self, e, cenv, budget):
        if isinstance(e, P.Block) and not e.stmts: e = e.tail_expr
        if isinstance(e, P.UnaryExpr) and e.op == "!":
            try: return not self._eval_concrete(e.expr, cenv, list(budget))
            except LookupError: return False
        if isinstance(e, P.BinExpr) and e.op in ("&&", "||"):
            return (all if e.op == "&&" else any)(self._assert_concrete(x, cenv, list(budget)) for x in (e.lhs, e.rhs))
        if isinstance(e, P.IfExpr):
            return (self._assert_concrete(e.cond, cenv, list(budget)) and self._assert_concrete(e.then_blk, cenv, list(budget))) or (
                self._assert_concrete(P.UnaryExpr("!", e.cond, e.line), cenv, list(budget))
                and (e.else_blk is not None and self._assert_concrete(e.else_blk, cenv, list(budget)))
            )
        try: return bool(self._eval_concrete(e, cenv, budget))
        except LookupError: return False

    def _holds_all(self, reqs, c, env, call, held):
        cenv = {}
        for p in c.params:
            v = env[p.name]
            if v[0] == "bool": cenv[p.name] = bool(call.get(p.name, 0))
            elif v[0] == "number": cenv[p.name] = call.get(p.name, 0)
            else:
                eb = bits(v[1]) // 8
                n_el = sum(k * (call.get(x, 0) if x else 1) for x, k in v[4].items())
                if n_el < 0 or n_el * eb > 4096: return False
                raw = bytes(held.get((p.name, k), 0) for k in range(n_el * eb))
                cenv[p.name] = [int.from_bytes(raw[k:k + eb], "little") for k in range(0, n_el * eb, eb)]
        for nm in env:
            if nm not in cenv and env[nm][0] == "array":
                n_el = call.get(f"{nm}.len", 0)
                if n_el < 0 or n_el > 4096: return False
                cenv[nm] = [held.get((nm, k), 0) for k in range(n_el)]
        return all(self._assert_concrete(r, cenv, [2000]) for r in reqs)

    def contract(self, c, streams):
        """A call that meets the `requires`: its numbers and lengths, and the bytes that they read. The arrays then have room, each at a place of its own and
        as aligned as may be asked, since all of them together have at most 2^62 bytes. `streams`: what a program reads and writes."""
        self.here, self.reads, self.dyn_reads, rows, asked = None, {}, {}, [], []
        env = {p.name: self.any(p.ty, p.name, rows) for p in c.params}
        env.update({name: self.any(P.TypeRef(P.SliceType(P.TypeRef(P.IntType("u8")))), name, rows) for name in streams})
        self._cur_env = env
        room = number(1 << 62)
        for v in env.values():
            if v[0] == "array": room = plus(room, v[4], -(bits(v[1]) // 8))
        rows.append(room)
        given = {x for v in env.values() if len(v) > 2 for x in v[-1] if x}
        out_names = {p.name for p in c.params if isinstance(p.ty.base, P.RefType) and p.ty.base.mode == "out"}
        reqs = []
        for r in (x for clause in c.contracts if clause.kind == "requires" for x in clause.items):
            if isinstance(r, P.CallExpr) and isinstance(r.callee, P.IdentExpr) and r.callee.name in P.SHARED | {"aligned"}: continue
            if isinstance(r, P.CallExpr) and isinstance(r.callee, P.IdentExpr) and r.callee.name == "disjoint" and len({format_expr(a) for a in r.args[:-1]}) == len(r.args) - 1: continue
            if P.contents_in(r, {p.name for p in c.params if isinstance(p.ty.base, P.RefType) and isinstance(p.ty.base.inner.base, P.SliceType)}) & out_names: self.bad("in `requires`, an `out` array holds nothing at entry")
            rows += self.split(r, env, rows)[0]
            reqs.append(r)
        paths = [[]]
        for r in reqs: paths = [p + q for p in paths for q in self._dnf(r)][:32]
        found_call = held = None
        for path in paths:
            self.reads, self.dyn_reads, b_rows, asked, nonlinear = {}, {}, list(rows), [], False
            for r in path:
                x, y = self.compared(r, env, b_rows) if isinstance(r, P.BinExpr) and r.op in COMPARE[:6] else (TRUTH, TRUTH)
                if (x[0], y[0]) != ("number", "number"):
                    nonlinear = True
                    continue
                if (x[2].keys() | y[2].keys()) - {""} - given - self.reads.keys(): nonlinear = True
                b_rows += self.split(r, env, b_rows)[0]; asked.append((plus(x[2], y[2], -1), r.op))
            call = solution(b_rows)
            if call is None: continue
            if not nonlinear:
                h = None if call is None or not all(compare(row, op, call) for row, op in asked) else self.bytes_read(call)
                if h is not None: found_call, held = call, h; break
            else:
                trials = [call]
                scalar_vars = sorted(x for x in given if not x.endswith(".len"))
                for v in scalar_vars[:4]:
                    base_v = call.get(v, 0)
                    for delta in (1, 2, 3, 4):
                        trials.append({**call, v: base_v + delta})
                for tr in trials:
                    h = self.bytes_read(tr, dyn=True)
                    if h is not None and self._holds_all(reqs, c, env, tr, h):
                        found_call, held = tr, h; break
                if held is not None: break
        if held is None: self.bad("no call is seen to meet its `requires`")
        if c.ret is not None: env["result"] = self.any(c.ret, "result", rows)
        changed = {p.name for p in c.params if isinstance(p.ty.base, P.RefType) and p.ty.base.mode == "mut"}
        for clause in c.contracts:
            self.changed = changed if clause.kind == "ensures" else ()
            for x in clause.items if clause.kind in ("ensures", "decreases", "stack", "reveal") else ():
                if clause.kind == "reveal": self.value(x, env, rows)
                elif clause.kind != "ensures": self.sum(x, env, rows)
                elif isinstance(x, P.BinExpr) and x.op == "==" and (v := self.value(x.lhs, env, rows))[0] == "array":
                    self.alike(x.lhs, v, x.rhs, w := self.value(x.rhs, env, rows))
                    low, high = bounds(plus(v[4], w[4], -1), rows)
                    if (low or 0) > 0 or (0 if high is None else high) < 0: self.bad(f"`{format_expr(x.lhs)}` never has as many elements as `{format_expr(x.rhs)}`")
                else: self.of("bool", x, env, rows)
        self.shown(c)
        return {x: found_call.get(x, 0) for x in given}, held

    def shown(self, c):
        """A caller's trace may depend on a `vartime` result, so what it is said to equal depends on nothing that is kept out of the trace."""
        said = lambda kind: [x for clause in c.contracts if clause.kind == kind for x in clause.items]
        value = next((x.rhs for x in said("ensures") if isinstance(x, P.BinExpr) and x.op == "==" and isinstance(x.lhs, P.IdentExpr) and x.lhs.name == "result"), None)
        if c.ret is None or not _is_trace_type(c.ret) or value is None: return
        revealed = {format_expr(x) for x in said("reveal")}
        kept = {p.name for p in c.params if not _is_trace_type(p.ty)} - revealed
        def look(e):
            if not isinstance(e, P.Block) and format_expr(e) in revealed or isinstance(e, P.FieldExpr) and e.field == "len" and isinstance(e.base, P.IdentExpr): return
            if isinstance(e, P.IdentExpr) and e.name in kept: self.bad(f"the result is marked `vartime`, and it depends on `{e.name}`, which is kept out of the trace")
            for x in parts(e): look(x)
        look(value)

    def bytes_read(self, call, dyn=False):
        """The bytes that this call has where the `requires` read them, {(array, which byte): its value}. None if two reads of one byte differ."""
        held = {}
        items = list(self.reads.items()) + (
            [(nm, (arr, sum(c * (call.get(x, 0) if x else 1) for x, c in idx.items()) * st, n)) for nm, (arr, idx, st, n) in self.dyn_reads.items()]
            if dyn else []
        )
        for name, (array, first, n) in items:
            if first < 0: return None
            for k, b in enumerate(call.get(name, 0).to_bytes(n, "little")):
                if held.setdefault((array, first + k), b) != b: return None
        return held


def check(consts, defs, contract, names, streams=()):
    """Refuse a contract that nobody can choose. `names`: what its author calls the definitions (`f0`) and their arguments (`f0.a0`)."""
    of = None
    def named(m):
        if m[1]: return f"`{names.get(f'{m[2]}.{m[1]}', m[1])}` of `{names.get(m[2], m[2])}`"
        return names.get(f"{of}.{m[0]}" if of and m[0][0] == "a" else m[0], m[0])
    try:
        reader = Reader(consts, defs)
        for d in defs.values(): of = d.name; reader.definition(d)
        of = None; reader.contract(contract, streams)
    except Unfit as x: raise Unfit(re.sub(r"`(a\d+)` of `(f\d+)`|\b[afC]\d+\b", named, str(x))) from None


COMPARE = ("==", "!=", "<", "<=", ">", ">=", "&&", "||")


def compare(row, op, call):
    """Is this sum equal to zero, below it, and so on, for these numbers?"""
    v = sum(c * (call.get(x, 0) if x else 1) for x, c in row.items())
    return {"==": v == 0, "!=": v != 0, "<": v < 0, "<=": v <= 0, ">": v > 0, ">=": v >= 0}[op]


def written(ty): return ty if isinstance(ty, str) else f"u{ty}" if isinstance(ty, int) else format_type(ty)


def hull(all_):
    if all_ and all_[0][0] == "array":
        if any(x[4] != all_[0][4] for x in all_): raise Unfit("the arrays in an array have different lengths")
        return all_[0][:3] + (hull([x[3] for x in all_]), all_[0][4])
    all_ = [x for x in all_ if None in x or x[0] <= x[1]]
    if not all_: return 1, 0
    return None if any(x[0] is None for x in all_) else min(x[0] for x in all_), None if any(x[1] is None for x in all_) else max(x[1] for x in all_)


def parts(e):
    """What an expression is made of."""
    for x in vars(e).values():
        for y in (x if isinstance(x, list) else [x]):
            for z in (y if isinstance(y, tuple) else [y]):
                if hasattr(z, "__dataclass_fields__"): yield z


def inside(e):
    """An expression and all in it."""
    yield e
    for x in parts(e): yield from inside(x)


def text(v):
    """A sum as text (or what an array is called), the same for the same sum."""
    return v if isinstance(v, str) else " + ".join(f"{c} {x}".strip() for x, c in sorted(v.items())) or "0"
