#!/usr/bin/env python3
"""What a specification means, written down as directly as possible.

A number is a natural number. An array is the list of its elements, whatever their width. Every value has a type,
because the types say how wide an operation is:

  - `+`, `-` and `*` are exact, and `a - b` needs `a >= b`;
  - `+%`, `-%`, `*%` and `~` work at the width of their operands, the wider one if they differ. A literal or a
    `nat` has no width of its own and takes the other operand's; where neither has one, it is 64 bits;
  - `x << k` is `x * 2^k` and as exact. `x >>> k` turns the 32 bits of a `u32`;
  - `u8(e)`, `u16(e)`, `u32(e)` and `u64(e)` keep that many low bits of `e`;
  - an array of wider elements given to a definition that takes an array of `u8` is its bytes, the low byte first;
    and a promise about an array may give its elements or its bytes;
  - an `if` or a `select` has the type of both its arms, the wider if they differ;
  - a value that does not fit the type it was declared with has no meaning, and an array has fewer than 2^63
    elements.

No prover and no verifier uses this file. The three translations of a contract (`ode2_ocl.py`, `ExecRead.lean`,
`exec_read.rs`) are compared with it in `test_meaning.py`.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ode2_parse as P

INTS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64}
NAT, BOOL, BARE = "nat", "bool", "literal"          # (the other types: 8, 16, 32, 64 for an integer, ("array", T, N or None))


class NoValue(Exception):
    """The definitions give this expression no value for these arguments."""


def type_of(ty):
    """The type written in the source, without what it says of the trace, alignment or how it is passed."""
    b = ty.base if isinstance(ty, P.TypeRef) else ty
    if isinstance(b, P.PredType): return type_of(b.base)
    if isinstance(b, P.RefType): return type_of(b.inner)
    if isinstance(b, P.IntType): return INTS[b.name]
    if isinstance(b, P.PrimType) and b.name in ("nat", "bool"): return b.name
    if isinstance(b, P.NamedType) and b.name == "usize": return 64
    if isinstance(b, P.ArrayType): return ("array", type_of(b.elem), b.length)
    if isinstance(b, P.SliceType): return ("array", type_of(b.elem), None)
    raise NoValue(f"no values of type {b}")


def wider(a, b):
    """The type of an operation on two numbers, or of what may be either of two values."""
    if isinstance(a, tuple) and isinstance(b, tuple): return ("array", wider(a[1], b[1]), None)
    if isinstance(a, tuple) or isinstance(b, tuple): return a if isinstance(a, tuple) else b
    if isinstance(a, int) and isinstance(b, int): return max(a, b)
    if isinstance(a, int): return a
    if isinstance(b, int): return b
    return NAT if NAT in (a, b) else BARE


def bits(t):
    return t if isinstance(t, int) else 64


def frozen(v):
    """Values and types as a key. The length of an array type is left out: the value has it."""
    if isinstance(v, list): return tuple(map(frozen, v))
    if isinstance(v, tuple): return tuple(map(frozen, v[:2] if v[0] == "array" else v))
    return v


def little(w, elements):
    """The bytes of elements that are `w` bits wide."""
    return [b for x in elements for b in x.to_bytes(w // 8, "little")]


class Meaning:
    """The definitions of one contract text; `call(name, values)` and `value(expression, {name: (type, value)})`."""

    def __init__(self, text, src="<acc>"):
        self.src, self.consts, self.defs, self.contracts, self.known = src, {}, {}, [], {}
        for it in P.parse_ocl(text, src=src).items:
            if isinstance(it, P.ConstDecl):
                self.consts[it.name] = (type_of(it.ty), self.value(it.expr, {})[1])
            elif isinstance(it, P.SpecFnDecl): self.defs[it.name] = it
            elif isinstance(it, P.ContractDecl): self.contracts.append(it)

    def fits(self, t, v, what):
        """`v` as a value of type `t`, or no value at all."""
        if isinstance(t, tuple):
            if not isinstance(v, list): raise NoValue(f"{what} is no array")
            n = None if t[2] is None else self.number(t[2], {})
            if n is not None and len(v) != n: raise NoValue(f"{what} has {len(v)} elements and not {n}")
            for x in v: self.fits(t[1], x, "an element of " + what)
        elif t == BOOL:
            if not isinstance(v, bool): raise NoValue(f"{what} is not true or false")
        elif isinstance(v, (bool, list)) or v < 0 or (isinstance(t, int) and v >> t):
            raise NoValue(f"{what} is not a value of its type")
        return v

    def given(self, t, typed, what):
        """A value where one of type `t` is expected."""
        u, v = typed
        if isinstance(t, tuple) and isinstance(u, tuple) and t[1] == 8 and isinstance(u[1], int) and u[1] > 8: v = little(u[1], v)
        return self.fits(t, v, what)

    def call(self, name, values):
        """The type and the value of the definition `name` for arguments given as (type, value). A definition gives one
        value for one list of arguments, so each is worked out once."""
        key = (name, frozen(values))
        if key not in self.known: self.known[key] = self.worked_out(name, values)
        return self.known[key]

    def worked_out(self, name, values):
        d = self.defs[name]
        env = {p.name: (type_of(p.ty), self.given(type_of(p.ty), v, f"`{p.name}` of `{name}`")) for p, v in zip(d.params, values)}
        for r in d.requires:
            if not self.value(r, env)[1]: raise NoValue(f"`{name}` is used outside its `requires`")
        t = type_of(d.ret_ty)
        return t, self.given(t, self.value(d.body, env), f"the result of `{name}`")

    def number(self, e, env):
        t, v = self.value(e, env)
        if isinstance(v, (bool, list)): raise NoValue("a number was needed")
        return v

    def array(self, e, env):
        t, v = self.value(e, env)
        if not isinstance(v, list): raise NoValue("an array was needed")
        return t, v

    def value(self, e, env):
        """The type and the value of the expression `e`."""
        if isinstance(e, P.Block):
            env = dict(env)
            for s in e.stmts:
                if isinstance(s, P.LetStmt):
                    t, v = self.value(s.expr, env)
                    if s.ty is not None: t = type_of(s.ty); self.fits(t, v, f"`{s.name}`")
                    env[s.name] = (t, v)
                else: return self.value(s.expr, env)
            return self.value(e.tail_expr, env)
        if isinstance(e, P.IntLit): return BARE, e.value
        if isinstance(e, P.BoolLit): return BOOL, bool(e.value)
        if isinstance(e, P.IdentExpr):
            if e.name in env: return env[e.name]
            if e.name in self.consts: return self.consts[e.name]
            raise NoValue(f"nothing is called `{e.name}`")
        if isinstance(e, (P.OldExpr, P.RefExpr)): return self.value(e.expr, env)
        if isinstance(e, P.UnaryExpr):
            t, v = self.value(e.expr, env)
            if e.op == "!": return BOOL, not v
            if e.op == "~": return t, (1 << bits(t)) - 1 - self.fits(bits(t), v, "the operand of `~`")
            raise NoValue(f"no operation `{e.op}`")
        if isinstance(e, P.IfExpr): return self.kind(e, env), self.value(e.then_blk if self.value(e.cond, env)[1] else e.else_blk, env)[1]
        if isinstance(e, P.IndexExpr):
            (t, a), i = self.array(e.base, env), self.number(e.idx, env)
            if i >= len(a): raise NoValue(f"element {i} of {len(a)}")
            return t[1], a[i]
        if isinstance(e, P.SliceExpr):
            t, a = self.array(e.base, env)
            lo = self.number(e.lo, env) if e.lo is not None else 0
            hi = self.number(e.hi, env) if e.hi is not None else len(a)
            if not lo <= hi <= len(a): raise NoValue(f"elements {lo} to {hi} of {len(a)}")
            return ("array", t[1], None), a[lo:hi]
        if isinstance(e, P.FieldExpr) and e.field == "len": return NAT, len(self.array(e.base, env)[1])
        if isinstance(e, P.CompExpr):
            got = [self.value(e.body, {**env, e.var: (NAT, i)}) for i in range(self.number(e.lo, env), self.number(e.hi, env))]
            return ("array", got[0][0] if got else BARE, None), [v for _, v in got]
        if isinstance(e, P.ListExpr):
            got, t = [self.value(x, env) for x in e.elems], BARE
            for u, _ in got: t = wider(t, u)
            return ("array", t, None), [v for _, v in got]
        if isinstance(e, P.WithExpr):
            t, a = self.array(e.base, env); a = list(a)
            for k, v in [(self.number(k, env), self.number(v, env)) for k, v in e.puts]:
                if k >= len(a): raise NoValue(f"element {k} of {len(a)}")
                a[k] = self.fits(t[1], v, "a new element")
            return t, a
        if isinstance(e, P.CallExpr): return self.applied(e, env)
        if isinstance(e, P.BinExpr): return self.operation(e, env)
        raise NoValue(f"no meaning for {type(e).__name__}")

    def kind(self, e, env):
        """The type of `e`, from the types of the names in it alone: an `if` has the type of both its arms."""
        k = lambda x: self.kind(x, env)
        if isinstance(e, P.Block):
            env = dict(env)
            for s in e.stmts:
                if isinstance(s, P.LetStmt): env[s.name] = (type_of(s.ty) if s.ty is not None else self.kind(s.expr, env), None)
            return self.kind(e.tail_expr, env)
        if isinstance(e, P.IntLit): return BARE
        if isinstance(e, P.BoolLit): return BOOL
        if isinstance(e, P.IdentExpr): return (env.get(e.name) or self.consts.get(e.name) or (BARE, None))[0]
        if isinstance(e, (P.OldExpr, P.RefExpr)): return k(e.expr)
        if isinstance(e, P.UnaryExpr): return BOOL if e.op == "!" else k(e.expr)
        if isinstance(e, P.IfExpr): return wider(k(e.then_blk), k(e.else_blk))
        if isinstance(e, P.IndexExpr): return k(e.base)[1]
        if isinstance(e, P.SliceExpr): return ("array", k(e.base)[1], None)
        if isinstance(e, P.FieldExpr): return NAT
        if isinstance(e, P.CompExpr): return ("array", self.kind(e.body, {**env, e.var: (NAT, None)}), None)
        if isinstance(e, P.ListExpr):
            t = BARE
            for x in e.elems: t = wider(t, k(x))
            return ("array", t, None)
        if isinstance(e, P.WithExpr): return k(e.base)
        if isinstance(e, P.CallExpr):
            f = e.callee.name if isinstance(e.callee, P.IdentExpr) else None
            if f in self.defs: return type_of(self.defs[f].ret_ty)
            if f == "select": return wider(k(e.args[1]), k(e.args[2]))
            return {**INTS, "lo": 32, "hi": 32, "counter": 64, "bits": NAT, "words": ("array", 32, None)}.get(f, ("array", 8, None))
        if isinstance(e, P.BinExpr):
            if e.op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"): return BOOL
            return k(e.lhs) if e.op in (">>", "<<") else 32 if e.op == ">>>" else wider(k(e.lhs), k(e.rhs))
        raise NoValue(f"no type for {type(e).__name__}")

    def operation(self, e, env):
        op = e.op
        if op == "&&": return BOOL, bool(self.value(e.lhs, env)[1]) and bool(self.value(e.rhs, env)[1])
        if op == "||": return BOOL, bool(self.value(e.lhs, env)[1]) or bool(self.value(e.rhs, env)[1])
        (s, x), (t, y) = self.value(e.lhs, env), self.value(e.rhs, env)
        if op in ("==", "!="): return BOOL, (x == y) is (op == "==")
        if isinstance(x, (bool, list)) or isinstance(y, (bool, list)): raise NoValue(f"`{op}` of what is no number")
        if op in ("<", "<=", ">", ">="): return BOOL, {"<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y}[op]
        w = wider(s, t)
        if op == "+": return w, x + y
        if op == "*": return w, x * y
        if op == "-":
            if x < y: raise NoValue(f"{x} - {y} is below zero")
            return w, x - y
        if op in ("/", "%"):
            if y == 0: raise NoValue("a division by zero")
            return w, x // y if op == "/" else x % y
        if op == "+%": return w, (x + y) % (1 << bits(w))
        if op == "-%": return w, (x - y) % (1 << bits(w))
        if op == "*%": return w, (x * y) % (1 << bits(w))
        if op == "&": return w, x & y
        if op == "|": return w, x | y
        if op == "^": return w, x ^ y
        if op == ">>": return s, x >> y
        if op == "<<": return s, x << y
        if op == ">>>":
            if y > 32: raise NoValue(f"a turn by {y}")
            self.fits(32, x, "what `>>>` turns")
            return 32, (x >> y | x << (32 - y)) % (1 << 32)
        raise NoValue(f"no operation `{op}`")

    def applied(self, e, env):
        f = e.callee.name if isinstance(e.callee, P.IdentExpr) else None
        if f in self.defs: return self.call(f, [self.value(a, env) for a in e.args])
        if f in INTS and len(e.args) == 1: return INTS[f], self.number(e.args[0], env) % (1 << INTS[f])
        if f == "select": return self.kind(e, env), self.value(e.args[1] if self.value(e.args[0], env)[1] else e.args[2], env)[1]
        if f == "lo": return 32, self.number(e.args[0], env) % (1 << 32)
        if f == "hi": return 32, (self.number(e.args[0], env) >> 32) % (1 << 32)
        if f == "counter": return 64, self.number(e.args[0], env) % (1 << 64)
        if f == "bits": return NAT, self.number(e.args[0], env).bit_length()
        if f == "words":
            b = self.fits(("array", 8, None), self.array(e.args[0], env)[1], "what `words` reads")
            if len(b) % 4: raise NoValue("words of what is not four bytes to a word")
            return ("array", 32, None), [int.from_bytes(bytes(b[i:i + 4]), "little") for i in range(0, len(b), 4)]
        if f in ("bytes_of", "le_bytes"):
            n = 4 if f == "bytes_of" else self.number(e.args[0], env)
            a = self.fits(("array", 8 * n, None), self.array(e.args[-1], env)[1], f"what `{f}` writes out")
            return ("array", 8, None), little(8 * n, a)
        raise NoValue(f"no definition of `{f}`")
