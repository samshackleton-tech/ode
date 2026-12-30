#!/usr/bin/env python3
"""What a specification means, written down as directly as possible.

A number is a natural number. An array is the list of its elements, whatever their width. Every value has a type,
because the types say how wide an operation is:

  - `+`, `-` and `*` are exact, and `a - b` needs `a >= b`;
  - `+%`, `-%`, `*%` and `~` work at the width of their operands, the wider one if they differ. A literal or a
    `nat` has no width of its own and takes the other operand's; where neither has one, it is 64 bits;
  - `x << k` is `x * 2^k` and as exact. `x >>> k` turns the 32 bits of a `u32` or the 64 bits of a `u64`;
  - `u8(e)`, `u16(e)`, `u32(e)` and `u64(e)` keep that many low bits of `e`;
  - the bytes of an array of wider elements are `le_bytes(w, a)`, the low byte of each element first. Giving an array
    to a definition or promising one changes nothing in it;
  - an `if` or a `select` has the type of both its arms, the wider if they differ;
  - a value that does not fit the type it was declared with has no meaning, and an array has fewer than 2^63
    elements.

No prover and no verifier uses this file (`accord eval` takes the types from it). The three translations of a contract (`ode2_acc.py`, `AccordRead.lean`,
`accord_read.rs`) are compared with it in `test_meaning.py`.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ode2_parse as P
from ode_fit import BARE, BOOL, INTS, NAT, Unfit, bits, type_of as _fit_type_of, wider


class NoValue(ValueError):
    """The definitions give this expression no value for these arguments."""


def type_of(ty):
    """The type written in the source, without what it says of the trace, alignment or how it is passed."""
    try:
        return _fit_type_of(ty)
    except Unfit as exc:
        raise NoValue(str(exc)) from None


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
        for it in P.parse_acc(text, src=src).items:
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

    def call(self, name, values):
        """The type and the value of the definition `name` for arguments given as (type, value). A definition gives one
        value for one list of arguments, so each is worked out once."""
        key = (name, frozen(values))
        if key not in self.known: self.known[key] = self.worked_out(name, values)
        return self.known[key]

    def worked_out(self, name, values):
        d = self.defs[name]
        env = {p.name: (type_of(p.ty), self.fits(type_of(p.ty), v[1], f"`{p.name}` of `{name}`")) for p, v in zip(d.params, values)}
        t = type_of(d.ret_ty)
        return t, self.fits(t, self.value(d.body, env)[1], f"the result of `{name}`")

    def number(self, e, env):
        t, v = self.value(e, env)
        if isinstance(v, (bool, list)): raise NoValue("a number was needed")
        return v

    def kept(self, e, env, so=True):
        """Is the promise `e` kept, or (`so` false) the promise that it is not so? `P || Q` is where either is, even if the other has no value."""
        if isinstance(e, P.Block) and not e.stmts: return self.kept(e.tail_expr, env, so)
        if isinstance(e, P.UnaryExpr) and e.op == "!": return self.kept(e.expr, env, not so)
        if isinstance(e, P.BinExpr) and e.op in ("&&", "||"): return (all if (e.op == "&&") == so else any)(self.kept(x, env, so) for x in (e.lhs, e.rhs))
        if isinstance(e, P.IfExpr): return self.kept(e.cond, env) and self.kept(e.then_blk, env, so) or self.kept(e.cond, env, False) and self.kept(e.else_blk, env, so)
        try: return self.value(e, env)[1] is so
        except NoValue: return False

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
            if isinstance(t[1], tuple): t = self.kind(e, env)
            for k, v in [(self.number(k, env), self.value(v, env)[1] if isinstance(t[1], tuple) else self.number(v, env)) for k, v in e.puts]:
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
        if isinstance(e, P.WithExpr):                                    # (arrays in an array have one type, as in a list: the widest)
            t = k(e.base)
            for _, v in e.puts if isinstance(t[1], tuple) else (): t = ("array", wider(t[1], k(v)), t[2])
            return t
        if isinstance(e, P.CallExpr):
            if isinstance(e.callee, P.FieldExpr) and e.callee.field in INTS:
                return INTS[e.callee.field]
            f = e.callee.name if isinstance(e.callee, P.IdentExpr) else None
            if f in self.defs: return type_of(self.defs[f].ret_ty)
            if f == "select": return wider(k(e.args[1]), k(e.args[2]))
            return {**INTS, "bits": NAT, "words": ("array", 32, None)}.get(f, ("array", 8, None))
        if isinstance(e, P.BinExpr):
            if e.op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"): return BOOL
            return k(e.lhs) if e.op in (">>", "<<") else (64 if k(e.lhs) == 64 else 32) if e.op == ">>>" else wider(k(e.lhs), k(e.rhs))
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
            if s not in (32, 64, BARE): raise NoValue(f"`>>>` turns a u32 or u64, not {s}")
            bw = 64 if s == 64 else 32
            if y > bw: raise NoValue(f"a turn by {y}")
            self.fits(bw, x, "what `>>>` turns")
            return bw, x if y in (0, bw) else ((x >> y) | (x << (bw - y))) % (1 << bw)
        raise NoValue(f"no operation `{op}`")

    def applied(self, e, env):
        if isinstance(e.callee, P.FieldExpr) and e.callee.field in INTS and len(e.args) == 1:
            w = INTS[e.callee.field]
            nb = w // 8
            t, a = self.array(e.callee.base, env)
            bs = little(t[1], a) if isinstance(t[1], int) and t[1] > 8 else a
            off = self.number(e.args[0], env)
            if off + nb > len(bs): raise NoValue(f"bytes {off}..{off + nb} of {len(bs)}")
            return w, int.from_bytes(bytes(bs[off:off + nb]), "little")
        f = e.callee.name if isinstance(e.callee, P.IdentExpr) else None
        if f in self.defs: return self.call(f, [self.value(a, env) for a in e.args])
        if f in INTS and len(e.args) == 1: return INTS[f], self.number(e.args[0], env) % (1 << INTS[f])
        if f == "select": return self.kind(e, env), self.value(e.args[1] if self.value(e.args[0], env)[1] else e.args[2], env)[1]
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
