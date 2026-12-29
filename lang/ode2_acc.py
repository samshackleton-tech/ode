#!/usr/bin/env python3
"""Pure Ode 2.0 `.acc` contract parser, AST-to-spec-tuple bridge, and printer.

Uses `ode2_parse` as the SINGLE parser for both `.ode` programs and `.acc` contracts (TOOWTDI).
Zero pre-2.0 syntax (`def`, `number`, `word`, `counter`, `layout`, `sequence`, `trace depends on`,
`returns`, single-`=` `ensures`, `if ... then ... else`) is accepted or produced here.
"""
import re

from ode2_parse import (
    parse_acc, parse_ode2_expr, Ode2ParseErr, NAMELESS, ConstDecl, SpecFnDecl,
    ContractDecl, TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType, Block, LetStmt,
    ExprStmt, IntLit, BoolLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr, FieldExpr, IfExpr,
    CompExpr, ListExpr, WithExpr, RefExpr, OldExpr,
)
from ode2_proto import eval_const_int
from ode2_type import (
    INT_BITS, INT_BYTES, _is_trace_type, Ode2TypeErr, contract_interval, check_element_type, promised_part,
    settle_array_parts, split_conj_clauses, LIT, NAT, BOOL, value_type, wider, Types,
)


class AccErr(ValueError):
    """Error parsing or translating an Ode 2.0 `.acc` contract."""


def _is_word_array_type(ty):
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, RefType):
        b = b.inner.base
    return isinstance(b, ArrayType) and isinstance(b.elem.base, IntType) and b.elem.base.name == "u32"


def _array_elem_bytes(ty):
    if ty is None:
        return 1
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, RefType):
        b = b.inner.base
    if isinstance(b, (ArrayType, SliceType)):
        eb = b.elem.base
        if isinstance(eb, PredType):
            eb = eb.base
        if isinstance(eb, IntType):
            return INT_BYTES[eb.name]
    return 1


# --- From typed expressions to the expressions the verifiers read ---

def _pack_width(t):
    """Byte width of a byte-packed array's elements (`[N]u16` -> 2, `[N]u64` -> 8), or None.
    `[N]u8` and `[N]u32` are never byte-packed: bytes are lists of 8-bit integers and 32-bit
    arrays are lists of 32-bit integers."""
    if isinstance(t, tuple) and t[1] in (16, 64):
        return t[1] // 8
    return None


class Terms(Types):
    """Direct lowering from typed Accord expressions to verifier S-expressions.

    All scalar values are integers (with explicit width-stamped modular ops `+32`, `-32`,
    `*32`, `>>>32`, `>>32`, `+64`, `-64`, `*%`, `>>>`). Array packing follows a single rule:
    `[N]u16` and `[N]u64` are byte-packed (`le_bytes(2/8, ...)`); `[N]u8` and `[N]u32` are
    lists of integers.
    """

    def __init__(self, consts=None, const_types=None, fns=None, old=False):
        super().__init__(consts, const_types, fns)
        self.old = old

    @staticmethod
    def fresh(env, k=0):
        """A name that no name in scope has (the same in all three translators)."""
        nm = f"v_{len(env) + k}"
        while nm in env:
            nm += "_"
        return nm

    @staticmethod
    def _packed_in(env):
        return frozenset(k for k, v in env.items() if _pack_width(v[0]) is not None)

    def _is_packed(self, pvs, e):
        if isinstance(e, IdentExpr):
            return e.name in pvs
        if isinstance(e, (OldExpr, RefExpr)):
            return self._is_packed(pvs, e.expr)
        if isinstance(e, (SliceExpr, WithExpr)):
            return self._is_packed(pvs, e.base)
        if isinstance(e, IfExpr):
            return self._is_packed(pvs, e.then_blk) or self._is_packed(pvs, e.else_blk)
        if isinstance(e, Block):
            cur = set(pvs)
            for st in e.stmts:
                if isinstance(st, LetStmt):
                    p = (_pack_width(value_type(st.ty, self.consts)) is not None) if st.ty else self._is_packed(cur, st.expr)
                    cur.add(st.name) if p else cur.discard(st.name)
                elif e.tail_expr is None:
                    return self._is_packed(cur, st.expr)
            return self._is_packed(cur, e.tail_expr) if e.tail_expr is not None else False
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
            nm = e.callee.name
            if nm in self.fns:
                return _pack_width(self.fns[nm][1]) is not None
        return False

    def _packed_width(self, env, pvs, e):
        return _pack_width(self.type_of(e, env)) if self._is_packed(pvs, e) else None

    @staticmethod
    def adapt_arr(want, have, have_packed, x):
        if isinstance(want, tuple) and isinstance(have, tuple):
            pw_w = _pack_width(want)
            pw_h = _pack_width(have) if have_packed else None
            if pw_w is not None and pw_h is None:
                return ("call", "le_bytes", [("num", pw_w), x])
            if pw_w != pw_h:
                hint = f": the bytes of this one are `le_bytes({pw_h}, ...)`" if want[1] == 8 and pw_h is not None else ""
                raise AccErr("an array of elements of another width is needed here" + hint)
        return x

    def fits_u64(self, e, env):
        """True when `e` is syntactically bounded below `2^64` (so `u64(e)` is an identity without relying on unchecked annotations)."""
        if isinstance(e, IntLit):
            return e.value < (1 << 64)
        if isinstance(e, BoolLit):
            return True
        if isinstance(e, (OldExpr, RefExpr)):
            return self.fits_u64(e.expr, env)
        if isinstance(e, Block) and not e.stmts and e.tail_expr is not None:
            return self.fits_u64(e.tail_expr, env)
        if isinstance(e, IdentExpr):
            if e.name in self.consts and e.name not in env:
                return self.consts[e.name] < (1 << 64)
            return False
        if isinstance(e, IndexExpr):
            t = self.type_of(e.base, env)
            return isinstance(t, tuple) and ((isinstance(t[1], int) and t[1] <= 64) or t[1] == BOOL)
        if isinstance(e, FieldExpr):
            return e.field == "len"
        if isinstance(e, BinExpr):
            return e.op in ("+%", "-%", "*%", ">>>")
        if isinstance(e, CallExpr):
            return (e.callee.name if isinstance(e.callee, IdentExpr) else e.callee.field) in ("u8", "u16", "u32", "u64", "lo", "hi", "counter")
        return False

    def element_of(self, x, n, i, env):
        """Element `i` of an array held as its bytes, `n` for each."""
        return self.bytes_at(x, n, ("num", n * i[1]) if i[0] == "num" else ("bin", "*", ("num", n), i), env)

    def bytes_at(self, x, n, i, env):
        """The number that `n` bytes of `x` make, from byte `i` on, the low byte first."""
        base = x if x[0] == "name" else ("name", self.fresh(env))
        at = [("num", i[1] + j) if i[0] == "num" else ("bin", "+", i, ("num", j)) if j else i for j in range(n)]
        s = ("index", base, at[0])
        for j in range(1, n):
            s = ("bin", "+", s, ("bin", "*", ("num", 256 ** j), ("index", base, at[j])))
        return s if base is x else ("let", base[1], x, s)

    def with_bytes(self, x, n, puts, env):
        """An array held as its bytes, with some of its elements replaced: each by the bytes of the new one."""
        lets, out = [], []
        for k, v in puts:
            if v[0] not in ("num", "name"):
                lets.append((self.fresh(env, len(lets)), v))
                v = ("name", lets[-1][0])
            for j in range(n):
                at = ("num", n * k[1] + j) if k[0] == "num" else ("bin", "+", ("bin", "*", ("num", n), k), ("num", j))
                out.append((at, ("bin", "%", ("bin", "/", v, ("num", 256 ** j)), ("num", 256))))
        x = ("with", x, out)
        for nm, v in reversed(lets):
            x = ("let", nm, v, x)
        return x

    # A truth value is the number 1 or 0 wherever it is a value: given, bound, returned, compared or in an array.
    # What an `if` asks is a test: `test` reads an expression as one, and `lower` reads it as a value.
    TESTS = frozenset(("==", "!=", "<", "<=", ">", ">=", "&&", "||"))
    YES, NO = ("bin", "==", ("num", 0), ("num", 0)), ("bin", "==", ("num", 0), ("num", 1))

    def test(self, e, env, pvs):
        """The condition that `e`, which is true or false, is true."""
        if isinstance(e, BoolLit):
            return self.YES if e.value else self.NO
        if isinstance(e, UnaryExpr) and e.op == "!":
            return ("ifx", self.test(e.expr, env, pvs), self.NO, self.YES)
        if isinstance(e, BinExpr) and e.op == "&&":
            return ("ifx", self.test(e.lhs, env, pvs), self.test(e.rhs, env, pvs), self.NO)
        if isinstance(e, BinExpr) and e.op == "||":
            return ("ifx", self.test(e.lhs, env, pvs), self.YES, self.test(e.rhs, env, pvs))
        if isinstance(e, BinExpr) and e.op in self.TESTS:
            return ("bin", e.op, self.lower_p(e.lhs, env, pvs), self.lower_p(e.rhs, env, pvs))
        return ("bin", "!=", self.lower_p(e, env, pvs), ("num", 0))

    def fact(self, e, env):
        """What a clause says: tests, with `&&` and `||` between them left as they are."""
        if isinstance(e, BinExpr) and e.op in ("&&", "||"):
            return ("bin", e.op, self.fact(e.lhs, env), self.fact(e.rhs, env))
        return self.test(e, env, self._packed_in(env))

    def lower(self, e, env, want=None):
        return self.lower_p(e, env, self._packed_in(env), want)

    def lower_p(self, e, env, pvs, want=None):
        """Lower a typed Accord expression `e` directly into verifier tuple AST."""
        if isinstance(e, IntLit):
            return ("num", e.value)
        if isinstance(e, BoolLit):
            return ("num", 1 if e.value else 0)
        if isinstance(e, IdentExpr):
            if e.name in env:
                return self.adapt_arr(want, env[e.name][0], e.name in pvs, ("name", e.name))
            return ("name", e.name)
        if isinstance(e, OldExpr):
            if not self.old:
                raise AccErr("`old(...)` stands only in an `ensures` of a function with a `mut` array, on the right of `==`: `ensures b == f(old(b))`")
            return self.lower_p(e.expr, env, pvs, want)
        if isinstance(e, RefExpr):
            return self.lower_p(e.expr, env, pvs, want)
        if isinstance(e, Block):
            return self.block_p(e, env, pvs, want)
        t = self.type_of(e, env)
        if isinstance(e, UnaryExpr) and e.op == "!" or isinstance(e, BinExpr) and e.op in self.TESTS:
            return ("ifx", self.test(e, env, pvs), ("num", 1), ("num", 0))
        if isinstance(e, UnaryExpr):
            if e.op == "~":
                w = t if isinstance(t, int) else 64
                return ("bin", "^", ("num", (1 << w) - 1), self.lower_p(e.expr, env, pvs, None))
            raise AccErr(f"unsupported unary op {e.op!r} in spec expression")
        if isinstance(e, BinExpr):
            return self.operation(e, env, pvs, t)
        if isinstance(e, FieldExpr):
            if e.field != "len":
                return ("field", self.lower_p(e.base, env, pvs, None), e.field)
            if isinstance(e.base, IdentExpr) and e.base.name in env and env[e.base.name][1] is not None:
                return ("name", env[e.base.name][1])
            u = self.type_of(e.base, env)
            if isinstance(u, tuple) and u[2] is not None:
                return ("num", u[2])
            x = self.lower_p(e.base, env, pvs, None)
            n = ("call", "len", [x])
            pw = self._packed_width(env, pvs, e.base)
            return ("bin", "/", n, ("num", pw)) if pw else n
        if isinstance(e, IndexExpr):
            x = self.lower_p(e.base, env, pvs, None)
            idx = self.lower_p(e.idx, env, pvs, None)
            pw = self._packed_width(env, pvs, e.base)
            return self.element_of(x, pw, idx, env) if pw else ("index", x, idx)
        if isinstance(e, SliceExpr):
            u = self.type_of(e.base, env)
            x = self.lower_p(e.base, env, pvs, None)
            lo = self.lower_p(e.lo, env, pvs, None) if e.lo else ("num", 0)
            hi = self.lower_p(e.hi, env, pvs, None) if e.hi else self.lower_p(FieldExpr(e.base, "len"), env, pvs, None)
            pw = self._packed_width(env, pvs, e.base)
            if pw:
                lo, hi = (("num", pw * y[1]) if y[0] == "num" else ("bin", "*", ("num", pw), y) for y in (lo, hi))
            return self.adapt_arr(want, u, pw is not None, ("slice", x, lo, hi))
        if isinstance(e, CallExpr):
            return self.call(e, env, pvs, t, want)
        if isinstance(e, IfExpr):
            lc = self.test(e.cond, env, pvs)
            arm_want = want if want is not None else (t if isinstance(t, tuple) and (self._is_packed(pvs, e.then_blk) or self._is_packed(pvs, e.else_blk)) else None)
            a = self.lower_p(e.then_blk, env, pvs, arm_want)
            b = self.lower_p(e.else_blk, env, pvs, arm_want)
            return ("ifx", lc, a, b)
        if isinstance(e, CompExpr):
            inner = {**env, e.var: (NAT, None)}
            raw = ("each", self.lower_p(e.body, inner, pvs - {e.var}, None), e.var, self.lower_p(e.lo, env, pvs, None), self.lower_p(e.hi, env, pvs, None))
            pw = _pack_width(want)
            return ("call", "le_bytes", [("num", pw), raw]) if pw else raw
        if isinstance(e, ListExpr):
            raw = ("list", [self.lower_p(x, env, pvs, None) for x in e.elems])
            pw = _pack_width(want)
            return ("call", "le_bytes", [("num", pw), raw]) if pw else raw
        if isinstance(e, WithExpr):
            u = self.type_of(e.base, env)
            x = self.lower_p(e.base, env, pvs, None)
            puts = [(self.lower_p(k, env, pvs, None), self.lower_p(v, env, pvs, None)) for k, v in e.puts]
            pw = self._packed_width(env, pvs, e.base)
            res = self.with_bytes(x, pw, puts, env) if pw else ("with", x, puts)
            return self.adapt_arr(want, u, pw is not None, res)
        raise AccErr(f"unsupported Ode 2.0 spec expression `{type(e).__name__}`")

    def operation(self, e, env, pvs, t):
        op = e.op
        l, r = self.lower_p(e.lhs, env, pvs, None), self.lower_p(e.rhs, env, pvs, None)
        if op == "+%":
            if t == 32:
                return ("bin", "+32", l, r)
            if t == 64 or not isinstance(t, int):
                return ("bin", "+64", l, r)
            return ("bin", "%", ("bin", "+", l, r), ("num", 1 << t))
        if op == "-%":
            if t == 32:
                return ("bin", "-32", l, r)
            if t == 64 or not isinstance(t, int):
                return ("bin", "-64", l, r)
            m = ("num", 1 << t)
            return ("bin", "%", ("bin", "-", ("bin", "+", l, m), ("bin", "%", r, m)), m)
        if op == "*%":
            if t == 32:
                return ("bin", "*32", l, r)
            if t == 64 or not isinstance(t, int):
                return ("bin", "*%", l, r)
            return ("bin", "%", ("bin", "*", l, r), ("num", 1 << t))
        if op == ">>>":
            if t == 32:
                return ("bin", ">>>32", l, r)
            if t == 64:
                return ("bin", ">>>", l, r)
            raise ValueError("`>>>` turns a `u32` or `u64`")
        if op == ">>":
            k = eval_const_int(e.rhs, self.consts)
            if k is not None:
                if t == 32 and 0 <= k < 32:
                    return ("bin", ">>32", l, ("num", k))
                if 0 <= k <= 64:
                    return ("bin", "/", l, ("num", 1 << k))
            return ("bin", op, l, r)
        if op == "<<":
            k = eval_const_int(e.rhs, self.consts)
            if k is not None and 0 <= k <= 64:
                return ("bin", "*", l, ("num", 1 << k))
            return ("bin", op, l, r)
        return ("bin", op, l, r)

    def call(self, e, env, pvs, t, want):
        if isinstance(e.callee, FieldExpr) and e.callee.field in ("u16", "u32", "u64") and len(e.args) == 1:
            a = whole = e.callee.base
            while isinstance(whole, (SliceExpr, OldExpr, RefExpr)): whole = whole.base if isinstance(whole, SliceExpr) else whole.expr
            untyped = isinstance(whole, IdentExpr) and whole.name not in env and whole.name not in self.consts     # (a name in a proof)
            if not untyped and (not isinstance(u := self.type_of(a, env), tuple) or u[1] != 8):
                raise AccErr(f"`{format_expr(e)}` reads an array of bytes, and `{format_expr(a)}` is none")
            return self.bytes_at(self.lower_p(a, env, pvs, None), INT_BYTES[e.callee.field], self.lower_p(e.args[0], env, pvs, None), env)
        if not isinstance(e.callee, IdentExpr):
            raise AccErr(f"unsupported call target `{e.callee}` in spec expression")
        nm, args = e.callee.name, e.args
        if nm in ("u8", "u16") and len(args) == 1:
            return ("bin", "%", self.lower_p(args[0], env, pvs, None), ("num", 1 << INT_BITS[nm]))
        if nm == "u32" and len(args) == 1:
            a = args[0]
            if isinstance(a, BinExpr) and a.op == "<<" and (k := eval_const_int(a.rhs, self.consts)) is not None and 0 <= k < 32:
                return ("bin", "*32", self.lower_p(a.lhs, env, pvs, None), ("num", 1 << k))
            return ("call", "word", [self.lower_p(a, env, pvs, None)])
        if nm == "u64" and len(args) == 1:
            x = self.lower_p(args[0], env, pvs, None)
            return x if self.fits_u64(args[0], env) else ("call", "counter", [x])
        if nm in ("word", "lo", "hi", "counter", "words", "bytes_of") and len(args) == 1:
            res = ("call", nm, [self.lower_p(args[0], env, pvs, None)])
            return self.adapt_arr(want, t, False, res) if nm in ("words", "bytes_of") else res
        if nm == "le_bytes" and len(args) == 2:
            n = eval_const_int(args[0], self.consts)
            pw = self._packed_width(env, pvs, args[1])
            if pw is not None:
                if n is None:
                    raise AccErr("`le_bytes` width must be a constant")
                if n == pw:
                    res = self.lower_p(args[1], env, pvs, None)
                else:
                    raise AccErr("`le_bytes` width does not match byte-packed array")
            else:
                res = ("call", nm, [self.lower_p(args[0], env, pvs, None), self.lower_p(args[1], env, pvs, None)])
            return self.adapt_arr(want, ("array", 8, None), False, res)
        if nm == "bits":
            return ("call", nm, [self.lower_p(a, env, pvs, None) for a in args])
        if nm in self.fns and len(self.fns[nm][0]) == len(args):
            ps, rt = self.fns[nm]
            xs = [self.lower_p(a, env, pvs, p if isinstance(p, tuple) else None) for a, p in zip(args, ps)]
            return self.adapt_arr(want, rt, _pack_width(rt) is not None, ("call", nm, xs))
        if nm == "select":
            raise AccErr("`select` is an operation of code: here write `if c { a } else { b }`")
        return ("call", nm, [self.lower_p(a, env, pvs, None) for a in args])

    def statements(self, blk, env, want):
        return self.statements_p(blk, env, self._packed_in(env), want)

    def statements_p(self, blk, env, pvs, want):
        """The `let`s of a block as `('set', name, value)`, then its lowered tail expression."""
        env, pvs, sets = dict(env), frozenset(pvs), []
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                vt = value_type(st.ty, self.consts) if st.ty else self.type_of(st.expr, env)
                w = vt if (st.ty and isinstance(vt, tuple)) else None
                x = self.lower_p(st.expr, env, pvs, w)
                vp = (_pack_width(vt) is not None) if st.ty else self._is_packed(pvs, st.expr)
                sets.append(("set", st.name, x))
                env[st.name] = (vt, None)
                pvs = (pvs | {st.name}) if vp else (pvs - {st.name})
            elif blk.tail_expr is None:
                return sets, self.lower_p(st.expr, env, pvs, want)
        return sets, self.lower_p(blk.tail_expr, env, pvs, want)

    def block_p(self, blk, env, pvs, want):
        sets, x = self.statements_p(blk, env, pvs, want)
        for _, nm, v in reversed(sets):
            x = ("let", nm, v, x)
        return x


def _emit_scalar_req_tuples(var_name, ty, consts, asks):
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PredType):
        _emit_scalar_req_tuples(var_name, b.base, consts, asks)
        for part in split_conj_clauses([b.pred]):
            p_t = Terms(consts).fact(part, {b.var: (value_type(b.base, consts), None)})
            asks.append(_rename_tuple_var(p_t, b.var, var_name))
        return
    if isinstance(b, PrimType) and b.name == "bool":
        asks.append(("bin", "<", ("name", var_name), ("num", 2)))
        return
    if isinstance(b, IntType):
        bits = INT_BITS[b.name]
        hi = eval_const_int(b.hi, consts) if b.hi is not None else None
        if bits < 64 and (hi is None or hi + int(b.inclusive) > 1 << bits):
            asks.append(("bin", "<", ("name", var_name), ("num", 1 << bits)))
        if b.lo is not None:
            lo_t = Terms(consts).lower(b.lo, {})
            if lo_t != ("num", 0):
                asks.append(("bin", ">=", ("name", var_name), lo_t))
        if b.hi is not None:
            hi_t = Terms(consts).lower(b.hi, {})
            op = "<=" if b.inclusive else "<"
            asks.append(("bin", op, ("name", var_name), hi_t))


def _rename_tuple_var(e, old, new):
    if not isinstance(e, tuple) or old == new:
        return e
    if e[0] == "name":
        return ("name", new) if e[1] == old else e
    if e[0] == "call":
        return ("call", e[1], [_rename_tuple_var(a, old, new) for a in e[2]])
    if e[0] == "let":
        # ("let", binder, val_expr, body_expr)
        v = e[1]
        val_r = _rename_tuple_var(e[2], old, new)
        if v == old:
            return ("let", v, val_r, e[3])
        if v == new:
            fresh = f"__r_{v}"
            body_a = _rename_tuple_var(e[3], v, fresh)
            return ("let", fresh, val_r, _rename_tuple_var(body_a, old, new))
        return ("let", v, val_r, _rename_tuple_var(e[3], old, new))
    if e[0] == "each":
        v = e[2]
        lo_r = _rename_tuple_var(e[3], old, new)
        hi_r = _rename_tuple_var(e[4], old, new)
        if v == old:
            return ("each", e[1], v, lo_r, hi_r)
        if v == new:
            fresh = f"__r_{v}"
            body_a = _rename_tuple_var(e[1], v, fresh)
            return ("each", _rename_tuple_var(body_a, old, new), fresh, lo_r, hi_r)
        return ("each", _rename_tuple_var(e[1], old, new), v, lo_r, hi_r)
    if e[0] == "list":
        return ("list", [_rename_tuple_var(x, old, new) for x in e[1]])
    if e[0] == "with":
        return ("with", _rename_tuple_var(e[1], old, new),
                [(_rename_tuple_var(k, old, new), _rename_tuple_var(v, old, new)) for k, v in e[2]])
    return tuple(_rename_tuple_var(x, old, new) for x in e)


def _is_triv_true(e):
    return (
        isinstance(e, BinExpr)
        and e.op == "=="
        and isinstance(e.lhs, IntLit)
        and isinstance(e.rhs, IntLit)
        and e.lhs.value == e.rhs.value
    )


def _mk_and(a, b, line=0):
    if _is_triv_true(a):
        return b
    if _is_triv_true(b):
        return a
    return BinExpr("&&", a, b, line=line)


def _block_single_expr(blk, err_cls, src, line):
    if isinstance(blk, IfExpr):
        return blk
    if isinstance(blk, Block) and not blk.stmts and blk.tail_expr is not None:
        return blk.tail_expr
    raise err_cls(f"{src}: line {line}: conditional assertion branch must be a single boolean expression")


def desugar_prop_expr(e, bool_names=(), err_cls=AccErr, src="<acc>"):
    """Desugar a boolean assertion (`&&`, `||`, `!`, `!=`, `if c { P } else { Q }`, comparisons,
    `true`/`false`, bare bool var) into pure `&&`/`||`/(`==`, `<`, `<=`, `>`, `>=`) AST."""
    ln = getattr(e, "line", 0)
    if isinstance(e, BoolLit):
        if e.value:
            return BinExpr("==", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
        return BinExpr("<", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
    if isinstance(e, UnaryExpr) and e.op == "!":
        return negate_prop_expr(e.expr, bool_names=bool_names, err_cls=err_cls, src=src)
    if isinstance(e, BinExpr):
        if e.op == "&&":
            return _mk_and(
                desugar_prop_expr(e.lhs, bool_names=bool_names, err_cls=err_cls, src=src),
                desugar_prop_expr(e.rhs, bool_names=bool_names, err_cls=err_cls, src=src),
                line=ln,
            )
        if e.op == "||":
            return BinExpr(
                "||",
                desugar_prop_expr(e.lhs, bool_names=bool_names, err_cls=err_cls, src=src),
                desugar_prop_expr(e.rhs, bool_names=bool_names, err_cls=err_cls, src=src),
                line=ln,
            )
        if e.op == "!=":
            return BinExpr(
                "||",
                BinExpr("<", e.lhs, e.rhs, line=ln),
                BinExpr(">", e.lhs, e.rhs, line=ln),
                line=ln,
            )
        if e.op in ("==", "<", "<=", ">", ">="):
            return e
        raise err_cls(f"{src}: line {ln}: expected a boolean comparison or logical expression, not `{format_expr(e)}`")
    if isinstance(e, IfExpr):
        c_pos = desugar_prop_expr(e.cond, bool_names=bool_names, err_cls=err_cls, src=src)
        c_neg = negate_prop_expr(e.cond, bool_names=bool_names, err_cls=err_cls, src=src)
        t_e = desugar_prop_expr(_block_single_expr(e.then_blk, err_cls, src, ln), bool_names=bool_names, err_cls=err_cls, src=src)
        if e.else_blk is None:
            e_e = BinExpr("==", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
        else:
            e_e = desugar_prop_expr(_block_single_expr(e.else_blk, err_cls, src, ln), bool_names=bool_names, err_cls=err_cls, src=src)
        return BinExpr("||", _mk_and(c_pos, t_e, line=ln), _mk_and(c_neg, e_e, line=ln), line=ln)
    if isinstance(e, IdentExpr) and e.name in bool_names:
        return BinExpr("==", e, IntLit(1, line=ln), line=ln)
    raise err_cls(f"{src}: line {ln}: expected a boolean assertion, not `{format_expr(e)}`")


def negate_prop_expr(e, bool_names=(), err_cls=AccErr, src="<acc>"):
    """Exact logical negation of a boolean assertion into pure `&&`/`||`/comparisons."""
    ln = getattr(e, "line", 0)
    if isinstance(e, BoolLit):
        if e.value:
            return BinExpr("<", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
        return BinExpr("==", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
    if isinstance(e, UnaryExpr) and e.op == "!":
        return desugar_prop_expr(e.expr, bool_names=bool_names, err_cls=err_cls, src=src)
    if isinstance(e, BinExpr):
        if e.op == "&&":
            return BinExpr(
                "||",
                negate_prop_expr(e.lhs, bool_names=bool_names, err_cls=err_cls, src=src),
                negate_prop_expr(e.rhs, bool_names=bool_names, err_cls=err_cls, src=src),
                line=ln,
            )
        if e.op == "||":
            return _mk_and(
                negate_prop_expr(e.lhs, bool_names=bool_names, err_cls=err_cls, src=src),
                negate_prop_expr(e.rhs, bool_names=bool_names, err_cls=err_cls, src=src),
                line=ln,
            )
        if e.op == "==":
            return BinExpr("||", BinExpr("<", e.lhs, e.rhs, line=ln), BinExpr(">", e.lhs, e.rhs, line=ln), line=ln)
        if e.op == "!=":
            return BinExpr("==", e.lhs, e.rhs, line=ln)
        flip = {"<": ">=", "<=": ">", ">": "<=", ">=": "<"}
        if e.op in flip:
            return BinExpr(flip[e.op], e.lhs, e.rhs, line=ln)
        raise err_cls(f"{src}: line {ln}: cannot negate `{format_expr(e)}` as a boolean assertion")
    if isinstance(e, IfExpr):
        c_pos = desugar_prop_expr(e.cond, bool_names=bool_names, err_cls=err_cls, src=src)
        c_neg = negate_prop_expr(e.cond, bool_names=bool_names, err_cls=err_cls, src=src)
        t_n = negate_prop_expr(_block_single_expr(e.then_blk, err_cls, src, ln), bool_names=bool_names, err_cls=err_cls, src=src)
        if e.else_blk is None:
            e_n = BinExpr("<", IntLit(0, line=ln), IntLit(0, line=ln), line=ln)
        else:
            e_n = negate_prop_expr(_block_single_expr(e.else_blk, err_cls, src, ln), bool_names=bool_names, err_cls=err_cls, src=src)
        return BinExpr("||", _mk_and(c_pos, t_n, line=ln), _mk_and(c_neg, e_n, line=ln), line=ln)
    if isinstance(e, IdentExpr) and e.name in bool_names:
        return BinExpr("==", e, IntLit(0, line=ln), line=ln)
    raise err_cls(f"{src}: line {ln}: cannot negate `{format_expr(e)}` as a boolean assertion")


def _within(e):
    """An expression and all that is in it, from left to right."""
    return [e, *(x for part in e for x in _within(part))] if isinstance(e, (tuple, list)) else []


def _contract_decl_to_dict(cd, consts, const_types=None, fns=None):
    """Translate an Ode 2.0 `ContractDecl` into `kcheck/ode.py`'s internal contract dict."""
    args = []
    asks = []
    aligns = []
    disjoint = []
    leaves = []
    post_facts = []
    returns = None
    result_name = None
    result_dep = None
    ret_from, ret_below = contract_interval(cd.ret, consts, 'contract result') if cd.ret else (0, None)
    stack = None
    needs = []
    decreases = None
    trace = []
    trace_exprs = []
    slice_len_map = {}
    ref_params = []
    out_caps = set()
    mut_caps = set()
    at_entry, at_return = set(), set()     # the arrays, known by their bytes, of which a bound may be said there
    cap_byte_lens = {}
    cap_elem_bytes = {}
    out_bounds = []
    reg_bounds = []

    for p in cd.params:
        b = p.ty.base
        if not isinstance(b, RefType) and isinstance(b, (ArrayType, SliceType)):
            p.ty = TypeRef(base=RefType(mode="ref", inner=p.ty, line=p.line), line=p.line)
            b = p.ty.base
        if isinstance(b, RefType):
            check_element_type(b, f'contract parameter `{p.name}`')
            ib = b.inner.base
            if isinstance(ib, SliceType):
                eb = _array_elem_bytes(b.inner)
                if eb != 1:
                    raise AccErr(
                        f"contract param `{p.name}`: dynamic slice `[]T` only supports 1-byte `u8` elements "
                        f"(use fixed-size `[N]T` for multi-byte elements)"
                    )
                ln_nm = f"{p.name}_len"
                slice_len_map[p.name] = ln_nm
                args.append((p.name, f"{ln_nm} bytes"))
                args.append((ln_nm, "number"))
                trace.append(ln_nm)
                if b.mode != "out" and _is_trace_type(p.ty):
                    trace.append(p.name)
                ref_params.append((p.name, b.mode))
            elif isinstance(ib, ArrayType):
                n = eval_const_int(ib.length, consts)
                if n is None or n <= 0:
                    raise AccErr(f"contract param `{p.name}` array length must be a positive constant")
                eb = _array_elem_bytes(b.inner)
                if _is_word_array_type(ib):
                    args.append((p.name, f"{n} u32"))
                else:
                    args.append((p.name, f"{n * eb} bytes"))
                    cap_byte_lens[p.name] = n * eb
                    cap_elem_bytes[p.name] = eb
                    if b.mode != "out":
                        at_entry.add(p.name)
                    if b.mode != "ref":
                        at_return.add(p.name)
                if b.mode != "out" and _is_trace_type(p.ty):
                    trace.append(p.name)
                ref_params.append((p.name, b.mode))
            else:
                raise AccErr(f"contract param `{p.name}` has unsupported capability target `{ib}`")
            if b.mode == "out":
                out_caps.add(p.name)
            elif b.mode == "mut":
                mut_caps.add(p.name)
        else:
            args.append((p.name, "number"))
            _emit_scalar_req_tuples(p.name, p.ty, consts, asks)
            if _is_trace_type(p.ty):
                trace.append(p.name)

    env = {p.name: (value_type(p.ty, consts), slice_len_map.get(p.name)) for p in cd.params}
    plain = Terms(consts, const_types, fns)                # (where `old(...)` has no place)
    terms = Terms(consts, const_types, fns, old=bool(mut_caps))

    # Automatic disjointness between exclusive `out`/`mut` capabilities and all other ref params
    for i in range(len(ref_params)):
        nm_i, m_i = ref_params[i]
        for j in range(i + 1, len(ref_params)):
            nm_j, m_j = ref_params[j]
            if m_i in ("out", "mut") or m_j in ("out", "mut"):
                disjoint.append(([nm_i, nm_j], 1))

    bool_names = {
        p.name for p in cd.params
        if isinstance(p.ty.base, PrimType) and p.ty.base.name == "bool"
    }
    if cd.ret is not None and isinstance(cd.ret.base, PrimType) and cd.ret.base.name == "bool":
        bool_names.add("result")

    def _extract_acc_buf_bound(e, caps, kw):
        if not (isinstance(e, BinExpr) and e.op in ("<", "<=")):
            return None
        lhs = e.lhs
        nm = None
        off_v = None
        sz_v = None
        if (
            isinstance(lhs, CallExpr)
            and isinstance(lhs.callee, FieldExpr)
            and isinstance(lhs.callee.base, IdentExpr)
            and lhs.callee.base.name in caps
            and cap_elem_bytes.get(lhs.callee.base.name, 1) == 1
            and lhs.callee.field in ("u16", "u32", "u64")
            and len(lhs.args) == 1
        ):
            nm = lhs.callee.base.name
            off_v = eval_const_int(lhs.args[0], consts)
            sz_v = {"u16": 2, "u32": 4, "u64": 8}[lhs.callee.field]
        elif isinstance(lhs, IndexExpr) and isinstance(lhs.base, IdentExpr) and lhs.base.name in caps:
            nm = lhs.base.name
            idx_v = eval_const_int(lhs.idx, consts)
            eb_v = cap_elem_bytes.get(nm, 1)
            if idx_v is not None:
                off_v = idx_v * eb_v
                sz_v = eb_v
        if nm is None:
            return None
        bd_v = eval_const_int(e.rhs, consts)
        if bd_v is None or off_v is None or sz_v not in (1, 2, 4, 8):
            raise AccErr(f"`{kw}` buffer bound on `{nm}` requires constant offset and bound")
        eff_bd = bd_v + 1 if e.op == "<=" else bd_v
        if eff_bd <= 0:
            raise AccErr(f"`{kw}` buffer bound on `{nm}` must have a positive exclusive upper bound")
        total_b = cap_byte_lens.get(nm, 0)
        if off_v < 0 or off_v + sz_v > total_b:
            raise AccErr(f"`{kw}` buffer bound `{nm}` at byte +{off_v} ({sz_v} B) exceeds buffer size {total_b} B")
        return (nm, off_v, sz_v, eff_bd)

    for cl in cd.contracts:
        if cl.kind == "requires":
            for e in split_conj_clauses(cl.items):
                if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
                    if e.callee.name == "aligned" and len(e.args) == 2 and isinstance(e.args[0], IdentExpr):
                        al = eval_const_int(e.args[1], consts)
                        if al is None or al < 1 or (al & (al - 1)) != 0:
                            raise AccErr(f"requires aligned({e.args[0].name}, ...): alignment must be a power of two")
                        aligns.append((e.args[0].name, al))
                        continue
                    if e.callee.name == "disjoint" and len(e.args) >= 3:
                        gran = eval_const_int(e.args[-1], consts)
                        bufs = [a.name for a in e.args[:-1] if isinstance(a, IdentExpr)]
                        if gran is None or gran < 1 or (gran & (gran - 1)) != 0 or len(bufs) != len(e.args) - 1:
                            raise AccErr("invalid `requires disjoint(...)`")
                        if ([bufs, gran] not in [[b, g] for b, g in disjoint]):
                            disjoint.append((bufs, gran))
                        continue
                rb = _extract_acc_buf_bound(e, at_entry, "requires")
                if rb is not None:
                    if rb not in reg_bounds:
                        reg_bounds.append(rb)
                    continue
                asks.append(plain.fact(e, env))
        elif cl.kind == "ensures":
            for e in split_conj_clauses(cl.items):
                ob = _extract_acc_buf_bound(e, at_return, "ensures")
                if ob is not None:
                    if ob not in out_bounds:
                        out_bounds.append(ob)
                    continue
                part = promised_part(e)
                if isinstance(e, BinExpr) and e.op == "==" and (part or isinstance(e.lhs, IdentExpr)):
                    ln = part[0] if part else e.lhs.name
                    if ln == "result" and cd.ret is not None and returns is None:
                        returns = terms.lower(e.rhs, env, None)
                        continue
                    if ln in out_caps or ln in mut_caps:
                        t = env[ln][0]
                        want = (*t[:2], part[2] - part[1]) if part else t
                        rhs_t = terms.lower(e.rhs, env, want)
                        bounds = (("num", part[1]), ("num", part[2])) if part else None
                        leaves.append(dict(name=ln, expr=rhs_t, part=bounds))
                        continue
                pf_ast = desugar_prop_expr(e, bool_names=bool_names, err_cls=AccErr)
                rt = value_type(cd.ret, consts) if cd.ret else None
                pf_tup = plain.fact(pf_ast, {**env, "result": (rt, None)})
                post_facts.append(pf_tup)
        elif cl.kind == "reveal":
            for e in cl.items:
                t = plain.lower(e, env, None)
                if t[0] == "name":
                    trace.append(t[1])
                else:
                    trace_exprs.append(t)
        elif cl.kind == "stack":
            stack = eval_const_int(cl.items[0], consts)
            if stack is None: stack = ("grows", plain.lower(cl.items[0], env, None))
        elif cl.kind == "needs":
            for feat in cl.items:
                needs.append(feat)
        elif cl.kind == "decreases":
            decreases = plain.lower(cl.items[0], env, None)

    # Deduplicate trace names while preserving order
    trace = list(dict.fromkeys(trace))
    # Deduplicate aligns / disjoint
    aligns = list(dict.fromkeys(aligns))

    calling = None
    if cd.calling is not None:
        in_map = None
        if cd.calling.args:
            in_map = {}
            for item in cd.calling.args:
                if isinstance(item, tuple):
                    in_map[item[0]] = item[1]
        out_reg = cd.calling.ret[0] if cd.calling.ret else None
        pres = list(cd.calling.preserves or ()) if (cd.calling.preserves is not None or cd.calling.preserves_all) else None
        pvec = list(cd.calling.preserves_vec) if cd.calling.preserves_vec else None
        calling = {"in": in_map, "out": out_reg, "preserves": pres, "preserves_vec": pvec}

    if stack is None:
        raise AccErr(f"contract `{cd.name or '<nameless>'}` must declare `stack(...)`")
    if cd.ret is not None and returns is None:
        if ("name", "result") in _within(post_facts):
            result_name = "result"
            if not _is_trace_type(cd.ret):
                result_dep = [a for a, _ in args if a not in out_caps]
        else:
            raise AccErr(f"contract `{cd.name or '<nameless>'}` needs an equation for `result`")
    # A result with a test in it has a name, so a caller can hold it where nothing says which way the test goes.
    result_def = None
    if any(e[:1] == ("ifx",) for e in _within(returns)):
        given = list(dict.fromkeys(e[1] for e in _within(returns) if e[:1] == ("name",) and e[1] in dict(args)))      # (in the order in which it is used)
        if not _is_trace_type(cd.ret) or all(a in trace for a in given):
            own = cd.name is None or re.fullmatch(r"accord_[a-z2-7]{52}", cd.name)
            result_def = "result" if own else f"{cd.name}.result", (given, [("expr", returns)])
            returns = ("call", result_def[0], [("name", a) for a in given])
    if not (leaves or post_facts or returns is not None):
        raise AccErr(f"contract `{cd.name or '<nameless>'}` must declare an `ensures` clause")

    return dict(
        args=args, ref_modes=dict(ref_params), asks=asks, leaves=leaves,
        returns=returns, result_name=result_name, ret_from=ret_from, ret_below=ret_below,
        out_bounds=out_bounds, reg_bounds=reg_bounds, post_facts=post_facts, stack=stack,
        needs=needs, decreases=decreases, aligns=aligns, disjoint=disjoint,
        trace=trace, trace_exprs=trace_exprs, result_dep=result_dep,
        calling=calling, result_def=result_def,
    )


def parse_acc_file(text, src="<acc>", default_name=NAMELESS):
    """Parse pure Ode 2.0 `.acc` text strictly via `ode2_parse`, returning `(consts_raw, fns, contracts)`, the contracts of functions.

    Refuses all pre-2.0 syntax (`def`, `number`, `word`, `counter`, `layout`, `sequence`,
    `returns`, `trace depends on`, single-`=` `ensures`)."""
    try:
        ast = parse_acc(text, src=src)
    except Ode2ParseErr as exc:
        raise AccErr(str(exc)) from exc

    consts_raw = {}
    consts_val = {}
    const_types = {}
    spec_decls = []
    contract_decls = []

    for it in ast.items:
        if isinstance(it, ConstDecl):
            const_types[it.name] = value_type(it.ty, consts_val) if it.ty else LIT
            consts_raw[it.name] = Terms(consts_val, const_types).lower(it.expr, {}, None)
            v = eval_const_int(it.expr, consts_val, src)
            if v is not None:
                consts_val[it.name] = v
        elif isinstance(it, SpecFnDecl):
            spec_decls.append(it)
        elif isinstance(it, ContractDecl):
            if not it.program: contract_decls.append(it)
        else:
            raise AccErr(f"{src}: line {it.line}: unexpected `{type(it).__name__}` in `.acc` contract file")

    fn_types = {sf.name: ([value_type(p.ty, consts_val) for p in sf.params], value_type(sf.ret_ty, consts_val)) for sf in spec_decls}
    contracts = {}
    for cd in contract_decls:
        cname = cd.name if cd.name is not None else default_name
        if cname in contracts:
            raise AccErr(f"{src}: line {cd.line}: duplicate `contract {cname}`")
        try:
            settle_array_parts(cd.contracts, cd.params, consts_val, src)
        except Ode2TypeErr as exc:
            raise AccErr(str(exc)) from exc
        try:
            contracts[cname] = _contract_decl_to_dict(cd, consts_val, const_types, fn_types)
        except Ode2TypeErr as exc:
            raise AccErr(f'{src}: line {cd.line}: {exc}') from exc

    fns = {}
    for sf in spec_decls:
        rt = fn_types[sf.name][1]
        terms = Terms(consts_val, const_types, fn_types)
        env = {p.name: (value_type(p.ty, consts_val), None) for p in sf.params}
        try:
            sets, x = terms.statements(sf.body, env, rt if isinstance(rt, tuple) else None)
        except AccErr as exc:
            raise AccErr(f"{src}: line {sf.line}: `{sf.name}`: {exc}") from exc
        body = sets + [("expr", x)]
        fns[sf.name] = ([p.name for p in sf.params], body)

    give_words = {sf.name for sf in spec_decls if _is_word_array_type(sf.ret_ty)}
    for c in contracts.values():
        c["give_words"] = give_words
        if c["result_def"]:
            fns.update([c["result_def"]])
    return consts_raw, fns, contracts


def parse_acc_expr(text, src="<expr>", fact=False):
    """One expression as `kcheck/ode.py`'s tuples: its value, or (`fact`) that it is true."""
    try:
        e = parse_ode2_expr(text, src=src)
    except Ode2ParseErr as exc:
        raise AccErr(str(exc)) from exc
    return Terms().fact(e, {}) if fact else Terms().lower(e, {}, None)


# --- Pure Ode 2.0 `.acc` Pretty-Printer (Deterministic Canonical Formatting) ---

def _format_bound(e):
    s = format_expr(e)
    if not isinstance(e, (IntLit, IdentExpr)):
        return f"({s})"
    return s


def format_type(ty, *, leading_vt=False):
    """Format an Ode 2.0 `TypeRef` or `BaseType` canonically in Round 2 `mode` syntax (per-type `vartime`)."""
    if isinstance(ty, TypeRef):
        is_vt = bool(ty.trace or leading_vt)
        al = f" align({ty.align})" if ty.align >= 2 else ""
        b = ty.base
        if isinstance(b, (ArrayType, SliceType, RefType)):
            return format_type(b, leading_vt=is_vt) + al
        parts = []
        if is_vt:
            parts.append("vartime")
        if ty.align >= 2:
            parts.append(f"align({ty.align})")
        parts.append(format_type(b))
        return " ".join(parts)
    if isinstance(ty, PrimType):
        return f"vartime {ty.name}" if leading_vt else ty.name
    if isinstance(ty, IntType):
        pref = "vartime " if leading_vt else ""
        if ty.lo is None and ty.hi is None:
            return f"{pref}{ty.name}"
        lo_s = _format_bound(ty.lo) if ty.lo is not None else ""
        hi_s = _format_bound(ty.hi) if ty.hi is not None else ""
        dots = "..=" if ty.inclusive else ".."
        return f"{pref}{ty.name} in {lo_s}{dots}{hi_s}"
    if isinstance(ty, ArrayType):
        return f"[{format_expr(ty.length)}]{format_type(ty.elem, leading_vt=leading_vt)}"
    if isinstance(ty, SliceType):
        return f"[]{format_type(ty.elem, leading_vt=leading_vt)}"
    if isinstance(ty, RefType):
        inner = format_type(ty.inner, leading_vt=leading_vt)
        if ty.mode == "ref":
            return inner
        return f"{ty.mode} {inner}"
    if isinstance(ty, NamedType):
        return f"{ty.name}[{', '.join(format_expr(a) for a in ty.idx_args)}]" if ty.idx_args else ty.name
    if isinstance(ty, PredType):
        pref = "vartime " if leading_vt else ""
        return f"{pref}{{ {ty.var}: {format_type(ty.base)} | {format_expr(ty.pred)} }}"
    raise AccErr(f"cannot format type `{ty}`")


def format_param(name, ty):
    """Format a contract/function parameter `name: ty` canonically (`out x: T`, `mut x: T`, or `x: T`)."""
    if isinstance(ty, TypeRef) and isinstance(ty.base, RefType):
        rb = ty.base
        al = f" align({ty.align})" if ty.align >= 2 else ""
        inner = format_type(rb.inner, leading_vt=ty.trace)
        if rb.mode == "ref":
            return f"{name}: {inner}{al}"
        return f"{rb.mode} {name}: {inner}{al}"
    return f"{name}: {format_type(ty)}"


_PREC = {
    "||": 1, "&&": 2,
    "==": 3, "!=": 3, "<": 3, "<=": 3, ">": 3, ">=": 3,
    "|": 4, "^": 5, "&": 6, "<<": 7, ">>": 7, ">>>": 7,
    "+": 8, "-": 8, "+%": 8, "-%": 8,
    "*": 9, "/": 9, "%": 9, "*%": 9,
}


def format_expr(expr, parent_prec=0):
    """Format an Ode 2.0 AST expression canonically with minimal deterministic parentheses."""
    if isinstance(expr, IntLit):
        return str(expr.value)
    if isinstance(expr, BoolLit):
        return "true" if expr.value else "false"
    if isinstance(expr, IdentExpr):
        return expr.name
    if isinstance(expr, OldExpr):
        return f"old({format_expr(expr.expr)})"
    if isinstance(expr, RefExpr):
        if expr.mode == "ref":
            return format_expr(expr.expr, 11)
        pfx = {"out": "out ", "mut": "mut "}[expr.mode]
        return f"{pfx}{format_expr(expr.expr, 11)}"
    if isinstance(expr, UnaryExpr):
        return f"{expr.op}{format_expr(expr.expr, 11)}"
    if isinstance(expr, BinExpr):
        p = _PREC.get(expr.op, 0)
        l = format_expr(expr.lhs, p + (p == _PREC["=="]))            # (comparisons do not chain)
        r = format_expr(expr.rhs, p + 1)
        s = f"{l} {expr.op} {r}"
        return f"({s})" if p < parent_prec else s
    if isinstance(expr, FieldExpr):
        return f"{format_expr(expr.base, 12)}.{expr.field}"
    if isinstance(expr, IndexExpr):
        return f"{format_expr(expr.base, 12)}[{format_expr(expr.idx)}]"
    if isinstance(expr, SliceExpr):
        lo = format_expr(expr.lo) if expr.lo is not None else ""
        hi = format_expr(expr.hi) if expr.hi is not None else ""
        return f"{format_expr(expr.base, 12)}[{lo}..{hi}]"
    if isinstance(expr, CallExpr):
        args = ", ".join(format_expr(a) for a in expr.args)
        return f"{format_expr(expr.callee, 12)}({args})"
    if isinstance(expr, IfExpr):
        c = format_expr(expr.cond)
        t = format_block_inline(expr.then_blk)
        if isinstance(expr.else_blk, IfExpr):
            s = f"if {c} {{ {t} }} else {format_expr(expr.else_blk)}"
        else:
            e = format_block_inline(expr.else_blk)
            s = f"if {c} {{ {t} }} else {{ {e} }}"
        return f"({s})" if parent_prec > 0 else s
    if isinstance(expr, CompExpr):
        return f"[{format_expr(expr.body)} for {expr.var} in {format_expr(expr.lo)}..{format_expr(expr.hi)}]"
    if isinstance(expr, ListExpr):
        return "[" + ", ".join(format_expr(x) for x in expr.elems) + "]"
    if isinstance(expr, WithExpr):
        ps = ", ".join(f"{format_expr(k)}: {format_expr(v)}" for k, v in expr.puts)
        s = f"{format_expr(expr.base, 11)} with [{ps}]"
        return f"({s})" if parent_prec >= 12 else s
    raise AccErr(f"cannot format expr `{expr}`")


def format_declaration(d):
    """A constant, a definition or a contract as canonical text writes it, with the clauses in the order that they have."""
    if isinstance(d, ConstDecl):
        return f"const {d.name}: {format_type(d.ty)} = {format_expr(d.expr)}"
    given = ", ".join(format_param(p.name, p.ty) for p in d.params)
    if isinstance(d, SpecFnDecl):
        lines = [f"spec fn {d.name}({given}) -> {format_type(d.ret_ty)}"]
        if d.decreases is not None:
            lines.append(f"    decreases {format_expr(d.decreases)}")
        lines.append("{")
        for s in d.body.stmts:
            lines.append("    " + (f"let {s.name}{'' if s.ty is None else ': ' + format_type(s.ty)} = " if isinstance(s, LetStmt) else "") + format_expr(s.expr))
        return "\n".join([*lines, *([] if d.body.tail_expr is None else [f"    {format_expr(d.body.tail_expr)}"]), "}"])
    lines = ["executable {" if d.program else f"contract {d.name or ''}({given}){'' if d.ret is None else ' -> ' + format_type(d.ret)} {{"]
    for c in d.contracts:
        if c.kind == "needs":
            lines.append(f"    needs({', '.join(c.items)})")
        elif c.kind == "stack":
            lines.append(f"    stack({format_expr(c.items[0])})")
        else:
            lines += [f"    {c.kind} {format_expr(e)}" for e in c.items]
    if d.calling is not None:
        c = d.calling
        lines.append("    calling {")
        said = {"args": [a if isinstance(a, str) else f"{a[0]} = {a[1]}" for a in c.args], "ret": c.ret, "preserves": c.preserves, "preserves_vec": c.preserves_vec}
        lines += [f"        {what}({', '.join(regs)})" for what, regs in said.items() if regs or what == "preserves" and regs is not None]
        lines.append("    }")
    return "\n".join([*lines, "}"])


def format_block_inline(blk):
    parts = []
    for st in blk.stmts:
        if isinstance(st, LetStmt):
            ty_s = f": {format_type(st.ty)}" if st.ty is not None else ""
            parts.append(f"let {st.name}{ty_s} = {format_expr(st.expr)}")
        elif isinstance(st, ExprStmt) and blk.tail_expr is None:
            parts.append(format_expr(st.expr))
    if blk.tail_expr is not None:
        parts.append(format_expr(blk.tail_expr))
    return "; ".join(parts)
