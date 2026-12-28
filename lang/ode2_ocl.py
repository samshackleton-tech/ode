#!/usr/bin/env python3
"""Pure Ode 2.0 `.acc` contract parser, AST-to-spec-tuple bridge, and printer.

Uses `ode2_parse` as the SINGLE parser for both `.ode` programs and `.acc` contracts (TOOWTDI).
Zero pre-2.0 syntax (`def`, `number`, `word`, `counter`, `layout`, `sequence`, `trace depends on`,
`returns`, single-`=` `ensures`, `if ... then ... else`) is accepted or produced here.
"""
from ode2_parse import (
    parse_ocl, parse_ode2_expr, Ode2ParseErr, call_targets, syntax_nodes, NAMELESS, ConstDecl, SpecFnDecl,
    ContractDecl, TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType, Block, LetStmt,
    ExprStmt, IntLit, BoolLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr, FieldExpr, IfExpr,
    CompExpr, ListExpr, WithExpr, RefExpr, OldExpr,
)
from ode2_proto import eval_const_int
from ode2_type import (
    INT_BITS, INT_BYTES, _is_trace_type, Ode2TypeErr, contract_interval, check_element_type, promised_part,
    settle_array_parts, split_conj_clauses, LIT, NAT, BOOL, value_type, wider, Types,
)


class OclErr(Exception):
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

class Terms(Types):
    """Expressions of a specification as the verifiers read them.

    A value has a type and a form. The type says what it is. The form says how the verifiers hold it: a number as a
    "number", a "word" (32 bits) or a "counter" (64 bits); an array as the "numbers", the "words", the "counters" or
    the arrays (`("lists", their form)`) that its elements are, or as the "bytes" of elements wider than one. Whoever
    uses a value asks for the form it needs, and `to` changes the form and never the value. The width of an
    operation comes from the types of its operands.

    With `words`, values of 32 bits are worked out on words and otherwise on numbers. The result is the same; which
    of the two a proof can follow depends on the code.
    """

    def __init__(self, consts=None, const_types=None, fns=None, word_fns=(), takes=None, old=False):
        super().__init__(consts, const_types, fns)
        self.word_fns, self.takes, self.old = word_fns, takes or {}, old

    # A name stands for (type, form, name of its length or None, greatest value known or None).
    def param(self, ty, form=None, length=None):
        t = value_type(ty, self.consts)
        return (t, form or self.usual(t), length, None)

    @staticmethod
    def usual(t):
        """The form in which a definition on numbers takes and gives a value of this type."""
        if isinstance(t, tuple):
            return ("lists", Terms.usual(t[1])) if isinstance(t[1], tuple) else {32: "words", 16: "bytes", 64: "bytes"}.get(t[1], "numbers")
        return "number"

    @staticmethod
    def on_words(t):
        """Whether the elements, or the number, that a value of this type comes to can be 32-bit words."""
        while isinstance(t, tuple):
            t = t[1]
        return t in (32, LIT, NAT)

    def most(self, e, env):
        """A number that `e` cannot exceed, or None."""
        if isinstance(e, Block) and not e.stmts:
            return self.most(e.tail_expr, env)
        t = self.type_of(e, env)
        if isinstance(e, IntLit):
            return e.value
        if isinstance(e, IdentExpr) and e.name in env and env[e.name][3] is not None:
            return env[e.name][3]
        if isinstance(e, IdentExpr) and e.name in self.consts:
            return self.consts[e.name]
        if isinstance(e, FieldExpr) and e.field == "len":
            return (1 << 63) - 1      # (an array lies in memory)
        if isinstance(e, BinExpr):
            a, b = self.most(e.lhs, env), self.most(e.rhs, env)
            if e.op == "%" and b is not None and isinstance(e.rhs, (IntLit, IdentExpr)) and eval_const_int(e.rhs, self.consts):
                return b - 1
            if e.op in ("-", "/", ">>", "%"):
                return a
            if e.op == "&":
                return min((x for x in (a, b) if x is not None), default=None)
            if a is not None and b is not None and e.op in ("+", "*", "|", "^", "<<"):
                return {"+": a + b, "*": a * b, "<<": a << min(b, 64)}.get(e.op, (1 << max(a.bit_length(), b.bit_length())) - 1)
        if isinstance(e, IfExpr):
            a, b = self.most(e.then_blk, env), self.most(e.else_blk, env)
            return None if a is None or b is None else max(a, b)
        return (1 << t) - 1 if isinstance(t, int) and not isinstance(e, BinExpr) or (isinstance(t, int) and e.op in ("+%", "-%", "*%", ">>>")) else None

    # --- Forms ---

    @staticmethod
    def fresh(env, k=0):
        """A name that no name in scope has (the same in all three translators)."""
        nm = f"v_{len(env) + k}"
        while nm in env:
            nm += "_"
        return nm

    def to(self, form, got):
        """The same value in another form."""
        x, t, have = got
        if form == have or form is None or have is None:
            return got
        width = t[1] if isinstance(t, tuple) else None
        if isinstance(form, tuple) or isinstance(have, tuple):
            raise OclErr("arrays of arrays of two kinds meet here; give all of them elements of one type")
        if isinstance(t, tuple) is (form in ("number", "word", "counter")):
            raise OclErr("a number is needed here, not an array" if isinstance(t, tuple) else "an array is needed here, not a number")
        if form == "word":
            return (("call", "word", [x if have == "number" else self.to("number", got)[0]]), t, form)
        if form == "counter":
            return (("call", "counter", [self.to("number", got)[0]]), t, form)
        if form == "number":
            return (("call", "number.of", [x]), t, form)
        if form == "bytes" and have == "counters":
            return self.to(form, self.to("numbers", got))
        if form == "bytes" and have == "words":
            return (("call", "bytes_of", [x]), t, form)
        if form == "bytes" and have == "numbers":
            if width in (LIT, NAT):
                raise OclErr("how wide are the elements of this array? Say it: `u32(...)`")
            return (x if width == 8 else ("call", "le_bytes", [("num", width // 8), x]), t, form)
        if form == "numbers" and width == 8:
            return (x, t, form)
        if have != "bytes" and form in ("words", "numbers") and x[0] in ("list", "each"):
            one = lambda y: self.to(form[:-1], (y, width, have[:-1]))[0]        # (written out: element by element)
            return (("list", [one(y) for y in x[1]]) if x[0] == "list" else ("each", one(x[1]), *x[2:])), t, form
        if form == "words":
            return (("call", "words", [x if have == "bytes" else ("call", "le_bytes", [("num", 4), x])]), t, form)
        raise OclErr("the elements of an array are needed one by one here, as numbers, where the contract has them only together; "
                     "name one element, `a[i]`, or write them out with `[... for i in 0..N]`")

    def number(self, e, env):
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name == "counter" and len(e.args) == 1:
            x, most = self.number(e.args[0], env), self.most(e.args[0], env)     # (as a number, a counter is its 64 bits)
            return x if most is not None and most < 1 << 64 else ("bin", "%", x, ("num", 1 << 64))
        return self.to("number", self.term(e, env))[0]

    def low64(self, e, env):
        """`e` where its low 64 bits are enough: a counter with numbers added is still a counter."""
        if isinstance(e, BinExpr) and e.op == "+":
            x, t, form = self.low64(e.lhs, env)
            if form == "counter":
                return ("bin", "+", x, self.number(e.rhs, env)), t, form
        return self.term(e, env)

    def element(self, got, i, env):
        x, t, form = got
        if form != "bytes" or t[1] == 8:
            return ("index", x, i), t[1], form[1] if isinstance(form, tuple) else {"words": "word", "counters": "counter"}.get(form, "number")
        n, base = t[1] // 8, x if x[0] == "name" else ("name", self.fresh(env))
        if i[0] == "num":
            at = [("num", n * i[1] + j) for j in range(n)]
        else:
            first = ("bin", "*", ("num", n), i)
            at = [first] + [("bin", "+", first, ("num", j)) for j in range(1, n)]
        s = ("index", base, at[0])
        for j in range(1, n):
            s = ("bin", "+", s, ("bin", "*", ("num", 256 ** j), ("index", base, at[j])))
        return s if base is x else ("let", base[1], x, s), t[1], "number"

    def held(self, got, t, form):
        """A value given for an array of type `t`, in the form in which that array is held. It stays the same list of numbers."""
        x, u, have = got
        if not isinstance(u, tuple):
            raise OclErr("an array is needed here")
        if have != "numbers" and u[1] not in (t[1], LIT, NAT):
            raise OclErr("an array of elements of another width is needed here" + (f": the bytes of this one are `le_bytes({u[1] // 8}, ...)`" if t[1] == 8 and isinstance(u[1], int) else ""))
        return self.to(form, (x, t, have))[0]

    def with_bytes(self, x, t, puts, env):
        """An array held as its bytes, with some of its elements replaced: each by the bytes of the new one."""
        n, lets, out = t[1] // 8, [], []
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

    # --- Expressions ---

    def term(self, e, env, words=False):
        """(what the verifiers read, its type, its form)"""
        if isinstance(e, IntLit):
            return (("call", "word", [("num", e.value)]), LIT, "word") if words else (("num", e.value), LIT, "number")
        if isinstance(e, BoolLit):
            return ("num", 1 if e.value else 0), BOOL, "number"
        if isinstance(e, IdentExpr):
            t, form = env[e.name][:2] if e.name in env else (self.const_types.get(e.name, LIT), "number")
            return ("name", e.name), t, form
        if isinstance(e, OldExpr):
            if not self.old:
                raise OclErr("`old(...)` stands only in an `ensures` of a function with a `mut` array, on the right of `==`: `ensures b == f(old(b))`")
            return self.term(e.expr, env, words)
        if isinstance(e, RefExpr):
            return self.term(e.expr, env, words)
        if isinstance(e, Block):
            return self.block(e, env, words)
        t = self.type_of(e, env)
        on_words = words and self.on_words(t)
        if isinstance(e, UnaryExpr):
            if e.op == "!":
                return ("not", self._as_prop(self.number(e.expr, env))), BOOL, "number"
            if e.op == "-":
                return ("bin", "-", ("num", 0), self.number(e.expr, env)), t, "number"
            if e.op == "~":
                ones = ("num", (1 << (t if isinstance(t, int) else 64)) - 1)
                x, _, form = self.term(e.expr, env, on_words)
                if form == "word":
                    ones = ("call", "word", [ones])
                return ("bin", "^", ones, x if t == 32 else self.to("number", (x, t, form))[0]), t, form if t == 32 else "number"
            raise OclErr(f"unsupported unary op {e.op!r} in spec expression")
        if isinstance(e, BinExpr):
            return self.operation(e, env, t, on_words)
        if isinstance(e, FieldExpr):
            if e.field != "len":
                return ("field", self.term(e.base, env, words)[0], e.field), None, None
            if isinstance(e.base, IdentExpr) and e.base.name in env and env[e.base.name][2] is not None:
                return ("name", env[e.base.name][2]), NAT, "number"
            u = self.type_of(e.base, env)
            if isinstance(u, tuple) and u[2] is not None:
                return ("num", u[2]), NAT, "number"
            x, u, form = self.term(e.base, env)
            n = ("call", "len", [x])
            return (n if form != "bytes" or u[1] == 8 else ("bin", "/", n, ("num", u[1] // 8))), NAT, "number"
        if isinstance(e, IndexExpr):
            return self.element(self.term(e.base, env, on_words), self.number(e.idx, env), env)
        if isinstance(e, SliceExpr):
            x, u, form = self.term(e.base, env, on_words)
            lo = self.number(e.lo, env) if e.lo else ("num", 0)
            hi = self.number(e.hi, env) if e.hi else self.term(FieldExpr(e.base, "len"), env)[0]
            if form == "bytes" and u[1] != 8:
                lo, hi = (("num", u[1] // 8 * y[1]) if y[0] == "num" else ("bin", "*", ("num", u[1] // 8), y) for y in (lo, hi))
            return ("slice", x, lo, hi), t, form
        if isinstance(e, CallExpr):
            return self.call(e, env, t, words)
        if isinstance(e, IfExpr):
            return self.choice(self._as_prop(self.number(e.cond, env)), self.term(e.then_blk, env, on_words), self.term(e.else_blk, env, on_words), t)
        if isinstance(e, CompExpr):
            most = self.most(e.hi, env)
            inner = {**env, e.var: (NAT, "number", None, None if most is None else max(most - 1, 0))}
            x, u, form = self.term(e.body, inner, on_words)
            return ("each", x, e.var, self.number(e.lo, env), self.number(e.hi, env)), ("array", u, t[2]), self.all_of(form)
        if isinstance(e, ListExpr):
            xs = [self.term(x, env, on_words) for x in e.elems]
            xs, form = self.alike(xs, t[1], on_words)
            return ("list", xs), t, self.all_of(form)
        if isinstance(e, WithExpr):
            x, u, form = self.term(e.base, env, on_words)
            if form == "bytes" and u[1] != 8:
                return self.with_bytes(x, u, [(self.number(k, env), self.number(v, env)) for k, v in e.puts], env), t, form
            one = "word" if form == "words" else "number"
            return ("with", x, [(self.number(k, env), self.to(one, self.term(v, env, one == "word"))[0]) for k, v in e.puts]), t, form
        raise OclErr(f"unsupported Ode 2.0 spec expression `{type(e).__name__}`")

    def alike(self, xs, t, words):
        """Values of one type, `t`, all brought into one form; and that form. Words only where `t` allows them.
        An array of elements of another width than those of `t` is first brought to numbers, which keep their values."""
        if isinstance(t, tuple):
            xs = [(self.to("numbers", got)[0], t, "numbers") if isinstance(got[1], tuple) and got[2] != "numbers" and got[1][1] not in (t[1], LIT, NAT)
                  else got for got in xs]
        forms = {form for _, _, form in xs}
        if len(forms) == 1:
            return [x for x, _, _ in xs], forms.pop()
        if not isinstance(t, tuple):
            form = "word" if self.on_words(t) and (words or "word" in forms) else "number"
        elif t[1] == 8 or isinstance(t[1], tuple):
            form = "numbers" if t[1] == 8 else self.usual(t)
        else:
            form = "words" if self.on_words(t) and ("words" in forms or t[1] == 32) else "bytes"
        return [self.to(form, (x, t if have == "numbers" or isinstance(u, tuple) and u[1] in (LIT, NAT) else u, have))[0] for x, u, have in xs], form

    @staticmethod
    def all_of(form):
        """The form of an array whose elements have this form."""
        return {"number": "numbers", "word": "words", "counter": "counters", None: "numbers"}.get(form) or ("lists", form)

    _PROP_BIN_OPS = frozenset(("==", "!=", "<", "<=", ">", ">=", "&&", "||"))

    @classmethod
    def _is_prop(cls, x):
        if not isinstance(x, tuple) or not x:
            return False
        if x[0] == "not":
            return True
        if x[0] == "bin" and len(x) >= 2 and x[1] in cls._PROP_BIN_OPS:
            return True
        if x[0] == "ifx" and len(x) == 4:
            return cls._is_prop(x[2]) or cls._is_prop(x[3])
        if x[0] == "let" and len(x) == 4:
            return cls._is_prop(x[3])
        return False

    @classmethod
    def _as_prop(cls, x):
        if isinstance(x, tuple) and len(x) == 2 and x[0] == "num":
            return ("bin", "==", ("num", 0), ("num", 0 if x[1] else 1))
        if isinstance(x, tuple) and len(x) == 4 and x[0] == "ifx":
            return ("ifx", x[1], cls._as_prop(x[2]), cls._as_prop(x[3]))
        if isinstance(x, tuple) and len(x) == 4 and x[0] == "let":
            return ("let", x[1], x[2], cls._as_prop(x[3]))
        return x

    def choice(self, c, a, b, t):
        """`if`: both sides in one form."""
        (a, b), form = self.alike([a, b], t, "word" in (a[2], b[2]))
        if t == BOOL and (self._is_prop(a) or self._is_prop(b)):
            a, b = self._as_prop(a), self._as_prop(b)
        return ("ifx", c, a, b), t, form

    def operation(self, e, env, t, on_words):
        op = e.op
        if op in ("&&", "||"):
            return ("bin", op, self._as_prop(self.number(e.lhs, env)), self._as_prop(self.number(e.rhs, env))), BOOL, "number"
        if op in ("==", "!=", "<", "<=", ">", ">="):
            return ("bin", op, self.number(e.lhs, env), self.number(e.rhs, env)), BOOL, "number"
        if op in ("+%", "-%", "&", "|", "^"):
            l, r = self.term(e.lhs, env, on_words), self.term(e.rhs, env, on_words)
            if t == 32 and "word" in (l[2], r[2]):
                k = e.rhs.value if isinstance(e.rhs, IntLit) else self.consts.get(e.rhs.name) if isinstance(e.rhs, IdentExpr) else None
                if op == "-%" and k is not None:      # (to take a number away is to add another)
                    op, r = "+%", (("num", -k % (1 << 32)), LIT, "number")
                return ("bin", {"+%": "+", "-%": "-"}.get(op, op), self.to("word", l)[0], self.to("word", r)[0]), t, "word"
            l, r = self.to("number", l)[0], self.to("number", r)[0]
            m = ("num", 1 << (t if isinstance(t, int) else 64))
            if op == "+%":
                return ("bin", "%", ("bin", "+", l, r), m), t, "number"
            if op == "-%":
                most = self.most(e.rhs, env)
                if most is None or most >= m[1]:
                    r = ("bin", "%", r, m)
                return ("bin", "%", ("bin", "-", ("bin", "+", l, m), r), m), t, "number"
            return ("bin", op, l, r), t, "number"
        if op == ">>>":
            if t == 64:
                return ("bin", ">>>", self.number(e.lhs, env), self.number(e.rhs, env)), 64, "number"
            if t != 32:
                raise ValueError("`>>>` turns a `u32` or `u64`")
            x = self.to("word", self.term(e.lhs, env, True))
            return ("bin", ">>>", x[0], self.number(e.rhs, env)), 32, "word"
        k = eval_const_int(e.rhs, self.consts) if op in ("<<", ">>") else None
        if op == ">>" and on_words:
            x = self.term(e.lhs, env, True)
            if x[2] == "word" and k is not None and k < 32:
                return ("bin", ">>", x[0], ("num", k)), t, "word"
        if op == "*%" and t == 32:
            for x, y in ((e.lhs, e.rhs), (e.rhs, e.lhs)):
                k = y.value if isinstance(y, IntLit) else self.consts.get(y.name) if isinstance(y, IdentExpr) else None
                if k is not None and (z := self.term(x, env, on_words))[2] == "word":
                    return ("bin", "*", z[0], ("num", k)), t, "word"
            l, r = self.term(e.lhs, env, on_words), self.term(e.rhs, env, on_words)
            if "word" in (l[2], r[2]):
                return ("bin", "*", self.to("word", l)[0], self.to("word", r)[0]), t, "word"
        l, r = self.number(e.lhs, env), self.number(e.rhs, env)
        if op == "*%":
            w = t if isinstance(t, int) else 64
            if w < 64:             # (the product modulo 2^64 has the same low bits, and is what the code has of two variables)
                known = any(isinstance(x, IntLit) or isinstance(x, IdentExpr) and x.name in self.consts for x in (e.lhs, e.rhs))
                return ("bin", "%", ("bin", "*" if known else "*%", l, r), ("num", 1 << w)), t, "number"
            return ("bin", "*%", l, r), t, "number"
        if op in ("<<", ">>") and k is not None and 0 <= k <= 64:
            return ("bin", "*" if op == "<<" else "/", l, ("num", 1 << k)), t, "number"
        return ("bin", op, l, r), t, "number"

    def call(self, e, env, t, words):
        if isinstance(e.callee, FieldExpr) and isinstance(e.callee.base, IdentExpr):
            return ("call", f"{e.callee.base.name}.{e.callee.field}", [self.term(a, env, words)[0] for a in e.args]), None, None
        if not isinstance(e.callee, IdentExpr):
            raise OclErr(f"unsupported call target `{e.callee}` in spec expression")
        nm, args = e.callee.name, e.args
        if nm in INT_BITS and len(args) == 1:
            a = args[0]
            if nm == "u32" and isinstance(a, BinExpr) and a.op == "<<" and (k := eval_const_int(a.rhs, self.consts)) is not None and k < 32:
                if (x := self.term(a.lhs, env, words))[2] == "word":
                    return ("bin", "*", x[0], ("num", 1 << k)), 32, "word"
            x, u, form = self.term(args[0], env)
            if nm == "u32" and form == "word":
                return x, 32, form
            x = self.to("number", (x, u, form))[0]
            if nm == "u32" and words:
                return ("call", "word", [x]), 32, "word"
            most = self.most(args[0], env)
            return (x if nm == "u64" and most is not None and most < 1 << 64 else ("bin", "%", x, ("num", 1 << t))), t, "number"
        if nm == "select" and len(args) == 3:
            on_words = words and self.on_words(t)
            return self.choice(self.number(args[0], env), self.term(args[1], env, on_words), self.term(args[2], env, on_words), t)
        if nm in ("lo", "hi", "counter", "words") and len(args) == 1:
            if nm == "words":
                return ("call", nm, [self.held(self.term(args[0], env), ("array", 8, None), "numbers")]), t, "words"
            x = self.low64(args[0], env)
            if nm == "counter":
                return ("call", nm, [x[0] if x[2] == "counter" else self.to("number", x)[0]]), t, "counter"
            return ("call", nm, [self.to("counter", x)[0]]), t, "word"
        if nm == "bytes_of" and len(args) == 1:
            return ("call", nm, [self.to("words", self.term(args[0], env, True))[0]]), t, "numbers"
        if nm in ("rotr", "rotl") and len(args) == 2:
            x = self.to("word", self.term(args[0], env, True))[0]
            return ("bin", ">>>" if nm == "rotr" else "<<<", x, self.number(args[1], env)), 32, "word"
        if nm == "le_bytes" and len(args) == 2:
            n, x = eval_const_int(args[0], self.consts), self.term(args[1], env)
            if x[2] != "numbers" and n is not None and x[1][1] == 8 * n:
                return self.to("bytes", x)[0], t, "numbers"
            return ("call", nm, [self.number(args[0], env), self.to("numbers", x)[0]]), t, "numbers"
        if nm in self.fns and len(self.fns[nm][0]) == len(args):
            xs = []
            for a, u, form in zip(args, self.fns[nm][0], self.takes[nm]):
                if form == "number":
                    xs.append(self.number(a, env))
                    continue
                x = self.low64(a, env) if form == "counter" else self.term(a, env, form in ("word", "words"))
                xs.append(self.held(x, u, form) if isinstance(u, tuple) else self.to(form, x)[0])
            word = nm in self.word_fns and (t[1] if isinstance(t, tuple) else t) == 32
            return ("call", nm, xs), t, ("words" if isinstance(t, tuple) else "word") if word else ("bytes" if isinstance(t, tuple) and t[1] != 8 else self.usual(t))
        if nm == "bits":
            return ("call", nm, [self.number(a, env) for a in args]), t, "number"
        return ("call", nm, [self.term(a, env, words)[0] for a in args]), t, None

    def statements(self, blk, env, words):
        """The `let`s of a block as `('set', name, value)`, then its value with its type and form."""
        env, sets = dict(env), []
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                t = value_type(st.ty, self.consts) if st.ty else self.type_of(st.expr, env)
                x, u, form = self.term(st.expr, env, words and self.on_words(t))
                if st.ty and isinstance(t, tuple) and form == "numbers" and u[1] != t[1]:
                    u = t                             # (elements written as literals or narrower values take the declared width)
                sets.append(("set", st.name, x))
                env[st.name] = (t if st.ty else u, form, None, self.most(st.expr, env))
            elif blk.tail_expr is None:
                return sets, self.term(st.expr, env, words)
        return sets, self.term(blk.tail_expr, env, words)

    def block(self, blk, env, words):
        sets, (x, t, form) = self.statements(blk, env, words)
        for _, nm, v in reversed(sets):
            x = ("let", nm, v, x)
        return x, t, form


def _emit_scalar_req_tuples(var_name, ty, consts, asks):
    b = ty.base if isinstance(ty, TypeRef) else ty
    if isinstance(b, PredType):
        _emit_scalar_req_tuples(var_name, b.base, consts, asks)
        for part in split_conj_clauses([b.pred]):
            p_t = Terms(consts).number(part, {b.var: (value_type(b.base, consts), "number", None, None)})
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
            lo_t = Terms(consts).number(b.lo, {})
            if lo_t != ("num", 0):
                asks.append(("bin", ">=", ("name", var_name), lo_t))
        if b.hi is not None:
            hi_t = Terms(consts).number(b.hi, {})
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


def desugar_prop_expr(e, bool_names=(), err_cls=OclErr, src="<ocl>"):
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


def negate_prop_expr(e, bool_names=(), err_cls=OclErr, src="<ocl>"):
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


def _tuple_mentions_any(e, names):
    if not isinstance(e, tuple) or not e:
        return False
    if e[0] == "name":
        return e[1] in names
    return any(
        _tuple_mentions_any(x, names) if isinstance(x, tuple)
        else any(_tuple_mentions_any(y, names) for y in x) if isinstance(x, list)
        else False
        for x in e[1:]
    )


def only_counts(node, x, counters, own=None):
    """Whether the number `x` is used only for `lo` and `hi`, with numbers added, and by definitions that do no more
    with it: then the verifiers can hold it as a counter, the two words of 64 bits. For a definition's own parameter,
    `own` is its place, given on to itself; it also needs another use."""
    uses = {True: 0, False: 0, None: sum(isinstance(e, IdentExpr) and e.name == x for e in syntax_nodes(node))}
    for c in syntax_nodes(node):
        if isinstance(c, CallExpr) and isinstance(c.callee, IdentExpr):
            for at in enumerate(c.args):
                a = at[1]
                while isinstance(a, BinExpr) and a.op == "+":
                    a = a.lhs
                f = (c.callee.name, at[0])
                if isinstance(a, IdentExpr) and a.name == x and (f == own or f in counters or f[0] in ("lo", "hi")):
                    uses[f == own] += 1
    return uses[None] == uses[True] + uses[False] and (own is None or uses[False] > 0)


def _contract_decl_to_dict(cd, consts, word_mode_fns, const_types=None, fns=None, takes=None, counters=frozenset()):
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
    ret_from, ret_below = contract_interval(cd.ret.ty, consts, 'contract result') if cd.ret else (0, None)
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

    # Which contracts hold arrays of `u32` as words, and which as bytes: only the form differs, never the value.
    # As words: with a `mut [N]u32`; or with an `out [N]u32` that is promised in parts or by a definition on words.
    # All others hold what they write as bytes, which a loop can write one by one.
    def words_as(mode):
        return any(isinstance(p.ty.base, RefType) and p.ty.base.mode == mode and _is_word_array_type(p.ty.base.inner) for p in cd.params)

    word_mode = words_as("mut") or words_as("out") and any(
        promised_part(it) is not None
        or (isinstance(it, BinExpr) and it.op == "==" and isinstance(it.rhs, CallExpr) and isinstance(it.rhs.callee, IdentExpr)
            and it.rhs.callee.name in word_mode_fns)
        for cl in cd.contracts if cl.kind == "ensures" for it in cl.items)

    writes = any(isinstance(p.ty.base, RefType) and p.ty.base.mode in ("out", "mut") for p in cd.params)

    for p in cd.params:
        b = p.ty.base
        if not isinstance(b, RefType) and isinstance(b, (ArrayType, SliceType)):
            p.ty = TypeRef(base=RefType(mode="ref", inner=p.ty, exit_type=None, line=p.line), align=p.ty.align, line=p.line)
            b = p.ty.base
        if isinstance(b, RefType):
            check_element_type(b, f'contract parameter `{p.name}`')
            al = max(p.ty.align, b.inner.align)
            if al >= 2:
                aligns.append((p.name, al))
            ib = b.inner.base
            if isinstance(ib, SliceType):
                eb = _array_elem_bytes(b.inner)
                if eb != 1:
                    raise OclErr(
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
                    raise OclErr(f"contract param `{p.name}` array length must be a positive constant")
                eb = _array_elem_bytes(b.inner)
                # An array of words that is only read supplies words to what is written, though that be bytes. Where
                # nothing is written it is the bytes that it is, as an array of any other width.
                if (word_mode or b.mode == "ref" and writes) and _is_word_array_type(ib):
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
                raise OclErr(f"contract param `{p.name}` has unsupported capability target `{ib}`")
            if b.mode == "out":
                out_caps.add(p.name)
            elif b.mode == "mut":
                mut_caps.add(p.name)
        else:
            if word_mode and isinstance(b, IntType) and b.name == "u64" and only_counts(cd.contracts, p.name, counters):
                args.append((p.name, "counter"))
            else:
                args.append((p.name, "number"))
            _emit_scalar_req_tuples(p.name, p.ty, consts, asks)
            if _is_trace_type(p.ty):
                trace.append(p.name)

    said, env = dict(args), {}
    for p in cd.params:
        t = value_type(p.ty, consts)
        form = said[p.name] if not isinstance(t, tuple) else "numbers" if t[1] == 8 else "words" if said[p.name].endswith(" u32") else "bytes"
        env[p.name] = (t, form, slice_len_map.get(p.name), None)
    plain = Terms(consts, const_types, fns, word_mode_fns, takes)                # (where `old(...)` has no place)
    terms = Terms(consts, const_types, fns, word_mode_fns, takes, old=bool(mut_caps))

    # Automatic disjointness between exclusive `out`/`mut` capabilities and all other ref params
    for i in range(len(ref_params)):
        nm_i, m_i = ref_params[i]
        for j in range(i + 1, len(ref_params)):
            nm_j, m_j = ref_params[j]
            if m_i in ("out", "mut") or m_j in ("out", "mut"):
                disjoint.append(([nm_i, nm_j], 1))

    ret_var = cd.ret.name if (cd.ret and cd.ret.name) else "result"
    bool_names = {
        p.name for p in cd.params
        if isinstance(p.ty.base, PrimType) and p.ty.base.name == "bool"
    }
    if cd.ret is not None and isinstance(cd.ret.ty.base, PrimType) and cd.ret.ty.base.name == "bool":
        bool_names.add(ret_var)
        bool_names.add("result")

    def _extract_ocl_buf_bound(e, caps, kw):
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
            raise OclErr(f"`{kw}` buffer bound on `{nm}` requires constant offset and bound")
        eff_bd = bd_v + 1 if e.op == "<=" else bd_v
        if eff_bd <= 0:
            raise OclErr(f"`{kw}` buffer bound on `{nm}` must have a positive exclusive upper bound")
        total_b = cap_byte_lens.get(nm, 0)
        if off_v < 0 or off_v + sz_v > total_b:
            raise OclErr(f"`{kw}` buffer bound `{nm}` at byte +{off_v} ({sz_v} B) exceeds buffer size {total_b} B")
        return (nm, off_v, sz_v, eff_bd)

    for cl in cd.contracts:
        if cl.kind == "requires":
            for e in split_conj_clauses(cl.items):
                if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
                    if e.callee.name == "aligned" and len(e.args) == 2 and isinstance(e.args[0], IdentExpr):
                        al = eval_const_int(e.args[1], consts)
                        if al is None or al < 2 or (al & (al - 1)) != 0:
                            raise OclErr(f"requires aligned({e.args[0].name}, ...): alignment must be a power of two >= 2")
                        aligns.append((e.args[0].name, al))
                        continue
                    if e.callee.name == "disjoint" and len(e.args) >= 3:
                        gran = eval_const_int(e.args[-1], consts)
                        bufs = [a.name for a in e.args[:-1] if isinstance(a, IdentExpr)]
                        if gran is None or gran < 1 or (gran & (gran - 1)) != 0 or len(bufs) != len(e.args) - 1:
                            raise OclErr("invalid `requires disjoint(...)`")
                        if ([bufs, gran] not in [[b, g] for b, g in disjoint]):
                            disjoint.append((bufs, gran))
                        continue
                rb = _extract_ocl_buf_bound(e, at_entry, "requires")
                if rb is not None:
                    if rb not in reg_bounds:
                        reg_bounds.append(rb)
                    continue
                asks.append(plain.number(e, env))
        elif cl.kind == "ensures":
            for e in split_conj_clauses(cl.items):
                ob = _extract_ocl_buf_bound(e, at_return, "ensures")
                if ob is not None:
                    if ob not in out_bounds:
                        out_bounds.append(ob)
                    continue
                part = promised_part(e)
                if isinstance(e, BinExpr) and e.op == "==" and (part or isinstance(e.lhs, IdentExpr)):
                    ln = part[0] if part else e.lhs.name
                    if ln == ret_var and cd.ret is not None and returns is None:
                        returns = terms.number(e.rhs, env)
                        continue
                    if ln in out_caps or ln in mut_caps:
                        t, form = env[ln][:2]
                        f = e.rhs.callee.name if isinstance(e.rhs, CallExpr) and isinstance(e.rhs.callee, IdentExpr) else None
                        if form == "words" and f in fns and isinstance(fns[f][1], tuple) and fns[f][1][1] == 32:
                            word_mode_fns.add(f)
                        rhs_t = terms.held(terms.term(e.rhs, env, form == "words"), (*t[:2], part[2] - part[1]) if part else t, form)
                        bounds = (("num", part[1]), ("num", part[2])) if part else None
                        leaves.append(dict(name=ln, expr=rhs_t, part=bounds))
                        continue
                pf_ast = desugar_prop_expr(e, bool_names=bool_names, err_cls=OclErr)
                rt = value_type(cd.ret.ty, consts) if cd.ret else None
                pf_tup = plain.number(pf_ast, {**env, ret_var: (rt, "number", None, None), "result": (rt, "number", None, None)})
                post_facts.append(pf_tup)
        elif cl.kind == "reveal":
            for e in cl.items:
                t = plain.number(e, env)
                if t[0] == "name":
                    trace.append(t[1])
                else:
                    trace_exprs.append(t)
        elif cl.kind == "stack":
            e_t = plain.number(cl.items[0], env)
            stack = e_t[1] if e_t[0] == "num" else ("grows", e_t)
        elif cl.kind == "needs":
            for feat in cl.items:
                needs.append(feat)
        elif cl.kind == "decreases":
            decreases = plain.number(cl.items[0], env)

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
        raise OclErr(f"contract `{cd.name or '<nameless>'}` must declare `stack(...)`")
    if returns is not None and ret_var != "result" and post_facts:
        post_facts = [_rename_tuple_var(pf, ret_var, "result") for pf in post_facts]
    if cd.ret is not None and returns is None:
        if any(_tuple_mentions_any(pf, {ret_var, "result"}) for pf in post_facts):
            result_name = ret_var
            if not _is_trace_type(cd.ret.ty):
                result_dep = [a for a, _ in args if a not in out_caps]
        else:
            raise OclErr(f"contract `{cd.name or '<nameless>'}` needs an equation for result `{ret_var}`")
    if not (leaves or post_facts or returns is not None):
        raise OclErr(f"contract `{cd.name or '<nameless>'}` must declare an `ensures` clause")

    return dict(
        args=args, ref_modes=dict(ref_params), asks=asks, leaves=leaves,
        returns=returns, result_name=result_name, ret_from=ret_from, ret_below=ret_below,
        out_bounds=out_bounds, reg_bounds=reg_bounds, post_facts=post_facts, stack=stack,
        needs=needs, decreases=decreases, aligns=aligns, disjoint=disjoint,
        trace=trace, trace_exprs=trace_exprs, result_dep=result_dep,
        calling=calling,
    )


def parse_ocl_file(text, src="<ocl>", default_name=NAMELESS):
    """Parse pure Ode 2.0 `.acc` text strictly via `ode2_parse`, returning `(consts_raw, fns, contracts)`.

    Refuses all pre-2.0 syntax (`def`, `number`, `word`, `counter`, `layout`, `sequence`,
    `returns`, `trace depends on`, single-`=` `ensures`)."""
    try:
        ast = parse_ocl(text, src=src)
    except Ode2ParseErr as exc:
        raise OclErr(str(exc)) from exc

    consts_raw = {}
    consts_val = {}
    const_types = {}
    spec_decls = []
    contract_decls = []

    for it in ast.items:
        if isinstance(it, ConstDecl):
            const_types[it.name] = value_type(it.ty, consts_val) if it.ty else LIT
            consts_raw[it.name] = Terms(consts_val, const_types).number(it.expr, {})
            v = eval_const_int(it.expr, consts_val, src)
            if v is not None:
                consts_val[it.name] = v
        elif isinstance(it, SpecFnDecl):
            spec_decls.append(it)
        elif isinstance(it, ContractDecl):
            contract_decls.append(it)
        else:
            raise OclErr(f"{src}: line {it.line}: unexpected `{type(it).__name__}` in `.acc` contract file")

    fn_types = {sf.name: ([value_type(p.ty, consts_val) for p in sf.params], value_type(sf.ret_ty, consts_val)) for sf in spec_decls}
    # The built-in words(bytes) produces word values even with no word parameters.
    word_mode_fns = {'words'} - fn_types.keys()
    for sf in spec_decls:
        if _is_word_array_type(sf.ret_ty) and any(_is_word_array_type(p.ty) for p in sf.params):
            word_mode_fns.add(sf.name)
        elif isinstance(sf.ret_ty.base, IntType) and sf.ret_ty.base.name == "u32" and any(
            isinstance(p.ty.base, IntType) and p.ty.base.name == "u32" for p in sf.params
        ):
            # Scalar `u32 -> u32` word helper (e.g. SHA-256 `sm_s0`) using 32-bit word rotate/shift
            if ">>>" in format_block_inline(sf.body):
                word_mode_fns.add(sf.name)
    changed = True
    while changed:
        changed = False
        for sf in spec_decls:
            if (sf.name not in word_mode_fns and _is_word_array_type(sf.ret_ty)
                    and any(isinstance(c, IdentExpr) and c.name in word_mode_fns for c in call_targets(sf.body))):
                word_mode_fns.add(sf.name)
                changed = True
    counters, more = set(), True
    while more:
        more = {(sf.name, k) for sf in spec_decls for k, (p, t) in enumerate(zip(sf.params, fn_types[sf.name][0]))
                if t in (64, NAT) and (sf.name, k) not in counters and only_counts(sf.body, p.name, counters, (sf.name, k))}
        counters |= more
    # The form in which each definition takes its parameters: one on words takes its `u32` values as words.
    takes = {sf.name: ["counter" if (sf.name, k) in counters
                       else ("words" if isinstance(t, tuple) else "word") if sf.name in word_mode_fns and (t[1] if isinstance(t, tuple) else t) == 32
                       else Terms.usual(t) for k, t in enumerate(fn_types[sf.name][0])] for sf in spec_decls}
    contracts = {}
    for cd in contract_decls:
        cname = cd.name if cd.name is not None else default_name
        if cname in contracts:
            raise OclErr(f"{src}: line {cd.line}: duplicate `contract {cname}`")
        try:
            settle_array_parts(cd.contracts, cd.params, consts_val, src)
        except Ode2TypeErr as exc:
            raise OclErr(str(exc)) from exc
        try:
            contracts[cname] = _contract_decl_to_dict(cd, consts_val, word_mode_fns, const_types, fn_types, takes, counters)
        except Ode2TypeErr as exc:
            raise OclErr(f'{src}: line {cd.line}: {exc}') from exc

    fns = {}
    for sf in spec_decls:
        words, rt = sf.name in word_mode_fns, fn_types[sf.name][1]
        terms = Terms(consts_val, const_types, fn_types, word_mode_fns, takes)
        env = {p.name: terms.param(p.ty, form) for p, form in zip(sf.params, takes[sf.name])}
        try:
            sets, got = terms.statements(sf.body, env, words)
            if isinstance(rt, tuple):
                x = terms.held(got, rt, "words" if words else "numbers" if rt[1] == 8 else "bytes")
            else:
                x = terms.to("word" if words else "number", got)[0]
        except OclErr as exc:
            raise OclErr(f"{src}: line {sf.line}: `{sf.name}`: {exc}") from exc
        body = sets + [("expr", x)]
        fns[sf.name] = ([p.name for p in sf.params], body)

    for c in contracts.values():                        # (for whoever writes more about the function in the same forms)
        c["takes"] = takes
        c["give_words"] = {f for f in word_mode_fns & fn_types.keys() if isinstance(fn_types[f][1], tuple)}
    return consts_raw, fns, contracts


def parse_ocl_expr(text, src="<expr>"):
    """Parse a single Ode 2.0 specification expression into `kcheck/ode.py`'s internal tuple AST."""
    try:
        e = parse_ode2_expr(text, src=src)
    except Ode2ParseErr as exc:
        raise OclErr(str(exc)) from exc
    return Terms().term(e, {})[0]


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
        ext = f" ~> {format_type(ty.exit_type)}" if ty.exit_type is not None else ""
        if ty.mode == "ref":
            return f"{inner}{ext}"
        return f"{ty.mode} {inner}{ext}"
    if isinstance(ty, NamedType):
        pref = "vartime " if (leading_vt and ty.name == "usize") else ""
        if ty.idx_args:
            return f"{pref}{ty.name}[{', '.join(format_expr(a) for a in ty.idx_args)}]"
        return f"{pref}{ty.name}"
    if isinstance(ty, PredType):
        pref = "vartime " if leading_vt else ""
        return f"{pref}{{ {ty.var}: {format_type(ty.base)} | {format_expr(ty.pred)} }}"
    raise OclErr(f"cannot format type `{ty}`")


def format_param(name, ty):
    """Format a contract/function parameter `name: ty` canonically (`out x: T`, `mut x: T ~> U`, or `x: T`)."""
    if isinstance(ty, TypeRef) and isinstance(ty.base, RefType):
        rb = ty.base
        al = f" align({ty.align})" if ty.align >= 2 else ""
        inner = format_type(rb.inner, leading_vt=ty.trace)
        ext = f" ~> {format_type(rb.exit_type)}" if rb.exit_type is not None else ""
        if rb.mode == "ref":
            return f"{name}: {inner}{ext}{al}"
        return f"{rb.mode} {name}: {inner}{ext}{al}"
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
        l = format_expr(expr.lhs, p)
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
    raise OclErr(f"cannot format expr `{expr}`")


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
