#!/usr/bin/env python3
"""ode: internal specification evaluator over Ode 2.0 `.acc` contracts.

Parsing delegates strictly to `lang/ode2_acc.py` (`lang/ode2_parse.py`) — zero pre-2.0
syntax (`def`, `layout`, `sequence`, `machine`, `number`, `returns`, `trace depends on`,
single-`=` `ensures`, `if ... then ... else`) is accepted.
"""
import os, sys

M32 = 0xFFFFFFFF
M64 = 0xFFFFFFFFFFFFFFFF
DEEP = 400
sys.setrecursionlimit(max(sys.getrecursionlimit(), 30000))

_LANG_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "lang")
if _LANG_DIR not in sys.path:
    sys.path.insert(0, _LANG_DIR)


class Err(ValueError):
    pass


class FuelExhausted(Err):
    pass


def parse_file(text):
    """Parse an Ode 2.0 `.acc` contract file (strictly Ode 2.0; zero pre-2.0 syntax)."""
    import ode2_acc
    try:
        return ode2_acc.parse_acc_file(text)
    except ode2_acc.AccErr as exc:
        raise Err(str(exc)) from exc


def parse_expr(text, fact=False):
    """One expression of a contract or a proof: its value, or (`fact`) that it is true."""
    import ode2_acc
    try:
        return ode2_acc.parse_acc_expr(text, fact=fact)
    except ode2_acc.AccErr as exc:
        raise Err(str(exc)) from exc


class Numbers:
    @staticmethod
    def _nat(x):
        n = Spec.number(x)
        if n < 0: raise Err(f"nonnegative integer expected, not {n}")
        return n
    def word(self, n): return self._nat(n) & M32
    def counter(self, n): return self._nat(n) & M64
    def lo(self, n): return self._nat(n) & M32
    def hi(self, n): return (self._nat(n) >> 32) & M32
    def compare(self, op, a, b): return {"==": a == b, "!=": a != b, "<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[op]
    def minus(self, x, y):
        nx, ny = Spec.number(x), Spec.number(y)
        if nx < ny: raise Err(f"{nx} - {ny}: a number below zero")
        return nx - ny
    def length(self, x): return len(x)
    def index(self, x, i): return at(x, i)
    def slice(self, x, a, b): return part(x, a, b)
    def put(self, xs, i, v):
        if not isinstance(xs, list) or not isinstance(i, int) or not 0 <= i < len(xs): raise Err(f"place {i} of a list of {len(xs) if isinstance(xs, list) else '?'}")
        xs = list(xs); xs[i] = v
        return xs
    def words(self, bs):
        if not isinstance(bs, list) or len(bs) % 4 or any(not isinstance(b, int) or isinstance(b, bool) or not 0 <= b < 256 for b in bs):
            raise Err("words of something that is not bytes, four to a word")
        return [bs[i] | bs[i + 1] << 8 | bs[i + 2] << 16 | bs[i + 3] << 24 for i in range(0, len(bs), 4)]
    def bytes_of(self, ws):
        if not isinstance(ws, list) or any(not isinstance(w, int) or isinstance(w, bool) or not 0 <= w <= M32 for w in ws):
            raise Err("bytes of something that is not 32-bit words")
        return [(w >> (8 * i)) & 0xFF for w in ws for i in range(4)]
    def bits(self, x): return Spec.number(x).bit_length()
    def div(self, x, y):
        nx, ny = Spec.number(x), Spec.number(y)
        if ny <= 0: raise Err("division by non-positive integer")
        return nx // ny
    def mod(self, x, y):
        nx, ny = Spec.number(x), Spec.number(y)
        if ny <= 0: raise Err("modulo by non-positive integer")
        return nx % ny
    def mul(self, x, y): return Spec.number(x) * Spec.number(y)
    def plain(self, x): return Spec.number(x)


def at(xs, i):
    if not isinstance(xs, list) or not isinstance(i, int) or not 0 <= i < len(xs): raise Err(f"place {i} of a list of {len(xs) if isinstance(xs, list) else '?'}")
    return xs[i]


def part(xs, a, b):
    if not isinstance(xs, list) or not isinstance(a, int) or not isinstance(b, int) or not 0 <= a <= b <= len(xs): raise Err(f"places {a} to {b} of a list of {len(xs) if isinstance(xs, list) else '?'}")
    return xs[a:b]


class Tail:
    def __init__(self, name, args): self.name, self.args = name, args


class Spec:
    def __init__(self, text):
        self.consts, self.fns, self.contracts = parse_file(text)
        self.fn_cache = {}
        self.fuel = None
        self.deep = 0
        numbers = Numbers()
        self.consts = {k: self.eval(numbers, e, {}) for k, e in self.consts.items()}

    def spend(self):
        if self.fuel is not None:
            self.fuel -= 1
            if self.fuel < 0: raise FuelExhausted("too much to follow here")

    def call(self, A, name, *args): return self.apply(A, name, list(args))

    def apply(self, A, name, args):
        if name in self.fns:
            self.spend()
            params, body = self.fns[name]
            if len(params) != len(args): raise Err(f"{name}: {len(params)} arguments expected")
            ckey = None
            if type(A) is Numbers and all(type(a) is int for a in args):
                ckey = (name, tuple(args))
                if ckey in self.fn_cache: return self.fn_cache[ckey]
            env = dict(zip(params, args))
            self.deep += 1
            try:
                if self.deep > DEEP: raise Err(f"{name}: a definition of itself that does not come to an end")
                if hasattr(A, "kept"): return A.kept(name, args, lambda: self.body(A, body, env))
                while True:
                    r = self.run(A, body, env, tail=True)
                    if not isinstance(r, Tail):
                        if ckey is not None and type(r) is int and len(self.fn_cache) < 65536:
                            self.fn_cache[ckey] = r
                        return r
                    self.spend()
                    params, body = self.fns[r.name]
                    if len(params) != len(r.args): raise Err(f"{r.name}: {len(params)} arguments expected")
                    env = dict(zip(params, r.args))
            finally: self.deep -= 1
        return self.builtin(A, name, args)

    def body(self, A, body, env): return self.run(A, body, env)

    def span(self, A, a, b, env):
        a, b = A.plain(self.eval(A, a, env)), A.plain(self.eval(A, b, env))
        return range(a, b)

    def builtin(self, A, name, args):
        if name == "word": return A.word(args[0])
        if name == "counter": return A.counter(args[0])
        if name == "words": return A.words(args[0])
        if name == "bits": return A.bits(args[0])
        if name == "lo": return A.lo(args[0])
        if name == "hi": return A.hi(args[0])
        if name == "len": return A.length(args[0])
        if name == "bytes_of": return A.bytes_of(args[0])
        if name in (".u16", ".u32", ".u64"):
            xs, o = args[0], self.number(args[1])
            return sum(self.number(A.index(xs, o + k)) << (8 * k) for k in range(int(name[2:]) // 8))
        if name == "le_bytes":
            w = self.number(args[0])
            if w not in (1, 2, 4, 8): raise Err(f"le_bytes width must be 1, 2, 4, or 8, not {w}")
            xs = args[1]
            if not isinstance(xs, list): raise Err("le_bytes expects a list")
            bound = 1 << (8 * w)
            out = []
            for x in xs:
                v = self.number(x)
                if not (0 <= v < bound): raise Err(f"le_bytes({w}, ...) element {v} out of range 0..{bound}")
                for b in range(w): out.append((v >> (8 * b)) & 0xFF)
            return out
        raise Err(f"no function {name}")

    @staticmethod
    def number(x):
        if not isinstance(x, int) or isinstance(x, bool): raise Err(f"a plain number expected, not {x!r}")
        return x

    @staticmethod
    def test(x):
        if x is not True and x is not False: raise Err("a condition that is not true or false")
        return x

    def run(self, A, body, env, tail=False):
        last = None
        for s in body:
            if s[0] == "set": env[s[1]] = self.eval(A, s[2], env); last = None
            else: last = self.last(A, s[1], env) if tail else self.eval(A, s[1], env)
        return last

    def last(self, A, e, env):
        if e[0] == "ifx":
            c = self.test(self.eval(A, e[1], env))
            return self.last(A, e[2] if c else e[3], env)
        if e[0] == "call" and e[1] in self.fns: return Tail(e[1], [self.eval(A, a, env) for a in e[2]])
        return self.eval(A, e, env)

    def eval(self, A, e, env):
        kind = e[0]
        if kind == "num": return e[1]
        if kind == "name":
            if e[1] in env: return env[e[1]]
            if e[1] in self.consts: return self.consts[e[1]]
            raise Err(f"no name {e[1]}")
        if kind == "let":
            inner = dict(env); inner[e[1]] = self.eval(A, e[2], env)
            return self.eval(A, e[3], inner)
        if kind == "call": return self.apply(A, e[1], [self.eval(A, a, env) for a in e[2]])
        if kind == "index":
            return A.index(self.eval(A, e[1], env), self.eval(A, e[2], env))
        if kind == "slice": return A.slice(self.eval(A, e[1], env), self.eval(A, e[2], env), self.eval(A, e[3], env))
        if kind == "with":
            cur = self.eval(A, e[1], env)
            for idx_e, val_e in e[2]:
                cur = A.put(cur, self.eval(A, idx_e, env), self.eval(A, val_e, env))
            return cur
        if kind == "list": return [self.eval(A, x, env) for x in e[1]]
        if kind == "each":
            out = []
            for i in self.span(A, e[3], e[4], env):
                self.spend()
                inner = dict(env); inner[e[2]] = i; out.append(self.eval(A, e[1], inner))
            return out
        if kind == "ifx":
            c = self.test(self.eval(A, e[1], env))
            return self.eval(A, e[2] if c else e[3], env)
        op, x = e[1], self.eval(A, e[2], env)
        if op == "&&": return self.test(x) and self.test(self.eval(A, e[3], env))
        if op == "||": return self.test(x) or self.test(self.eval(A, e[3], env))
        y = self.eval(A, e[3], env)
        if op in ("==", "!=", "<", "<=", ">", ">="): return A.compare(op, x, y)
        if op in ("+32", "-32", "*32", "+64", "-64", "*%"):
            nx, ny = self.number(x), self.number(y)
            if nx < 0 or ny < 0: raise Err(f"modular {op} on negative integer")
            if op == "+32": return (nx + ny) & M32
            if op == "-32": return (nx - ny) & M32
            if op == "*32": return (nx * ny) & M32
            if op == "+64": return (nx + ny) & M64
            if op == "-64": return (nx - ny) & M64
            return (nx * ny) & M64
        if op == ">>>32":
            nx, ny = self.number(x), self.number(y)
            if not (0 <= nx <= M32) or not (0 <= ny <= 32):
                raise Err("32-bit rotation out of range")
            return nx if ny in (0, 32) else ((nx >> ny) | (nx << (32 - ny))) & M32
        if op == ">>32":
            nx, ny = self.number(x), self.number(y)
            if nx < 0 or not (0 <= ny < 32):
                raise Err("32-bit shift out of range")
            return nx >> ny
        if op == ">>>":
            nx, ny = self.number(x), self.number(y)
            if not (0 <= nx <= M64) or not (0 <= ny <= 64):
                raise Err("64-bit rotation out of range")
            return nx if ny in (0, 64) else ((nx >> ny) | (nx << (64 - ny))) & M64
        if op == "+": return A.plus(x, y) if hasattr(A, "plus") else x + y
        if op == "-": return A.minus(x, y)
        if op == "*": return A.mul(x, y)
        if op == "/": return A.div(x, y)
        if op == "%": return A.mod(x, y)
        if op in ("|", "&", "^"):
            nx, ny = self.number(x), self.number(y)
            if nx < 0 or ny < 0: raise Err(f"bitwise {op} on negative integer")
            if op == "|": return nx | ny
            if op == "&": return nx & ny
            return nx ^ ny
        raise Err(f"no operator {op}")


def disjoint_pairs(c):
    pairs = {}
    for bufs, g in (c.get("disjoint") or []):
        for i in range(len(bufs)):
            for j in range(i + 1, len(bufs)):
                k = (bufs[i], bufs[j]) if bufs[i] < bufs[j] else (bufs[j], bufs[i])
                if g > pairs.get(k, 0):
                    pairs[k] = g
    return pairs
