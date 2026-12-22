#!/usr/bin/env python3
"""ode: internal specification evaluator over Ode 2.0 `.acc` contracts.

Parsing delegates strictly to `lang/ode2_ocl.py` (`lang/ode2_parse.py`) — zero pre-2.0
syntax (`def`, `layout`, `sequence`, `machine`, `number`, `returns`, `trace depends on`,
single-`=` `ensures`, `if ... then ... else`) is accepted.
"""
import os, sys

M32 = 0xFFFFFFFF
DEEP = 400
sys.setrecursionlimit(max(sys.getrecursionlimit(), 30000))

_LANG_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "lang")
if _LANG_DIR not in sys.path:
    sys.path.insert(0, _LANG_DIR)


class Err(Exception):
    pass


class FuelExhausted(Err):
    pass


LEVELS = [["||"], ["&&"], ["==", "!=", "<", "<=", ">", ">="], ["++"], ["|"], ["^"], ["&"], ["+", "-"], ["*", "*%", "/", "%"], [">>>", ">>"]]
OWN = {"word", "counter", "words", "nothing", "bits", "lo", "hi", "len", "ones", "pow", "word_bytes", "bytes_of", "le_bytes", "number.le", "failed", "reason"}


class Parser:
    """Ode 2.0 `.acc` parser adapter (strictly Ode 2.0; zero pre-2.0 syntax accepted)."""
    def __init__(self, text):
        self.text = text
        self.t = [("end", None, 0)]
        self.i = 0
        self.contracts = {}
        self.layouts = {}
        self.kinds = {}
        self.seqs = {}
        self.lemmas = {}

    def file(self):
        import ode2_ocl
        try:
            consts, fns, contracts = ode2_ocl.parse_ocl_file(self.text)
        except ode2_ocl.OclErr as exc:
            raise Err(str(exc)) from exc
        self.contracts = contracts
        return consts, fns, {}

    def expr(self):
        import ode2_ocl
        try:
            return ode2_ocl.parse_ocl_expr(self.text)
        except ode2_ocl.OclErr as exc:
            raise Err(str(exc)) from exc


def with_proof(text, inner):
    """Validate that helper `.acc` declarations in `inner` share no names with `text`, and parse combined Spec."""
    import ode2_parse
    mine = {t.val for t in ode2_parse.tokenize(text) if t.kind == "IDENT"}
    # Only the names of `inner` are needed here: what it means is read with `text`, which has its definitions.
    try:
        items = ode2_parse.parse_ocl(inner).items
    except ode2_parse.Ode2ParseErr as exc:
        raise Err(str(exc)) from exc
    for nm in (getattr(it, "name", None) for it in items):
        if nm is not None and nm in mine:
            raise Err(f"the proof's part declares {nm}, a name the reader's specification uses: it is refused")
    return Spec(text + "\n" + inner)


class Word:
    __slots__ = ("v",)
    def __init__(self, v): self.v = v
    def __eq__(self, o): return isinstance(o, Word) and self.v == o.v
    def __hash__(self): return hash(("word", self.v))
    def __repr__(self): return f"word({self.v})"


class Counter:
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi): self.lo, self.hi = lo, hi


class Numbers:
    def word(self, n): return Word(n & M32)
    def add(self, a, b): return Word((a.v + b.v) & M32)
    def xor(self, a, b): return Word(a.v ^ b.v)
    def and_(self, a, b): return Word(a.v & b.v)
    def or_(self, a, b): return Word(a.v | b.v)
    def rotr(self, a, n): return Word(((a.v >> n) | (a.v << (32 - n))) & M32)
    def shr(self, a, n): return Word((a.v & M32) >> n)
    def counter(self, n): return Counter(Word(n & M32), Word((n >> 32) & M32))
    def counter_add(self, t, n):
        v = (t.lo.v | t.hi.v << 32) + n
        return Counter(Word(v & M32), Word((v >> 32) & M32))
    def compare(self, op, a, b): return {"==": a == b, "!=": a != b, "<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[op]
    def minus(self, x, y):
        if x < y: raise Err(f"{x} - {y}: a number below zero")
        return x - y
    def length(self, x): return len(x)
    def index(self, x, i): return at(x, i)
    def slice(self, x, a, b): return part(x, a, b)
    def concat(self, x, y): return x + y
    def put(self, xs, i, v):
        if not isinstance(xs, list) or not isinstance(i, int) or not 0 <= i < len(xs): raise Err(f"place {i} of a list of {len(xs) if isinstance(xs, list) else '?'}")
        xs = list(xs); xs[i] = v
        return xs
    def words(self, bs):
        if len(bs) % 4 or any(not isinstance(b, int) or not 0 <= b < 256 for b in bs): raise Err("words of something that is not bytes, four to a word")
        return [Word(bs[i] | bs[i + 1] << 8 | bs[i + 2] << 16 | bs[i + 3] << 24) for i in range(0, len(bs), 4)]
    def bytes_of(self, ws):
        if any(not isinstance(w, Word) for w in ws): raise Err("bytes of something that is not words")
        return [(w.v >> (8 * i)) & 0xFF for w in ws for i in range(4)]
    def nothing(self, n): return [None] * n
    def bits(self, x): return Spec.number(x).bit_length()
    def div(self, x, y): return Spec.number(x) // Spec.number(y)
    def mod(self, x, y): return Spec.number(x) % Spec.number(y)
    def mul(self, x, y): return Spec.number(x) * Spec.number(y)
    def plain(self, x): return Spec.number(x)


def at(xs, i):
    if not isinstance(xs, list) or not isinstance(i, int) or not 0 <= i < len(xs): raise Err(f"place {i} of a list of {len(xs) if isinstance(xs, list) else '?'}")
    if xs[i] is None: raise Err(f"place {i} of a list: nothing was put there")
    return xs[i]


def part(xs, a, b):
    if not isinstance(xs, list) or not isinstance(a, int) or not isinstance(b, int) or not 0 <= a <= b <= len(xs): raise Err(f"places {a} to {b} of a list of {len(xs) if isinstance(xs, list) else '?'}")
    return xs[a:b]


class Tail:
    def __init__(self, name, args): self.name, self.args = name, args


class Fails(Exception):
    def __init__(self, reason): self.reason = reason


class Spec:
    def __init__(self, text):
        parser = Parser(text)
        self.consts, self.fns, self.machines = parser.file()
        self.contracts, self.layouts, self.kinds, self.turns = parser.contracts, {}, {}, 0
        self.seqs, self.seq_cache = {}, {}
        self.fn_cache = {}
        self.lemmas = {}
        self.fuel = None
        self.deep = 0
        numbers = Numbers()
        self.consts = {k: self.eval(numbers, e, {}) for k, e in self.consts.items()}

    def size_of_kind(self, kind, seen=frozenset()):
        if kind == "cv": return 32
        if kind == "block": return 64
        if kind in ("number", "byte"): return 8
        parts = kind.split()
        if len(parts) == 2 and parts[1] == "bytes" and parts[0].isdigit(): return int(parts[0])
        if len(parts) == 2 and parts[1] == "u32" and parts[0].isdigit(): return 4 * int(parts[0])
        raise Err(f"a kind whose size is not a plain number: {kind}")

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
        if name == "word": return args[0] if isinstance(args[0], Word) else A.word(args[0])
        if name == "counter": return args[0] if isinstance(args[0], Counter) else A.counter(args[0])
        if name == "words": return A.words(args[0])
        if name == "nothing": return A.nothing(self.number(args[0]))
        if name == "bits": return A.bits(args[0])
        if name == "lo": return args[0].lo
        if name == "hi": return args[0].hi
        if name == "len": return A.length(args[0])
        if name == "ones": return bin(self.number(args[0])).count("1")
        if name == "pow": return self.number(args[0]) ** self.number(args[1])
        if name == "word_bytes": return [(args[0].v >> (8 * i)) & 0xFF for i in range(4)]
        if name == "bytes_of": return A.bytes_of(args[0])
        if name == "number.le":      # (the number that bytes are, the lowest first)
            if not isinstance(args[0], list) or any(not isinstance(b, int) or not 0 <= b < 256 for b in args[0]): raise Err("number.le of something that is not bytes")
            return int.from_bytes(bytes(args[0]), "little")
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

    def run(self, A, body, env, tail=False):
        last = None
        for s in body:
            kind = s[0]
            if kind == "set": env[s[1]] = self.eval(A, s[2], env); last = None
            elif kind == "fails":
                c = self.eval(A, s[2], env)
                if c is not True and c is not False: raise Err("a condition that is not true or false")
                if c: raise Fails(self.eval(A, s[1], env))
                last = None
            else: last = self.last(A, s[1], env) if tail else self.eval(A, s[1], env)
        return last

    def last(self, A, e, env):
        if e[0] == "ifx":
            c = self.eval(A, e[1], env)
            if c is not True and c is not False: raise Err("a condition that is not true or false")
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
        if kind == "record": return {name: self.eval(A, x, env) for name, x in e[1]}
        if kind == "field":
            record = self.eval(A, e[1], env)
            if not isinstance(record, dict) or e[2] not in record: raise Err(f"no field {e[2]}")
            return record[e[2]]
        if kind == "each":
            out = []
            for i in self.span(A, e[3], e[4], env):
                self.spend()
                inner = dict(env); inner[e[2]] = i; out.append(self.eval(A, e[1], inner))
            return out
        if kind == "ifx":
            c = self.eval(A, e[1], env)
            if c is not True and c is not False: raise Err("a condition that is not true or false")
            return self.eval(A, e[2] if c else e[3], env)
        if kind == "not":
            c = self.eval(A, e[1], env)
            if c is not True and c is not False: raise Err("a condition that is not true or false")
            return not c
        op, x = e[1], self.eval(A, e[2], env)
        if op == "&&": return x is True and self.eval(A, e[3], env) is True
        if op == "||": return x is True or self.eval(A, e[3], env) is True
        y = self.eval(A, e[3], env)
        if op in ("==", "!=", "<", "<=", ">", ">="): return A.compare(op, x, y)
        if op == "++": return A.concat(x, y)
        if op == ">>>": return A.rotr(self.as_word(A, x), self.number(y))
        if op == ">>": return A.shr(self.as_word(A, x), self.number(y))
        words = isinstance(x, Word) or isinstance(y, Word)
        if op == "+" and isinstance(x, Counter): return A.counter_add(x, self.number(y))
        if op == "+" and words: return A.add(self.as_word(A, x), self.as_word(A, y))
        if op == "^" and words: return A.xor(self.as_word(A, x), self.as_word(A, y))
        if op == "&" and words: return A.and_(self.as_word(A, x), self.as_word(A, y))
        if op == "|" and words: return A.or_(self.as_word(A, x), self.as_word(A, y))
        if isinstance(x, Word) or isinstance(y, Word): raise Err(f"{op} of words")
        if op == "+": return A.plus(x, y) if hasattr(A, "plus") else x + y
        if op == "-": return A.minus(x, y)
        if op == "*": return A.mul(x, y)
        if op == "*%":
            if hasattr(A, "bits_of") and not (isinstance(x, int) and isinstance(y, int)): return A.bits_of(op, x, y)
            nx, ny = self.number(x), self.number(y)
            if nx < 0 or ny < 0: raise Err("wrapping multiply on negative integer")
            return (nx * ny) % (1 << 64)
        if op == "/": return A.div(x, y)
        if op == "%": return A.mod(x, y)
        if op in ("|", "&", "^") and hasattr(A, "bits_of") and not (isinstance(x, int) and isinstance(y, int)): return A.bits_of(op, x, y)
        if op in ("|", "&", "^"):
            nx, ny = self.number(x), self.number(y)
            if nx < 0 or ny < 0: raise Err(f"bitwise {op} on negative integer")
            if op == "|": return nx | ny
            if op == "&": return nx & ny
            return nx ^ ny
        raise Err(f"no operator {op}")

    @staticmethod
    def as_word(A, x): return x if isinstance(x, Word) else A.word(x)


def disjoint_pairs(c):
    pairs = {}
    for bufs, g in (c.get("disjoint") or []):
        for i in range(len(bufs)):
            for j in range(i + 1, len(bufs)):
                k = (bufs[i], bufs[j]) if bufs[i] < bufs[j] else (bufs[j], bufs[i])
                if g > pairs.get(k, 0):
                    pairs[k] = g
    return pairs
