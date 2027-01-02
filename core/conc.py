#!/usr/bin/env python3
"""conc: what each primitive of the table means on whole numbers, and a row's effect worked out on them.

Each primitive has one meaning, given here in a line or two (CONC). The comparison of the rows with a
processor (cross.py) uses exactly this meaning. The model of the machine in Lean must give the same results
(proof-core/test_machine.py), and what the Rust verifier claims at each instruction must be so of runs of
this file (proof-core/test_claims.py). No verification loads it."""
from table import M64, M32, UNKNOWN, REGISTERS, VECTORS, NUMBERS, WIDE, MASKS, SIZES, MOVES


class Fault(Exception):
    """The processor faults here: the row has no state after it."""


def on16(a):
    """The number, where it is a multiple of 16 (AArch64's stack pointer as the base of a load or store); a fault where it is not."""
    if a % 16: raise Fault("a stack pointer that is no multiple of 16 is the base of a load or store")
    return a


def ror32(x, n): x &= M32; n %= 32; return ((x >> n) | (x << (32 - n))) & M32


def ror64(x, n): x &= M64; n %= 64; return x if n == 0 else ((x >> n) | (x << (64 - n))) & M64


def shuffle_bytes(a, b):
    """Each byte of the result is the byte of a that the same byte of b names by its low four bits, or zero where that byte of b has its top bit set."""
    src = b"".join(w.to_bytes(4, "little") for w in a); by = b"".join(w.to_bytes(4, "little") for w in b)
    out = bytes(0 if m & 0x80 else src[m & 15] for m in by)
    return tuple(int.from_bytes(out[4 * k:4 * k + 4], "little") for k in range(4))


def blend_halves(a, b, i):
    """Each 16-bit half of the result is b's where the bit of i for it is set, else a's."""
    pick = lambda k: ((b if (i >> k) & 1 else a)[k // 2] >> (16 * (k % 2))) & 0xFFFF
    return tuple(pick(2 * k) | pick(2 * k + 1) << 16 for k in range(4))


def _sha_s0(x): return ror32(x, 7) ^ ror32(x, 18) ^ (x >> 3)
def _sha_s1(x): return ror32(x, 17) ^ ror32(x, 19) ^ (x >> 10)
def _sha_S0(a): return ror32(a, 2) ^ ror32(a, 13) ^ ror32(a, 22)
def _sha_S1(e): return ror32(e, 6) ^ ror32(e, 11) ^ ror32(e, 25)
def _sha_ch(e, f, g): return g ^ (e & (f ^ g))
def _sha_maj(a, b, c): return (a & b) ^ ((a ^ b) & c)


def _sha_round(a, b, c, d, e, f, g, h, wk):
    t1 = (h + _sha_S1(e) + _sha_ch(e, f, g) + wk) & M32
    t2 = (_sha_S0(a) + _sha_maj(a, b, c)) & M32
    return (t1 + t2) & M32, a, b, c, (d + t1) & M32, e, f, g


def sha256msg1(x, y):
    return ((x[0] + _sha_s0(x[1])) & M32, (x[1] + _sha_s0(x[2])) & M32,
            (x[2] + _sha_s0(x[3])) & M32, (x[3] + _sha_s0(y[0])) & M32)


def sha256msg2(x, z):
    r0 = (x[0] + _sha_s1(z[2])) & M32
    r1 = (x[1] + _sha_s1(z[3])) & M32
    r2 = (x[2] + _sha_s1(r0)) & M32
    r3 = (x[3] + _sha_s1(r1)) & M32
    return (r0, r1, r2, r3)


def sha256su1(x, y, z):
    t = ((x[0] + y[1]) & M32, (x[1] + y[2]) & M32, (x[2] + y[3]) & M32, (x[3] + z[0]) & M32)
    return sha256msg2(t, z)


def sha256rnds2(x, z, wk):
    a, b, c, d, e, f, g, h = z[3], z[2], x[3], x[2], z[1], z[0], x[1], x[0]
    a, b, c, d, e, f, g, h = _sha_round(a, b, c, d, e, f, g, h, wk[0])
    a, b, c, d, e, f, g, h = _sha_round(a, b, c, d, e, f, g, h, wk[1])
    return (f, e, b, a)


def sha256h(x, y, wk):
    a, b, c, d, e, f, g, h = x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3]
    for w in wk:
        a, b, c, d, e, f, g, h = _sha_round(a, b, c, d, e, f, g, h, w)
    return (a, b, c, d)


def sha256h2(x, y, wk):
    a, b, c, d, e, f, g, h = y[0], y[1], y[2], y[3], x[0], x[1], x[2], x[3]
    for w in wk:
        a, b, c, d, e, f, g, h = _sha_round(a, b, c, d, e, f, g, h, w)
    return (e, f, g, h)


def xar64(y, z, n):
    """Two 64-bit lanes (stored as four 32-bit lanes): XOR then rotate each 64-bit lane right by n % 64."""
    s = n % 64
    out = []
    for k in (0, 2):
        u = ((y[k] ^ z[k]) & M32) | (((y[k + 1] ^ z[k + 1]) & M32) << 32)
        r = u if s == 0 else ((u >> s) | (u << (64 - s))) & M64
        out.append(r & M32)
        out.append((r >> 32) & M32)
    return tuple(out)


def sri32(x, y, n):
    """Four 32-bit lanes: shift right and insert (keep top n bits of x, insert y >> n in low 32 - n bits)."""
    if n == 0: return tuple(b & M32 for b in y)
    if n >= 32: return tuple(a & M32 for a in x)
    mask = (M32 << (32 - n)) & M32
    return tuple(((a & mask) | ((b & M32) >> n)) & M32 for a, b in zip(x, y))


# The primitives: what each means on numbers. Lanes are tuples of 32-bit numbers, lane 0 the lowest.
CONC = {
    "add64": lambda a, b: (a + b) & M64, "sub64": lambda a, b: (a - b) & M64,
    "mul64": lambda a, b: (a * b) & M64,
    "and64": lambda a, b: a & b & M64, "or64": lambda a, b: (a | b) & M64, "xor64": lambda a, b: (a ^ b) & M64,
    "shl64": lambda a, n: (a << n) & M64, "shr64": lambda a, n: (a & M64) >> n, "ror64": ror64,
    "low32": lambda a: a & M32, "at": lambda a, n: (a + n) & M64,
    "equal": lambda a, b: int(a & M64 == b & M64), "below": lambda a, b: int(a & M64 < b & M64),
    "select": lambda c, a, b: a if c else b,
    "low8": lambda a: a & 0xFF, "sub8": lambda a, b: (a - b) & 0xFF, "on16": on16,
    "setlow8": lambda a, b: (a & ~0xFF & M64) | (b & 0xFF),
    "set16": lambda a, b, k: (((a & M64) & ~(0xFFFF << k)) | ((b & 0xFFFF) << k)) & M64,
    "add32": lambda a, b: (a + b) & M32, "xor32": lambda a, b: a ^ b, "and32": lambda a, b: a & b, "ror32": ror32,
    "shl32": lambda a, n: (a << n) & M32, "shr32": lambda a, n: a >> n, "or32": lambda a, b: a | b,
    "each32": lambda f, a, b: tuple(f(x, y) for x, y in zip(a, b if isinstance(b, tuple) else (b,) * len(a))),
    "lanes": lambda a, b, c, d: (a, b, c, d),
    "lanes_of64": lambda a: (a & M32, (a >> 32) & M32, 0, 0),
    "shuffle_bytes": shuffle_bytes, "blend_halves": blend_halves,
    "sha256msg1": sha256msg1, "sha256msg2": sha256msg2, "sha256su1": sha256su1,
    "sha256rnds2": sha256rnds2, "sha256h": sha256h, "sha256h2": sha256h2,
    "xar64": xar64, "sri32": sri32,
    # sixteen lanes
    "lane32": lambda a: a & M32, "spread16": lambda a: (a,) * 16, "zeros16": lambda: (0,) * 16,
    "ult32": lambda a, b: int(a < b), "choose16": lambda k, a, b: tuple(p if c else q for c, p, q in zip(k, a, b)),
} | MOVES


class State:
    """Numbers in registers and memory. g: the sixteen general registers by name; x: the vector registers,
    each sixteen 32-bit lanes; k: the mask registers, each sixteen bits; mem: {address: byte}; zf, cf; after a
    row has run, `to`: where a jump or a return by a register goes (None: the next instruction), `called`: the
    target of a call, `returned`. (A call that puts the address to come back to in a register leaves that
    register UNKNOWN here: where the instruction lies is not part of this state.)"""
    def __init__(self, g, x, mem, zf, cf, k=()):
        self.g, self.x, self.mem, self.zf, self.cf, self.k = dict(g), dict(x), dict(mem), zf, cf, dict(k)
        self.to, self.called, self.returned = None, None, False


def run(row, bind, s, trace=None):
    """The state after one instance of ROW (bind: placeholder -> register name, vector number or number)
    from state S. A part the row says nothing of is UNKNOWN afterwards. If `trace` is a list, each memory
    read or write appends ("R"|"W", address, size)."""
    def value(e):
        if e[0] == "number": return e[1]
        if e[0] == "lane": return s.x[bind[e[1]]][e[2]]
        if e[0] == "name":
            n = e[1]
            if n == UNKNOWN: return UNKNOWN
            if n in CONC: return CONC[n]
            if n in REGISTERS: return s.g[bind[n]]
            if n in VECTORS: return s.x[bind[n]][:4]
            if n in WIDE: return s.x[bind[WIDE[n]]]
            if n in MASKS: return s.k[bind[n]]
            if n in NUMBERS: return bind[n] & M64 if isinstance(bind[n], int) else bind[n]
            if n in ("zf", "cf"): return getattr(s, n)
            if n == "nzf": return int(not bool(s.zf))
            if n == "ncf": return int(not bool(s.cf))
            if n == "hi": return int((not bool(s.cf)) and (not bool(s.zf)))
            if n == "nhi": return int(bool(s.cf) or bool(s.zf))
            if n == "xmm0": return s.x[0][:4]
            return s.g[n]
        name, args = e[1], [value(a) for a in e[2]]
        if name in SIZES:
            at, size = sum(args) & M64, SIZES[name]
            if trace is not None: trace.append(("R", at, size))
            raw = int.from_bytes(bytes(s.mem[at + k] for k in range(size)), "little")
            return tuple((raw >> (32 * k)) & M32 for k in range(size // 4)) if size >= 16 else raw
        return CONC[name](*args)
    for st in row.effect:
        if st[0] == "jump":
            if st[2] is None or (((not bool(s.cf)) and (not bool(s.zf))) if st[2][0] == "hi" else bool(getattr(s, st[2][0]))) == st[2][1]:
                s.to = value(st[1])
            continue
        if st[0] == "call":
            s.called = value(st[1])
            if len(st) == 3: s.g[st[2]] = UNKNOWN
            continue
        if st[0] == "return":
            s.returned = True
            if len(st) == 2: s.to = s.g[st[1]]
            continue
        if st[0] == "nothing": continue
        if st[0] == "syscall": raise Fault("syscall cannot run in a pure function")
        if st[0] == "touch":
            if trace is not None: trace.append(("P", sum(value(a) for a in st[1]) & M64, 1))
            continue
        _, lhs, rhs = st
        v = value(rhs)
        if lhs[0] == "call":
            at, size = sum(value(a) for a in lhs[2]) & M64, SIZES[lhs[1]]
            if lhs[1] == "mem128a" and (at & 15): raise Fault("unaligned 128-bit memory access")
            if lhs[1] == "mem512a" and (at & 63): raise Fault("unaligned 512-bit memory access")
            if trace is not None: trace.append(("W", at, size))
            raw = sum(w << (32 * k) for k, w in enumerate(v)) if size >= 16 else v
            for k in range(size): s.mem[at + k] = (raw >> (8 * k)) & 0xFF
        elif lhs[1] in REGISTERS: s.g[bind[lhs[1]]] = v if v == UNKNOWN else v & M64
        elif lhs[1] in VECTORS: s.x[bind[lhs[1]]] = tuple(v) + (UNKNOWN,) * 12        # of the bits above 127 the row says nothing
        elif lhs[1] in WIDE: s.x[bind[WIDE[lhs[1]]]] = tuple(v)
        elif lhs[1] in MASKS: s.k[bind[lhs[1]]] = tuple(v)
        elif lhs[1] in ("zf", "cf"): setattr(s, lhs[1], v)
        elif lhs[1] == "above128":
            for r in range(16): s.x[r] = tuple(s.x[r][:4]) + (v,) * 12
        else: s.g[lhs[1]] = v if v == UNKNOWN else v & M64
    return s
