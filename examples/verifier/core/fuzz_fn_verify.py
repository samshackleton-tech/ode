#!/usr/bin/env python3
"""Looks for an object that `./accord-verify-ode` shows and that does not keep its contract.

It makes functions of many kinds, right and wrong, changes them and their proofs at random, and asks for a verdict. What is shown is
run, on numbers at the edges of what its contract allows, and becomes a start for more changes. It runs in an emulator made
of the instruction tables alone (`fn_emulate.py`), and a part on this processor too, which has to agree.

    ./ode pack examples/verifier/core/fn_verify.ode --store examples/gate --out ode_verify.o
    python3 examples/verifier/core/fuzz_fn_verify.py ode_verify.o [--seconds 60] [--workers N] [--seed 1]

How much this can find was measured by planting errors in the verifier, one at a time (README.md).
"""
import argparse
import copy
import multiprocessing
import os
import random
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fn_emulate import KEPT, M64, PASSED, REGISTERS, edges, emulate, fault, immediates, read  # noqa: E402
from fn_objects import HOST, JUMPS, Runner, Verifier, assemble, contract, jump, link, name_of, write_object  # noqa: E402

WAYS = {"always": ("jmp", "b"), "e": ("je", "b_eq"), "ne": ("jne", "b_ne"), "b": ("jb", "b_lo"), "ae": ("jae", "b_hs"), "a": ("ja", "b_hi"), "be": ("jbe", "b_ls")}
KIND = {name: kind for kind, names in WAYS.items() for name in names}
OPPOSITE = {"e": "ne", "ne": "e", "b": "ae", "ae": "b", "a": "be", "be": "a"}
COMMON = {"x86_64": ("rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9"), "arm64": ("x0", "x1", "x2", "x3", "x8", "x9", "x10")}
FREE = {"x86_64": ("r8", "r9", "r10", "r11"), "arm64": ("x8", "x9", "x10", "x11")}            # neither parameters nor results
NUMBERED = {arch: registers + [None] * (32 - len(registers)) for arch, registers in REGISTERS.items()}         # by the numbers the verifier gives them
NUMBERS = (0, 1, 2, 3, 5, 7, 8, 10, 15, 16, 24, 32, 42, 43, 50, 99, 100, 101, 127, 128, 199, 200, 255, 256, 257, 1000, 4095, 65535, 2**31 - 1)
_ASSEMBLED = {}


def written(arch, line):
    if (arch, line) not in _ASSEMBLED:
        try: _ASSEMBLED[arch, line] = assemble(arch, line)
        except Exception: _ASSEMBLED[arch, line] = b""                  # the assembler has no such instruction
    return _ASSEMBLED[arch, line]


class Function:
    """A function as a list of instructions: bytes, or a jump `[its row's name, the number of the instruction it goes to]`, or
    `"call"`.

    `params`, `gives`, `stack`, `shows`: what its contract says, as in `fn_emulate.fault`. `proof`: its lines; `["place", n]`
    names the instruction the loop starts at. `calls`: the function it calls."""
    def __init__(self, arch, items, params, gives, stack=0, proof=(), shows=True, calls=None):
        self.arch, self.items, self.params, self.gives, self.stack, self.shows, self.calls = arch, items, params, gives, stack, shows, calls
        self.proof, self.moved = list(proof), []                        # moved: relocations set wrongly: (which, by how much, addend's change)

    def copy(self):
        f = copy.copy(self)
        f.items, f.proof = ([list(i) if isinstance(i, list) else i for i in part] for part in (self.items, self.proof))
        f.params, f.moved = list(self.params), list(self.moved)
        return f

    def code(self):
        """(the code, where each instruction starts, the relocations)"""
        x86 = self.arch == "x86_64"
        starts = [0]
        for i in self.items: starts.append(starts[-1] + (len(i) if isinstance(i, bytes) else 4 if not x86 else 5 if i == "call" else 2))
        out, relocs = bytearray(), []
        for at, i in zip(starts, self.items):
            if isinstance(i, bytes): out += i
            elif i == "call":
                relocs.append((at + 1, -4) if x86 else (at, 0))
                out += b"\xE8\0\0\0\0" if x86 else b"\0\0\0\x94"
            else:
                out += jump(self.arch, i[0], starts[min(i[1], len(self.items))] - at)
        for which, by, add in self.moved:
            if which < len(relocs): relocs[which] = (relocs[which][0] + by & M64, relocs[which][1] + add)
            else: relocs.append((by & 0x3F, (-4 if x86 else 0) + add))
        return bytes(out), starts, relocs

    def loops(self, at=0):
        """Where its loop starts, if its code stands at `at`, and the register that grows, as the verifier reads the proof: of each kind of line the last counts."""
        place, grows, numbered = None, None, NUMBERED[self.arch]
        code, starts, _ = self.code()
        for line in self.proof:
            if isinstance(line, list): place = at + starts[min(line[1], len(self.items))]
            elif line.startswith("decreases"):
                kind, value = line.split(")")[1].strip(" (").split(" ")
                if kind == "num": grows = numbered[min(int(value), 2**32 - 1) % 32 if value.isdigit() else 0]
                else: grows = dict(zip(("a0", "a1", "a2", "a3"), PASSED[self.arch])).get(value, value if value in numbered and value not in ("rsp", "x18") else numbered[0])
        return ({place: grows} if place is not None and grows else {}) | (self.calls.loops(at + len(code) + -len(code) % 16) if self.calls else {})

    def accord(self):
        params = ", ".join(f"a{k}: {'vartime ' if p[0] else ''}u64" + ("" if p[1] is None else f" in {p[1]}..{p[2] + 1}") for k, p in enumerate(self.params))
        number = isinstance(self.gives, int)
        return contract("f0()" if number else f"a{self.gives[1]}", params, ret="vartime u64" if self.shows else "u64", stack=self.stack, value=self.gives if number else None)

    def object(self):
        code, starts, relocs = self.code()
        lines = [f"place {starts[min(i[1], len(starts) - 1)]}" if isinstance(i, list) else i for i in self.proof]
        prf = ("for accord_x\n" + "".join(line + "\n" for line in lines)).encode()
        return code, write_object(self.arch, code, self.accord(), prf, self.calls.accord() if self.calls else None, relocs)


def terms(f):
    """What the contract of a function of `fn_cases.py` says, as `fn_emulate.fault` wants it: parameters, result, stack, whether the result may show."""
    text = f.acc.decode()
    text = text[text.index("contract ("):]
    params = []
    for p in filter(None, text[10:text.index(") ->")].split(", ")):
        kind = p.split(": ")[1]
        if kind.startswith("[]"): params += [(True, None, None)] * 2    # an address and a length
        else:
            lo, hi = (int(v) for v in kind.split(" in ")[1].split("..")) if " in " in kind else (None, 1)
            params.append((kind.startswith("vartime"), lo, None if lo is None else hi - 1))
    gives = text[text.index("result == ") + 10:].split("\n")[0]
    return params, ("a", int(gives[1])) if gives[0] == "a" else f.says, int(text[text.index("stack(") + 6:].split(")")[0]), ") -> vartime" in text


def of(f):
    """The function as one that can be changed."""
    params, gives, stack, shows = terms(f)
    starts, items, at = [], [], 0
    while at < len(f.code):
        starts.append(at)
        at += read(f.arch, f.code, at)[0]
    for at in starts:
        size, row, bind = read(f.arch, f.code, at)
        items.append([row.name, starts.index(bind["I"])] if row.name in JUMPS[f.arch] else "call" if row.name in ("call", "bl") else bytes(f.code[at:at + size]))
    proof = [["place", starts.index(int(line.split()[1]))] if line.startswith("place ") else line for line in f.prf.decode().splitlines()[1:]]
    return Function(f.arch, items, params, gives, stack, proof, shows, f.alice and of(f.alice))


def starts():
    """The functions that `fn_cases.py` has for right."""
    import fn_cases
    return [of(c.good) for c in fn_cases.cases() if c.tag != "AJ"]       # (its jump goes over bytes that are no instruction of the table)


# --- Making functions ---

class Program:
    """Builds a function for either machine."""
    def __init__(self, rng, arch):
        self.rng, self.arch, self.items, self.labels, self.loop, self.stack = rng, arch, [], {}, None, 0
        self.result, self.passed = REGISTERS[arch][0], PASSED[arch]

    def put(self, line):
        new = written(self.arch, line)
        if new: self.items.append(new)

    def set(self, d, v): self.put(f"mov {d}, {v if isinstance(v, str) or self.arch == 'x86_64' else min(v, 65535)}")
    def compare(self, a, v): self.put(f"cmp {a}, {v}")

    def op(self, name, d, v):
        if v == 0 and self.rng.random() < 0.8: return
        self.put(f"{name} {d}, {v}" if self.arch == "x86_64" else f"{name} {d}, {d}, {v}")

    def select(self, d, s, kind):
        """`d := s` if the condition holds."""
        arm = {"e": "eq", "ne": "ne", "b": "lo", "ae": "hs", "a": "hi", "be": "ls"}[kind]
        self.put(f"cmov{kind} {d}, {s}" if self.arch == "x86_64" else f"csel {d}, {s}, {d}, {arm}")

    def some(self, numbers=NUMBERS):
        self.items.append(some_instruction(self.rng, self.arch, numbers, plain=True))

    def save(self, r):
        self.put(f"push {r}" if self.arch == "x86_64" else "sub sp, sp, 16")
        if self.arch == "arm64": self.put(f"str {r}, [sp]")
        self.stack += 8 if self.arch == "x86_64" else 16

    def load(self, r):
        if self.arch == "arm64": self.put(f"ldr {r}, [sp]")
        self.put(f"pop {r}" if self.arch == "x86_64" else "add sp, sp, 16")

    def room(self):
        """A stack slot that nothing is written to."""
        self.put("sub rsp, 8" if self.arch == "x86_64" else "sub sp, sp, 16")
        self.stack += 8 if self.arch == "x86_64" else 16

    def choose(self, d, s, a, b, between=None):
        """Compares `a` with `b`; perhaps does something else (or `between`); then `d := s` on a condition of the comparison."""
        rng = self.rng
        self.compare(a, b)
        how = rng.random()
        if between: between()
        elif how < 0.15: self.some(NUMBERS[:9])
        elif how < 0.25:
            self.room()
            if self.arch == "x86_64" and rng.random() < 0.5: self.compare(a, b)
            self.put("add rsp, 8" if self.arch == "x86_64" else "add sp, sp, 16")
        elif how < 0.3:
            r = rng.choice(COMMON[self.arch])
            self.save(r)
            self.load(r)
        self.select(d, s, rng.choice(list(OPPOSITE)))

    def label(self, name): self.labels[name] = len(self.items)

    def jump(self, kind, label):
        self.items.append([WAYS[kind][self.arch == "arm64"], label])

    def call(self):
        """With what a call needs around it."""
        if self.arch == "x86_64": self.put("sub rsp, 8")
        else:
            self.put("sub sp, sp, 16")
            self.put("str x30, [sp, 8]")
        self.items.append("call")
        if self.arch == "arm64": self.put("ldr x30, [sp, 8]")
        self.put("add rsp, 8" if self.arch == "x86_64" else "add sp, sp, 16")
        self.stack += 16

    def ends(self, v):
        if v is not None: self.set(self.result, v)
        self.put("ret")

    def function(self, params, gives, proof=(), calls=None):
        items = [[i[0], self.labels[i[1]]] if isinstance(i, list) else i for i in self.items if i]
        return Function(self.arch, items, params, gives, self.stack, proof, calls=calls, shows=self.rng.random() < 0.8)


def some_instruction(rng, arch, numbers, plain=False):
    """`plain`: one on the common registers alone."""
    n = rng.choice(NUMBERS if rng.random() < 0.5 else numbers)
    r = lambda: rng.choice(COMMON[arch] if plain or rng.random() < 0.85 else REGISTERS[arch])
    if arch == "x86_64":
        lines = [f"mov {r()}, {n}", f"mov {r()}, {r()}", f"{rng.choice(('add', 'sub', 'and', 'or', 'xor', 'cmp'))} {r()}, {r()}",
                 f"{rng.choice(('add', 'sub', 'cmp'))} {r()}, {n}", f"cmp {r()}, {n}", f"{rng.choice(('cmove', 'cmovne', 'cmovb', 'cmovae', 'cmova', 'cmovbe'))} {r()}, {r()}"]
        rest = [f"push {r()}", f"pop {r()}", f"{rng.choice(('add', 'sub'))} rsp, {rng.choice((8, 16, 24))}", "nop", "ret"]
    else:
        lines = [f"mov {r()}, {min(n, 65535)}", f"mov {r()}, {r()}", f"{rng.choice(('add', 'sub', 'and', 'orr', 'eor'))} {r()}, {r()}, {r()}",
                 f"{rng.choice(('add', 'sub'))} {r()}, {r()}, {min(n, 4095)}", f"cmp {r()}, {r()}", f"cmp {r()}, {min(n, 4095)}",
                 f"csel {r()}, {r()}, {r()}, {rng.choice(('eq', 'ne', 'hs', 'lo', 'hi', 'ls'))}"]
        rest = [f"{rng.choice(('str', 'ldr'))} {r()}, [sp, {8 * rng.randrange(5)}]", f"{rng.choice(('add', 'sub'))} sp, sp, {rng.choice((16, 32))}", "nop", "ret"]
    new = written(arch, rng.choice(lines if plain else lines + rest))
    return flipped(rng, new) if new and rng.random() < 0.15 else new


def flipped(rng, instruction):
    """With one bit changed: another register or number, or another instruction, or none."""
    b = bytearray(instruction)
    b[rng.randrange(len(b))] ^= 1 << rng.randrange(8)
    return bytes(b)


def some_param(rng, whole=0.15):
    lo = rng.choice((0, 0, 1, 5, 50, 100))
    return (rng.random() < 0.85, None, None) if rng.random() < whole else (rng.random() < 0.85, lo, lo + rng.choice((0, 1, 7, 49, 100)))


def some_numbers(rng, p):
    """Sets the common registers and works on them."""
    small = rng.choice((NUMBERS[:12], NUMBERS, rng.sample(NUMBERS, 3)))        # of three, two are often equal
    for r in COMMON[p.arch]: p.set(r, rng.choice(small))
    for _ in range(rng.randrange(1, 14)):
        p.some(small)
        if rng.random() < 0.25: p.choose(*rng.sample(COMMON[p.arch], 3), rng.choice((rng.choice(COMMON[p.arch]), rng.choice(small))))
    p.ends(rng.choice(COMMON[p.arch]))
    return p.function([], 1)


def some_moves(rng, p):
    """Moves its parameters about, over the stack too, and works on them; may ask something of what comes of it."""
    params = [some_param(rng) for _ in range(rng.randrange(1, 4))]
    small = NUMBERS[:9]
    saved = 0
    for _ in range(rng.randrange(1, 9)):
        how = rng.random()
        if how < 0.15:
            if how < 0.12: p.save(rng.choice(COMMON[p.arch]))
            else: p.room()
            saved += 1
        elif how < 0.3 and saved:
            p.load(rng.choice(COMMON[p.arch]))
            saved -= 1
        elif how < 0.5: p.op(rng.choice(("add", "sub")), rng.choice(COMMON[p.arch]), rng.choice(small))
        elif how < 0.6:
            d, s, a = rng.sample(COMMON[p.arch], 3)
            for r in (d, s): p.set(r, rng.choice(small))
            p.choose(d, s, a, rng.choice(small))
        else: p.some(small)
    for _ in range(saved): p.load(rng.choice(COMMON[p.arch]))
    if rng.random() < 0.5:
        p.ends(rng.choice(COMMON[p.arch]))
        return p.function(params, ("a", rng.randrange(len(params))))
    p.compare(rng.choice(COMMON[p.arch]), rng.choice(small))
    p.jump(rng.choice(list(WAYS)[1:]), "far")
    p.ends(8)
    p.label("far")
    p.ends(8)
    return p.function(params, 8)


def some_branch(rng, p):
    """Compares a parameter, something added to it, with a number near its bounds, and returns one of two numbers, or one alone.
    Its contract has one of them: that is right if the other way is never gone."""
    k = rng.randrange(2)
    params = [some_param(rng) for _ in range(k)] + [some_param(rng, 0.25)]
    _, lo, hi = params[k]
    reg = rng.choice(FREE[p.arch])
    add, take = rng.choice((0, 0, 1, 3, 50)), rng.choice((0, 0, 1, 2, 5, 60))
    c = max(0, rng.choice((lo or 0, hi or 1)) + add - take + rng.choice((-1, 0, 0, 1, 2)))
    if rng.random() < 0.15: c = rng.choice((0, 1, add, max(0, add - 1)))
    p.set(reg, p.passed[k])
    for name, n in rng.sample((("add", add), ("sub", take)), 2): p.op(name, reg, n)
    if rng.random() < 0.2:
        p.save(reg)
        p.load(reg)
    p.compare(reg, c)
    one = rng.choice(NUMBERS[:-1])
    two = one if rng.random() < 0.3 else rng.choice(NUMBERS[:-1])
    p.jump(rng.choice(list(WAYS)[1:]), "far")
    p.ends(one)
    p.label("far")
    p.ends(two)
    return p.function(params, rng.choice((one, two)))


def never(rng, kind, least, most):
    """A number that nothing from `least` to `most` is in the relation `kind` to; or, now and then, one beside it."""
    c = {"b": least, "ae": most + 1, "a": most, "be": least - 1, "e": rng.choice((least - 1, most + 1)), "ne": least}[kind]
    return max(0, c + (rng.choice((-1, 1)) if rng.random() < 0.25 else 0))


def some_sum(rng, p):
    """The sum or difference of two parameters against a number near its bounds; before that, perhaps, one of the parameters."""
    params = [some_param(rng, 0.2), some_param(rng, 0.2)]
    one, two = rng.choice(NUMBERS[:-1]), rng.choice(NUMBERS[:-1])
    lo, hi = [q[1] or 0 for q in params], [100 if q[2] is None else q[2] for q in params]
    minus = rng.random() < 0.5
    if minus and params[0][1] is not None and rng.random() < 0.8:       # so that it does not fall below 0
        lo[0], hi[0] = lo[0] + hi[1], hi[0] + hi[1]
        params[0] = params[0][0], lo[0], hi[0]
    if rng.random() < 0.5 or params[0][1] is None or params[1][1] is None:      # a bound that the code finds
        k = 0 if params[0][1] is None else 1 if params[1][1] is None else rng.randrange(2)
        c = rng.randint(lo[k], hi[k])
        p.compare(p.passed[k], c)
        kind = rng.choice(("b", "ae", "a", "be"))
        p.jump(kind, "out")
        if kind in ("b", "be"): lo[k] = c + (kind == "be")
        else: hi[k] = c - (kind == "ae")
    reg = rng.choice(FREE[p.arch])
    p.set(reg, p.passed[0])
    p.op("sub" if minus else "add", reg, p.passed[1])
    least, most = (lo[0] - hi[1], hi[0] - lo[1]) if minus else (lo[0] + lo[1], hi[0] + hi[1])
    what = rng.random()
    if what < 0.25:                                                     # a question about the sum, then one about the first parameter
        p.compare(reg, rng.randint(max(0, least), max(0, least, most)))
        p.jump(rng.choice(("b", "ae", "a", "be")), "out")
        reg, least, most = p.passed[0], lo[0], hi[0]
    kind, dead = rng.choice(list(OPPOSITE)), rng.choice(("jump", "on"))
    if what > 0.8:                                                      # the sum against the first parameter: is it less? more?
        p.compare(reg, p.passed[0])
        if rng.random() < 0.8: kind, dead = rng.choice((("a", "jump"), ("be", "on")) if minus else (("b", "jump"), ("ae", "on")))
    else: p.compare(reg, never(rng, kind if dead == "jump" else OPPOSITE[kind], least, most))
    p.jump(kind, "far")
    p.ends(two if dead == "on" else one)
    p.label("far")
    p.ends(one if dead == "on" else two)
    p.label("out")
    p.ends(one)
    return p.function(params, one)


def some_call(rng, p):
    """Bob's function: what it passes is a parameter of its own with something added, or a number. Alice's returns what her
    contract says as long as she gets what it asks for."""
    a = Program(rng, p.arch)
    k = rng.randrange(2)
    hers = [some_param(rng) for _ in range(k)] + [some_param(rng, 0)]
    says = rng.choice(NUMBERS[:-1])
    shown, lo, hi = hers[k]
    hers[k] = True, lo, hi
    for kind, c in ("a", hi), ("b", lo):
        if kind == "b" and lo == 0: continue
        a.compare(a.passed[k], c)
        a.jump(kind, "bad")
    if hi > lo and rng.random() < 0.5:                                  # what she is given shows in the trace
        a.compare(a.passed[k], rng.randint(lo + 1, hi))
        a.jump(rng.choice(("b", "ae")), "other")
        a.put("nop")
        a.label("other")
    for _ in range(rng.randrange(3)): a.set(rng.choice(FREE[p.arch] + COMMON[p.arch][1:]), rng.choice(NUMBERS[:-1]))
    a.ends(says)
    a.label("bad")
    a.ends(says + 1)
    alice = a.function(hers, says)
    alice.shows = True

    mine = [some_param(rng) for _ in range(rng.randrange(3))]
    for _ in range(rng.randrange(3)): p.some(NUMBERS[:9])
    for n in range(k + 1):
        if mine and rng.random() < 0.7:
            which = rng.randrange(len(mine))
            p.set(p.passed[n], p.passed[which])
            if mine[which][1] is not None:
                off = rng.choice((lo - mine[which][1], hi - mine[which][2])) + rng.choice((-1, 0, 0, 1)) if n == k else 0
                p.op("add" if off > 0 else "sub", p.passed[n], abs(off))
        else: p.set(p.passed[n], rng.choice((lo, hi, hi + 1, max(0, lo - 1), 7)))
    over = rng.choice(COMMON[p.arch][1:] + FREE[p.arch]) if rng.random() < 0.3 and k == 0 else None        # kept over the call
    more = 10 if over else rng.choice((0, 0, 1, 10))
    if over: p.set(over, more)
    if rng.random() < 0.15:
        r, s = rng.sample([r for r in FREE[p.arch] if r != over], 2)
        p.set(r, rng.choice(NUMBERS[:9]))
        def between():
            p.call()
            p.set(s, rng.choice(NUMBERS[:9]))
        p.choose(p.result, s, r, rng.choice(NUMBERS[:9]), between)
    else: p.call()
    if rng.random() < 0.15: p.some(NUMBERS[:9])
    p.op("add", p.result, over or more)
    if rng.random() < 0.3:
        p.jump(rng.choice(list(WAYS)[1:]), "far")
        p.label("far")
    p.ends(None)
    f = p.function(mine, says + more, calls=alice)
    f.stack += alice.stack
    return f


def keeps_line(rng, arch, changed):
    """That a loop keeps every register but these; now and then not all of them, or one more."""
    kept = [r for r in REGISTERS[arch] if r not in (*changed, "x18") and rng.random() < 0.99]
    return "keep " + " ".join(kept + [rng.choice(REGISTERS[arch])] * (rng.random() < 0.05))


def some_loop(rng, p):
    """Counts up to a parameter or a number; may add up beside it, and keep things in registers and on the stack."""
    odd = lambda right, *others: rng.choice(others) if rng.random() < 0.08 else right
    params = [some_param(rng, 0), some_param(rng, 0)]
    count, total, end, other = rng.sample(FREE[p.arch], 4)
    begin = rng.choice((0, 0, 0, params[0][1]))
    limit = "a0" if rng.random() < 0.8 else rng.choice((3, 10))
    beyond = rng.choice((1, 2)) if limit == "a0" and rng.random() < 0.15 else 0         # it counts to something more than the parameter
    adds, keeps = rng.random() < 0.5, rng.random() < 0.5               # a second counter; the second parameter kept for after the loop
    stacked = keeps and rng.random() < 0.6
    for line in rng.sample(((count, odd(begin, 1, 2)), (total, rng.choice((begin, begin, begin, 0, 5))), (end, p.passed[0] if limit == "a0" else limit), (other, p.passed[1])), 4): p.set(*line)
    p.op("add", end, beyond)
    if rng.random() < 0.1: p.op("add", rng.choice((other, total)), rng.choice((1, 5)))
    if stacked: p.save(other)
    if rng.random() < 0.2: p.compare(count, end)
    asks = rng.random() < 0.12                                         # a question that has one answer, asked in the loop or before it
    if asks:
        lo, hi = params[1][1:]
        kind = rng.choice(list(OPPOSITE))
        c = never(rng, kind, lo, hi)
        if rng.random() < 0.6: p.compare(p.passed[1], c)
    p.label("head")
    p.loop = len(p.items)
    if asks:
        if rng.random() < 0.5: p.compare(p.passed[1], c)
        p.jump(kind, "never")
    if rng.random() < 0.93: p.compare(count, end)
    p.jump(odd("ae", "e", "a", "be"), "exit")
    if rng.random() < 0.15:                                            # another way out, or on
        p.compare(rng.choice((other, total, count)), 7)
        p.jump(rng.choice(("e", "b", "a")), rng.choice(("exit", "on")))
        p.label("on")
    if stacked and rng.random() < 0.5:
        p.load(odd(other, total))
        p.save(odd(other, total, count, end))
        p.stack //= 2
    if rng.random() < 0.15: p.some(NUMBERS[:9])
    if adds: p.op("add", total, odd(1, 0, 2))
    if rng.random() < 0.95: p.op("add", count, odd(1, 2))
    p.jump("always", "head")
    p.label("exit")
    if stacked: p.load(odd(other, total))
    result = rng.choice([count, 42] + [total] * adds + [other, other] * keeps)
    names = [n for n, changes in ((count, True), (total, adds), (other, stacked)) if changes and rng.random() < 0.95]
    if result == 42 and rng.random() < 0.6:                            # what is known by now, of a parameter or of a variable?
        lo, hi = params[rng.randrange(2)][1:]
        kind, dead = rng.choice(list(OPPOSITE)), rng.choice(("jump", "on"))
        reg = rng.choice(p.passed[:2] + names * 2)
        if rng.random() < 0.3: p.compare(reg, rng.choice(p.passed[:2] + names))
        else: p.compare(reg, never(rng, kind if dead == "jump" else OPPOSITE[kind], lo, rng.choice((hi, 3, 10))))
        p.jump(kind, "far")
        p.ends(43 if dead == "on" else 42)
        p.label("far")
        p.ends(42 if dead == "on" else 43)
    else: p.ends(result)
    p.label("never")
    p.ends(43)
    atom = lambda v: f"(num {v})" if isinstance(v, int) else f"(name {v})"
    facts = [(odd("<=", "<", "=="), count, limit)] + [("<=", begin, count)] * (rng.random() < 0.6) + [(rng.choice(("==", "==", "<=", ">=")), total, count)] * adds + [("==", other, "a1")] * stacked
    if beyond: facts[0] = "<=", count, end
    if rng.random() < 0.15: facts.append(rng.choice((("==", total, begin), ("<=", total, limit), ("==", other, 3), ("<=", 1, count), ("<=", count, "a1"), ("<=", count, 10), ("<=", "a1", other), (">=", total, "a0"))))
    lines = [["place", p.loop], *(f"name {n} {n}" for n in names), *(f"fact (bin {o} {atom(a)} {atom(b)})" for o, a, b in facts), keeps_line(rng, p.arch, names), f"decreases (bin - {atom(limit)} {atom(count)})"]
    return p.function(params, 42 if result == 42 else ("a", 1) if result == other else ("a", 0) if limit == "a0" else limit, lines)


def some_rounds(rng, p):
    """Counts up to a parameter, and calls another function in every round. What it needs after a call is, mostly, in registers that
    a called function keeps."""
    a = Program(rng, p.arch)
    for _ in range(rng.randrange(4)): a.set(rng.choice(FREE[p.arch] + COMMON[p.arch][1:]), rng.choice(NUMBERS[:9]))
    says = rng.choice(NUMBERS[:-1])
    a.ends(says)
    alice = a.function([], says)
    alice.shows = True

    params = [some_param(rng, 0), some_param(rng, 0)]
    kept = rng.sample([r for r in KEPT[p.arch] if r not in ("rbp", "x29")], 3)
    count, limit, other = (rng.choice(FREE[p.arch]) if rng.random() < 0.06 else r for r in kept)
    loose = rng.choice(FREE[p.arch])                                   # set before the loop and in it; its variable or not
    for r in kept: p.save(r)
    begin = rng.choice((0, 0, params[0][1]))
    for d, v in rng.sample(((count, begin), (limit, p.passed[0]), (other, p.passed[1]), (loose, 7)), 4): p.set(d, v)
    p.label("head")
    p.loop = len(p.items)
    asked = rng.random() < 0.3
    if asked:                                                          # a branch on what the last round left
        p.compare(loose, rng.choice((7, 8)))
        p.jump(rng.choice(list(OPPOSITE)), "on")
        p.put("nop")
        p.label("on")
    p.compare(count, limit)
    p.jump("ae" if rng.random() < 0.95 else rng.choice(("a", "e", "be")), "exit")
    p.call()
    if rng.random() < 0.1: p.some(NUMBERS[:9])
    if asked and rng.random() < 0.85: p.set(loose, rng.choice((7, p.result)))
    if rng.random() < 0.97: p.op("add", count, 1 if rng.random() < 0.95 else 2)
    p.jump("always", "head")
    p.label("exit")
    result = rng.choice((count, other, 42))
    p.set(p.result, result)
    for r in kept[::-1]: p.load(r if rng.random() < 0.99 else rng.choice(kept))
    p.ends(None)
    names = [count] + [loose] * (asked and rng.random() < 0.9)
    facts = [f"fact (bin <= (name {count}) (name {limit}))", f"fact (bin == (name {limit}) (name a0))"] + [f"fact (bin == (name {other}) (name a1))"] * (rng.random() < 0.5)
    lost = [r for r in REGISTERS[p.arch] if r not in KEPT[p.arch]]
    proof = [["place", p.loop], *(f"name {n} {n}" for n in names), *(f for f in facts if rng.random() < 0.98), keeps_line(rng, p.arch, [*lost, *names]), f"decreases (bin - (name {limit}) (name {count}))"]
    f = p.function(params, 42 if result == 42 else ("a", int(result == other)), proof, calls=alice)
    f.stack += alice.stack
    return f


KINDS = {"numbers": some_numbers, "moves": some_moves, "branch": some_branch, "sum": some_sum, "call": some_call, "loop": some_loop, "loop with a call": some_rounds}


# --- Changing them ---

def tweaked(rng, arch, b):
    """With another number, if it holds one."""
    by = rng.choice((-8, -1, 1, 8, 16))
    if arch == "arm64":
        w = int.from_bytes(b, "little")
        at, width = (5, 16) if w >> 21 == 1684 else (10, 12) if w >> 22 in (580, 836, 964, 996, 997) else (0, 0)
        if not width: return b
        return (w & ~((1 << width) - 1 << at) | (((w >> at) + by & (1 << width) - 1) << at)).to_bytes(4, "little")
    at, size = {4: (3, 1), 6: (2, 4), 7: (3, 4)}.get(len(b), (0, 0))
    if not size or b[1] == 0x0F: return b
    return b[:at] + (int.from_bytes(b[at:], "little") + by & (1 << 8 * size) - 1).to_bytes(size, "little")


def change(rng, f):
    """One change to the function."""
    items, n = f.items, len(f.items)
    numbers = [f.gives if isinstance(f.gives, int) else 1] + [v for p in f.params if p[1] is not None for v in p[1:]]

    def moved(at, by):                                                  # what stands from `at` on has moved
        for i in items + f.proof:
            if isinstance(i, list) and i[1] >= at: i[1] = max(0, i[1] + by)

    def insert(at, new):
        if new and n < 200:
            moved(at + rng.randrange(2), 1)
            items.insert(at, new)
    how = rng.random()
    at = rng.randrange(n) if n else 0
    if how < 0.18: insert(at, some_instruction(rng, f.arch, numbers))
    elif how < 0.25 and n: insert(rng.randrange(n + 1), list(items[at]) if isinstance(items[at], list) else items[at])
    elif how < 0.36 and n > 1:
        del items[at]
        moved(at + 1, -1)
    elif how < 0.44 and n: items[at] = some_instruction(rng, f.arch, numbers) or items[at]
    elif how < 0.50 and n > 1:
        at = rng.randrange(n - 1)
        items[at], items[at + 1] = items[at + 1], items[at]
    elif how < 0.57 and n and isinstance(items[at], bytes): items[at] = flipped(rng, items[at])
    elif how < 0.64 and n and isinstance(items[at], bytes): items[at] = tweaked(rng, f.arch, items[at])
    elif how < 0.70:
        jumps = [i for i in items if isinstance(i, list)]
        if jumps:
            j = rng.choice(jumps)
            if rng.random() < 0.5: j[0] = WAYS[rng.choice(list(WAYS))][f.arch == "arm64"]
            else: j[1] = max(0, min(n, j[1] + rng.choice((-2, -1, 1, 2))))
    elif how < 0.73: insert(at, [WAYS[rng.choice(list(WAYS))][f.arch == "arm64"], rng.randrange(n + 1)])        # a way out
    elif how < 0.78:
        if isinstance(f.gives, int): f.gives = max(0, rng.choice((f.gives + 1, f.gives - 1, f.gives ^ 1 << rng.randrange(32), rng.choice(NUMBERS))))
        elif f.params: f.gives = ("a", rng.randrange(len(f.params)))
    elif how < 0.85 and f.params:
        k = rng.randrange(len(f.params))
        shows, lo, hi = f.params[k]
        what = rng.random()
        if what < 0.3: shows = not shows
        elif what < 0.5 or lo is None: lo, hi = rng.choice(((None, None), (0, 99), (0, 0), (1, 100), (0, 2**32 - 1)))
        elif what < 0.75: lo = max(0, min(hi, lo + rng.choice((-1, 1, 10))))
        else: hi = max(lo, min(2**32 - 1, hi + rng.choice((-1, 1, 10, 100, 2**31))))
        f.params[k] = (shows, lo, hi)
    elif how < 0.89: f.stack = max(0, f.stack + rng.choice((-16, -8, 8, 16)))
    elif how < 0.91: f.shows = not f.shows
    elif how < 0.93:
        f.moved = rng.choice(([], [(0, rng.choice((-1, 1, 4, 7)), 0)], [(0, 0, rng.choice((-4, -1, 1, 4, 7)))], [(9, rng.randrange(64), 0)]))
    elif f.proof:
        p = rng.randrange(len(f.proof))
        line = f.proof[p]
        what = rng.random()
        if isinstance(line, list): line[1] = max(0, line[1] + rng.choice((-1, 1)))
        elif what < 0.6: f.proof.insert(p, rng.choice(f.proof))
        elif what < 0.75: del f.proof[p]
        else:
            words = line.split(" ")
            w = rng.randrange(len(words))
            bare = words[w].strip("()")
            if bare in REGISTERS[f.arch]: words[w] = words[w].replace(bare, rng.choice(REGISTERS[f.arch][:12]))
            elif bare.lstrip("-").isdigit(): words[w] = words[w].replace(bare, str(int(bare) + rng.choice((-1, 1))))
            elif bare in ("<", "<=", "==", ">", ">="): words[w] = rng.choice(("<", "<=", "==", ">", ">="))
            f.proof[p] = " ".join(words)


# --- The search ---

def search(verdict, seed, seconds=None, tries=None, runner=None, functions=None, stop_at=1):
    """(the faults found, how often what came out, how many were tried). `verdict(object, name, the called contract)`: 0 is `shown`."""
    rng = random.Random(seed)
    first = functions or starts()
    pool, faults, count, seen, k, began = list(first), [], Counter(), set(), 0, time.time()
    while (tries is None or k < tries) and (seconds is None or k % 256 or time.time() - began < seconds):
        k += 1
        how = rng.random()
        kind = None
        if how < 0.6:
            kind = rng.choice(list(KINDS))
            f = KINDS[kind](rng, Program(rng, rng.choice(list(REGISTERS))))
        else: f = rng.choice(pool if how < 0.95 else first).copy()
        for _ in range(rng.choice((0, 0, 0, 1) if kind else (1, 1, 1, 2, 2, 3, 5))):
            if f.calls and rng.random() < 0.3:
                f.calls = f.calls.copy()
                change(rng, f.calls)
            else: change(rng, f)
        code, obj = f.object()
        if not code or len(code) > 900: continue
        other, called = None, b""
        if f.calls:
            his, other = f.calls.object()
            called = f.calls.accord()
            if not his or verdict(other, name_of(called), b""):
                count["what it calls is refused"] += 1
                continue
        try: linked = link(obj, other)
        except Exception: linked = None                                 # a relocation outside the code
        got = verdict(obj, name_of(f.accord()), called)
        count[got] += 1
        if got == 27 and linked:
            # Something else is returned. If the verifier has a number in mind that is not the right one, it is likely to be one
            # that registers held, or that the code says, or a sum or difference of two: ask for some of those.
            held = {rng.choice(NUMBERS)}
            emulate(f.arch, linked, [rng.choice(edges(rng, lo, hi, ())) for _, lo, hi in f.params], rng, 300, held)
            said = {v & mask for v in immediates(f.arch, code) for mask in (0xFF, 0xFFFF, 0xFFFFFFFF)}
            numbers = sorted(v for v in held | said | {a + b for a in held for b in said} | {a - b for a in held for b in said} if 0 <= v < 2**32)
            for f.gives in [("a", k) for k in range(len(f.params))] + rng.sample(numbers, min(12, len(numbers))):
                obj = f.object()[1]
                got = verdict(obj, name_of(f.accord()), called)
                if not got: break
            count["shown to return something else"] += not got
        if kind: count[f"a new {kind}: {'shown' if not got else 'refused'}"] += 1
        if got: continue
        key = hash((code, f.accord(), other))
        if key in seen: continue
        seen.add(key)
        count["shown, all different"] += 1
        count["of these with a way called dead"] += "t dead" in f.proof
        count["of these with a loop"] += any(isinstance(i, list) and i[1] <= n for n, i in enumerate(f.items))
        count["of these with a call"] += "call" in f.items
        wrong = fault(rng, f.arch, linked, f.params, f.gives, f.stack, f.shows, runner if f.arch == HOST and rng.random() < 0.2 else None, f.loops()) if linked else "it cannot be linked"
        if wrong:
            faults.append((wrong, f, (linked or code).hex()))
            if len(faults) >= stop_at: break
        elif len(pool) < 6000: pool.append(f)
        else: pool[rng.randrange(6000)] = f
    return faults, count, k


def describe(wrong, f, linked):
    return "\n".join([f"{f.arch}: {wrong}", f.accord().decode(), *(str(line) for line in f.proof), "code, linked: " + linked]
                     + ([f"it calls: {f.calls.accord().decode()}"] if f.calls else []))


def work(job):
    packed, seed, seconds = job
    with tempfile.TemporaryDirectory(prefix="ode_fuzz_") as td:
        runner = Runner(td)
        return search(Verifier(runner, Path(packed).read_bytes()), seed, seconds=seconds, runner=runner)


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("packed")
    a.add_argument("--seconds", type=float, default=60)
    a.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    a.add_argument("--seed", type=int, default=1)
    a = a.parse_args()
    total, faults, tries = Counter(), [], 0
    with multiprocessing.Pool(a.workers) as p:
        for found, count, k in p.imap_unordered(work, [(a.packed, a.seed * 1000 + w, a.seconds) for w in range(a.workers)]):
            faults += found
            total += count
            tries += k
    print(f"{tries} objects tried")
    for k, v in sorted(total.items(), key=lambda kv: -kv[1]): print(f"{v:9}  {k if isinstance(k, str) else f'verdict {k}'}")
    for f in faults: print("\n--- SHOWN, AND WRONG\n" + describe(*f))
    print(f"{len(faults)} faults")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
