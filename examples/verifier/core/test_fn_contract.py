#!/usr/bin/env python3
"""`fn_contract` against Ode's own front end: what it accepts, that accepts too, and both read the same in it.

Contracts are made at random, and then changed at random, token by token. Two are changed in each character.

    python3 examples/verifier/core/test_fn_contract.py
"""
import ctypes
import itertools
import random
import re
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fn_objects import Runner, probe  # noqa: E402
import ode2_acc  # noqa: E402
import ode2_parse as ast  # noqa: E402
from test_meaning import VERIFIERS  # noqa: E402

PROBE = """use fc = "fn_contract_spec.ode"
use fi = "fn_contract.ode"
extern "C" fn probe(mut c: [8192]vartime u8, src: []vartime u8)
    requires disjoint(c, src, 1)
    ensures c == fc.read_contract(old(c), src)
    stack(10240)
{
    fi.read_contract_fn(mut c, src)
}
"""
NUMBERS = (0, 1, 2, 5, 9, 10, 42, 100, 255, 65535, 2**31, 2**32 - 2, 2**32 - 1)
TOKENS = """( ) { } , : + - == -> .. spec fn contract ensures stack in vartime u64 nat result a0 a1 a2 a3 a4 a9 f0 f1 f2 f9 0 1 7 10 100 4294967295 4294967296 4294967297
18446744073709551616 00 01 0x10 1_0 u32 u8 bool mut out requires needs const let if else true * / % < <= >= != & | ^ ! [ ] ; . = a f a00 a01 f00 f10 x _ C0 v0 a0x // /* old len ensuresx Ensures é""".split()

TWO = ("""spec fn f0() -> u64
{
    7
}

spec fn f1() -> nat
{
    f0() + 4 - 2
}

spec fn f2() -> u64
{
    1
}

contract (a0: u64 in 0..10, a1: vartime u64) -> vartime u64 in 5..20 {
    ensures result == f1()
    stack(16)
}
""", """contract (a0: u64 in 3..5, a1: vartime u64, a2: u64 in 1..9) -> u64 in 0..7 {
    ensures result == a0
    stack(8)
}
""")


class More(Exception):
    """The contract says something that `fn_contract` is not to accept."""


def meaning(text):
    """What the front end reads in it: the parameters and the result, each (`vartime`?, its range), what is returned, and the stack."""
    ode2_acc.parse_acc_file(text)
    *defs, c = ast.parse_acc(text).items
    if not isinstance(c, ast.ContractDecl) or not all(isinstance(d, ast.SpecFnDecl) for d in defs): raise More
    bodies = {d.name: d for d in defs}

    def value(e):
        if isinstance(e, ast.IntLit): return e.value
        if isinstance(e, ast.Block) and not e.stmts and e.tail_expr: return value(e.tail_expr)
        if isinstance(e, ast.BinExpr) and e.op in "+-": return value(e.lhs) + (1 if e.op == "+" else -1) * value(e.rhs)
        if isinstance(e, ast.CallExpr) and not e.args and e.callee.name in bodies: return value(bodies[e.callee.name].body)
        raise More

    def kind(t):
        base = t.base
        if not isinstance(base, ast.IntType) or base.name != "u64" or t.align: raise More
        return t.trace, None if base.hi is None else (value(base.lo), value(base.hi) - 1)
    if [k.kind for k in c.contracts] != ["ensures", "stack"] or c.name or c.calling: raise More
    says, stack = (k.items for k in c.contracts)
    if len(says) != 1 or not isinstance(says[0], ast.BinExpr) or says[0].op != "==" or says[0].lhs.name != "result": raise More
    names = [p.name for p in c.params]
    gives = says[0].rhs
    gives = ("a", names.index(gives.name)) if isinstance(gives, ast.IdentExpr) else value(gives)
    if names != [f"a{k}" for k in range(len(names))]: raise More
    params, result = [kind(p.ty) for p in c.params], kind(c.ret)
    if result[0] and isinstance(gives, tuple) and not params[gives[1]][0]: raise More          # it would tell what is kept out of the trace
    return params, result, gives, value(stack[0])


def made(rng):
    """A contract that is to be accepted."""
    def number(most=2**32 - 1): return min(most, rng.choice(NUMBERS) if rng.random() < 0.7 else rng.getrandbits(rng.randrange(1, 33)))

    def holding(lo, hi):
        """A type that holds the numbers from `lo` to `hi`."""
        lo, hi = rng.choice((0, lo, max(0, lo - 1))), rng.choice((2**32, hi + 1, min(2**32, hi + 2)))
        return f"u64 in {lo}..{hi}" if rng.random() < 0.6 else "u64"

    def expression():
        parts = rng.choice((1, 1, 2, 3, 17))
        text, total = "", 0
        for k in range(parts):
            name = rng.choice(list(values)) if values and rng.random() < 0.6 else None
            v = values[name] if name else number(2**32 - 1 - total)
            minus = k and v <= total and rng.random() < 0.5
            if total + v >= 2**32 and not minus: name, v = None, 0
            text += (" - " if minus else " + " if k else "") + (f"{name}()" if name else str(v))
            total += -v if minus else v
        return text, total
    values, text = {}, ""
    for name in rng.sample([f"f{k}" for k in range(10)], rng.choice((0, 0, 1, 2, 3, 10))):
        body, v = expression()
        text += f"spec fn {name}() -> {rng.choice(('u64', 'nat'))}\n{{\n    {body}\n}}\n\n"
        values[name] = v
    mode, shows = lambda: rng.choice(("", "vartime ")), True
    params = [mode() + holding(*sorted((number(), number()))) for _ in range(rng.randrange(5))]
    if params and rng.random() < 0.5:
        k = rng.randrange(len(params))
        bounds = re.search(r"in (\d+)\.\.(\d+)", params[k])
        shows = params[k].startswith("vartime")
        gives, result = f"a{k}", holding(int(bounds[1]), int(bounds[2]) - 1) if bounds else "u64"
    else:
        gives, v = expression()
        result = holding(v, v)
    return text + f"contract ({', '.join(f'a{k}: {p}' for k, p in enumerate(params))}) -> {mode() if shows else ''}{result} {{\n    ensures result == {gives}\n    stack({rng.choice((0, 8, 16, 4096, 1048576))})\n}}\n"


def changed(rng, text):
    """With some of its tokens gone, doubled, exchanged, or others in their place."""
    parts = re.findall(r"\s+|\w+|->|==|\.\.|.", text)
    for _ in range(rng.choice((1, 1, 1, 2, 3))):
        at = [k for k, p in enumerate(parts) if not p.isspace()]
        k, how = rng.choice(at), rng.random()
        if how < 0.15: del parts[k]
        elif how < 0.25: parts.insert(k, parts[k] + rng.choice(("", " ")))
        elif how < 0.4:
            j = rng.choice(at)
            parts[k], parts[j] = parts[j], parts[k]
        elif how < 0.5 and parts[k].isdigit(): parts[k] = str(max(0, int(parts[k]) + rng.choice((-1, 1, 10, 2**32))))
        elif how < 0.55: parts[k] = parts[k].swapcase() if parts[k].isalpha() else parts[k] + "0"
        elif how < 0.6: parts.insert(k, rng.choice((" ", "\n", "\t", "\r", "  ", "// x\n", "\0")))
        elif how < 0.8: parts.insert(k, rng.choice(TOKENS) + rng.choice(("", " ")))
        else: parts[k] = rng.choice(TOKENS)
    return "".join(parts)


class FnContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.TemporaryDirectory(prefix="ode_fn_contract_")
        cls.runner = Runner(cls.td.name)
        cls.fn = ctypes.CFUNCTYPE(None, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint64)(probe(cls.runner, PROBE))
        cls.out = ctypes.create_string_buffer(8192)

    @classmethod
    def tearDownClass(cls):
        cls.td.cleanup()

    def read(self, text):
        """What `fn_contract` reads in it, in the form of `meaning`; None: it refuses."""
        src = text if isinstance(text, bytes) else text.encode()
        ctypes.memset(self.out, 0, 8192)
        self.fn(self.out, src, len(src))
        w = struct.unpack("<1024Q", self.out.raw)
        if w[0]: return None
        kind = lambda o: (bool(w[o]), (w[o + 2], w[o + 3]) if w[o + 1] else None)
        return [kind(12 + 4 * k) for k in range(w[6])], kind(8), ("a", w[4]) if w[3] else w[4], w[5] - 1

    def test_contracts_it_is_for(self):
        rng = random.Random(1)
        for _ in range(3000):
            text = made(rng)
            self.assertEqual(self.read(text), meaning(text), text)

    def agree(self, texts, before):
        """The front end reads the same in each of the texts that `fn_contract` accepts. How many it does, and how many of these say something else than `before`."""
        accepted = other = 0
        was = meaning(before)
        for text in texts:
            got = self.read(text)
            if got is None: continue
            try: want = meaning(text)
            except (ode2_acc.AccErr, More) as x: self.fail(f"{x!r}, but `fn_contract` accepts it: {text}")
            self.assertEqual(got, want, text)
            params, (_, bounds), gives, stack = got
            if bounds:                                                  # what is returned lies in the range of its type
                least, most = params[gives[1]][1] or (0, 2**64 - 1) if isinstance(gives, tuple) else (gives, gives)
                self.assertTrue(bounds[0] <= least and most <= bounds[1], text)
            accepted += 1
            other += got != was
        return accepted, other

    def test_changed_contracts(self):
        rng, accepted, other = random.Random(2), 0, 0
        for _ in range(60000):
            before = made(rng)
            a, o = self.agree([changed(rng, before)], before)
            accepted, other = accepted + a, other + o
        self.assertGreater(accepted, 1000)
        self.assertGreater(other, 300)

    def test_each_character(self):
        characters = [chr(k) for k in range(128)] + ["\u00e9", ""]
        for text in TWO:
            self.assertEqual(self.read(text), meaning(text))
            for k in range(len(text) + 1):
                self.agree((text[:k] + c + text[k + more:] for c in characters for more in (0, 1)), text)

    def test_a_result_that_may_show(self):
        """As both verifiers read it: a `vartime` result tells no parameter that is kept out of the trace."""
        for its, own in itertools.product(("", "vartime "), repeat=2):
            text = f"contract (a0: {its}u64) -> {own}u64 {{\n    ensures result == a0\n    stack(0)\n}}\n"
            path = Path(self.td.name) / "shows.acc"
            path.write_text(text)
            for name, exe in VERIFIERS.items():
                self.assertEqual(subprocess.run([exe, "--read", path], capture_output=True).returncode == 0, bool(its or not own), (name, text))
            self.assertEqual(self.read(text) is not None, bool(its or not own), text)

    def test_sizes(self):
        text = "contract () -> u64 {\n    ensures result == 8\n    stack(0)\n}\n"
        for n, right in ((65535, True), (65536, False)): self.assertEqual(self.read(text + " " * (n - len(text))) is not None, right)
        for n, right in ((16, True), (17, False)): self.assertEqual(self.read(text.replace("8", "8" + " + 0" * n)) is not None, right)
        for n, right in ((970, True), (980, False)): self.assertEqual(self.read("( " * n + text) is not None, False)     # more tokens than there is room for
        self.assertIsNone(self.read(b""))
        for gives, right in (("4294967295 + 0", True), ("4294967295 + 1", False), ("4294967296", False), ("4294967296 - 1", False), ("2 - 2", True), ("2 - 3 + 1", False)):
            self.assertEqual(self.read(text.replace("8", gives)) is not None, right, gives)
        for n, right in ((1048576, True), (1048577, False)): self.assertEqual(self.read(text.replace("(0)", f"({n})")) is not None, right)


if __name__ == "__main__":
    unittest.main(verbosity=2)
