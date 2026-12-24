#!/usr/bin/env python3
"""`facts`: is what it says is shown so, and does it say so of everything that follows?

The facts are of numbers from 0 on, so all that follows from them comes from adding them up. That is computed here a second
time, by another method and in whole numbers of any size; and for small ones every choice of numbers is tried.

    python3 examples/verifier/core/test_facts.py
"""
import ctypes
import itertools
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fn_objects import ROOT, Runner, probe  # noqa: E402

PROBE = """use fs = "facts_spec.ode"
use fi = "facts.ode"
extern "C" fn suppose(mut a: [8192]vartime u8, kind: vartime u64, v: vartime u64, u: vartime u64)
    ensures a == fs.suppose(old(a), kind, v, u)
    stack(256)
{
    fi.suppose_fn(mut a, kind, v, u)
}
extern "C" fn shown(a: [8192]vartime u8, kind: vartime u64, v: vartime u64, u: vartime u64) -> vartime u64 in 0..2
    ensures result == fs.shown(a, kind, v, u)
    stack(9216)
{
    return fi.shown_fn(a, kind, v, u)
}
"""
ZERO, KINDS = 32, {1: "==", 2: "!=", 3: "<", 4: "<=", 5: ">", 6: ">="}
FAR = 10**30


def cell(symbol, number): return symbol + 2**10 * (number + 2**40) + 2**51 * random.getrandbits(1)
def holds(kind, x, y): return (x == y, x != y, x < y, x <= y, x > y, x >= y)[kind - 1]


def steps(kind, v, u):
    """`v KIND u` as facts `x <= y + c`; v and u are (symbol, number)."""
    (x, m), (y, n) = v, u
    below, above = (x, y, n - m), (y, x, m - n)
    return {1: [below, above], 2: [], 3: [(x, y, n - m - 1)], 4: [below], 5: [(y, x, m - n - 1)], 6: [above]}[kind]


def closed(facts, symbols):
    """The least c for which `x <= y + c` follows, for each x and y; None if no numbers are so."""
    d = {(x, y): 0 if x == y or x == ZERO else FAR for x in symbols for y in symbols}
    for x, y, c in facts: d[x, y] = min(d[x, y], c)
    for k, x, y in itertools.product(symbols, repeat=3): d[x, y] = min(d[x, y], d[x, k] + d[k, y])
    return None if any(d[x, x] < 0 for x in symbols) else d


def follows(d, kind, v, u):
    le = lambda v, u, more: d[v[0], u[0]] + v[1] + more <= u[1]         # v + more <= u
    return {1: le(v, u, 0) and le(u, v, 0), 2: le(v, u, 1) or le(u, v, 1), 3: le(v, u, 1), 4: le(v, u, 0), 5: le(u, v, 1), 6: le(u, v, 0)}[kind]


class Facts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.TemporaryDirectory(prefix="ode_facts_")
        cls.runner = Runner(cls.td.name)
        types = [ctypes.c_char_p] + [ctypes.c_uint64] * 3
        cls.suppose = staticmethod(ctypes.CFUNCTYPE(None, *types)(probe(cls.runner, PROBE, "suppose")))
        cls.shown = staticmethod(ctypes.CFUNCTYPE(ctypes.c_uint64, *types)(probe(cls.runner, PROBE, "shown")))

    @classmethod
    def tearDownClass(cls):
        cls.td.cleanup()

    def table(self, given):
        a = ctypes.create_string_buffer(8192)
        for kind, v, u in given: self.suppose(a, kind, cell(*v), cell(*u))
        return a

    def test_all_that_follows_and_no_more(self):
        rng, seen = random.Random(1), {}
        for turn in range(6000):
            symbols = [ZERO, *rng.sample((0, 1, 7, 15, 16, 31, 33, 500, 1023), rng.randrange(1, 6))]
            size = rng.choice((3, 20, 2**32, 2**39))
            some = lambda: (rng.choice(symbols), rng.randint(-size, size) if rng.random() < 0.7 else 0)
            given = [(rng.choice(list(KINDS)), some(), some()) for _ in range(rng.choice((0, 1, 2, 3, 5, 8, 20)))]
            facts = [f for g in given for f in steps(*g)]
            d = closed(facts, symbols)
            if d is None: continue                                      # of what cannot be, everything follows
            a = self.table(given)
            for _ in range(20):
                kind, v, u = rng.choice(list(KINDS)), some(), some()
                near = d[v[0], u[0]]                                    # ask near the edge of what follows
                if near < FAR and rng.random() < 0.7: u = (u[0], v[1] + near + rng.choice((-1, 0, 1)))
                if not -2**40 <= u[1] < 2**40: continue
                want = follows(d, kind, v, u)
                self.assertEqual(self.shown(a, kind, cell(*v), cell(*u)), want, f"{v} {KINDS[kind]} {u} from {given}")
                seen[kind, want] = seen.get((kind, want), 0) + 1
        self.assertGreater(min(seen.get((kind, want), 0) for kind in KINDS for want in (True, False)), 500, seen)

    def test_small_numbers(self):
        rng, count = random.Random(2), 0
        for turn in range(400):
            some = lambda: (rng.choice((ZERO, 3, 33, 40)), rng.randint(-3, 3))
            given = [(rng.choice(list(KINDS)), some(), some()) for _ in range(rng.randrange(1, 6))]
            a = self.table(given)
            value = lambda cell, at: at[cell[0]] + cell[1]
            right = [at for at in ({ZERO: 0, 3: x, 33: y, 40: z} for x, y, z in itertools.product(range(9), repeat=3)) if all(k == 2 or holds(k, value(v, at), value(u, at)) for k, v, u in given)]
            for _ in range(30):
                kind, v, u = rng.choice(list(KINDS)), some(), some()
                if not self.shown(a, kind, cell(*v), cell(*u)): continue
                for at in right: self.assertTrue(holds(kind, value(v, at), value(u, at)), f"{v} {KINDS[kind]} {u} from {given}: not for {at}")
                count += len(right) > 0
        self.assertGreater(count, 1000)

    def test_no_room(self):
        """A fact for which there is no room, or whose number is too great, is left out."""
        x, y = (33, 0), (34, 0)
        for n, right in ((47, 1), (48, 0)):
            a = self.table([(4, (40, 0), (41, 0))] * n + [(4, x, y)])
            self.assertEqual(self.shown(a, 4, cell(*x), cell(*y)), right)
            self.assertEqual(self.shown(a, 4, cell(40, 0), cell(41, 0)), 1)
        full = a.raw
        self.suppose(a, 4, cell(*x), cell(*y))
        self.assertEqual(a.raw, full)                                   # and nothing is written behind the last
        a = self.table([(4, (40 + k, 0), (41 + k, -1)) for k in range(48)])     # a way of 48 steps
        self.assertEqual([self.shown(a, 4, cell(40, 0), cell(88, n)) for n in (-49, -48, -47)], [0, 1, 1])
        self.assertEqual(self.shown(a, 4, cell(88, 0), cell(40, 2**39)), 0)
        a = self.table([(7, x, y), (0, x, y), (2, x, y)])               # these say nothing
        self.assertEqual([self.shown(a, k, cell(*x), cell(*y)) for k in (0, 1, 2, 3, 4, 5, 6, 7)], [0] * 8)


if __name__ == "__main__":
    unittest.main(verbosity=2)
