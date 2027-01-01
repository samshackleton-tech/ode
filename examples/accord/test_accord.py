#!/usr/bin/env python3
"""The machine code in this folder, and every command of README.md with what the page says that it prints.

    python3 examples/accord/test_accord.py
"""
import ctypes
import os
from pathlib import Path
import platform
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT / "lang")]
import accord1
import call
import native
import ode_audit

NAMES = ("find", "add_into", "choose", "quarter_round")


def steps():
    """Each command, and a pattern for what it prints: the lines of the page, where `…` stands for any lines, or for a part of one."""
    for block in re.findall(r"```console\n(.*?)```", (HERE / "README.md").read_text(encoding="utf-8"), re.S):
        for command, *said in (step.splitlines() for step in re.split(r"(?m)^\$ ", block)[1:]):
            yield command, "".join("(?:.*\n)*?" if line == "…" else re.escape(line + "\n").replace("…", ".*") for line in said)


def rotl(x, n): return (x << n | x >> 32 - n) & 0xFFFFFFFF


def quarter_round(a, b, c, d):
    for n, m in ((16, 12), (8, 7)):
        a = (a + b) % 2**32; d = rotl(d ^ a, n); c = (c + d) % 2**32; b = rotl(b ^ c, m)
    return [a, b, c, d]


class Accord(unittest.TestCase):
    def test_every_file_keeps_its_contract(self):
        for name in NAMES:
            cid = accord1.ident((HERE / f"{name}.acc").read_text(encoding="utf-8"))
            for target in ("x86-64", "arm64"):
                with self.subTest(name, target=target):
                    for said in ode_audit.ask((HERE / f"{name}.{target}.o").read_bytes(), cid).values(): self.assertTrue(said["ok"], said["output"])

    def test_every_source_has_a_proof(self):
        with TemporaryDirectory() as folder:
            for name in NAMES:
                for target in ("x86_64", "arm64"):
                    with self.subTest(name, target=target):
                        res = ode_audit.pack_verified(str(HERE / f"{name}.ode"), os.path.join(folder, "made.o"), target=target)
                        self.assertEqual(res["verdict"], "shown", res["errors"])

    def run_page(self, path):
        for command, pattern in steps():
            with self.subTest(command):
                r = subprocess.run(["sh", "-c", command], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL if command.startswith("printf") else subprocess.STDOUT, text=True, env={**os.environ, "PATH": path})
                self.assertTrue(re.fullmatch(pattern, r.stdout), r.stdout)

    def test_the_page(self):
        self.assertGreater(len([*steps()]), 8)
        self.run_page(os.environ["PATH"])

    @unittest.skipUnless(platform.system() == "Darwin", "this Python is that of macOS")
    def test_the_page_with_the_python_of_a_mac(self):
        self.run_page("/usr/bin:/bin:" + os.environ["PATH"])

    @unittest.skipUnless(native.MACHINE, "none of the files is for this processor")
    def test_calls(self):
        r, u32 = random.Random(1), ctypes.c_uint32 * 8
        with TemporaryDirectory() as folder:
            find, (add_into, choose, turn) = call.find(folder), (call.function(name, folder) for name in NAMES[1:])
            for f in (add_into, choose, turn): f.restype = None
            for _ in range(300):
                a, b = bytes(r.randrange(4) for _ in range(r.randrange(9))), r.randrange(4)
                self.assertEqual(find(a, len(a), b), a.index(b) if b in a else len(a))
                acc, x = ([r.getrandbits(32) for _ in range(8)] for _ in range(2))
                there = u32(*acc); add_into(there, u32(*x))
                self.assertEqual([*there], [(m + n) % 2**32 for m, n in zip(acc, x)])
                x, y, c, out = r.randbytes(8), r.randbytes(8), r.randrange(2), ctypes.create_string_buffer(8)
                choose(out, ctypes.c_bool(c), x, y)
                self.assertEqual(out.raw, x if c else y)
                there = u32(*acc); turn(there)
                self.assertEqual([*there], quarter_round(*acc[:4]) + acc[4:])


if __name__ == "__main__":
    unittest.main()
