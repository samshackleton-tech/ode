#!/usr/bin/env python3
"""Which instructions are these bytes? Both verifiers say the same, and so does the decoder that the prover asks.

For each way in which a row of a table is written, some instances of it, and all bytes that differ from one of these in one bit.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
for folder in ("lang", "core", "arm64"):
    sys.path.insert(0, str(ROOT / folder))
import decode
import encode
from delivered import File, Function
from instructions import ARM_WAYS, Unread, instructions, lines

VERIFIERS = (ROOT / "proof-core/.lake/build/bin/accord-verify-lean", ROOT / "proof-core/verify2-rs/target/release/accord-verify-rust")
CALL = {"x86-64": b"\xe8\0\0\0\0", "arm64": b"\0\0\0\x94"}            # for a linker to fill
RETURN = {"x86-64": b"\xc3", "arm64": b"\xc0\x03\x5f\xd6"}


def x86(r, way, first=False):
    """An instance of a way of `x86.tab`, as bytes. `first`: with the registers that have the number 0, where there can be such."""
    number = lambda bits: r.choice((0, 1, 2, r.randrange(1 << bits), (1 << bits) - 1, 1 << bits - 1, (1 << bits - 1) - 1))
    names = sorted({h for held in way.fields.values() for h in held if isinstance(h, str)} | set(way.fixed))
    for tried in range(1000):
        low = first and tried < 20
        bind = {}
        for h in names:
            if h in way.fixed: bind[h] = way.fixed[h]
            elif low and h in (*encode.GENERAL, *encode.VECTOR, *encode.MASK): bind[h] = 0
            elif h in encode.GENERAL: bind[h] = r.choice((0, 4, 5, 7, 8, 12, 13, r.randrange(16)))      # rsp, rbp, r12 and r13 are written in other ways
            elif h in encode.VECTOR: bind[h] = r.choice((7, 8, 15, *((16, 31) if way.kind == "E" else ()), r.randrange(32 if way.kind == "E" else 16)))
            elif h in encode.MASK: bind[h] = r.randrange(1, 8)
            elif h in way.fields.get("rel", ()): bind[h] = r.choice((0, 2, 9, 120, 127, 130, 5000))
            elif h in way.fields.get("disp", ()): bind[h] = r.choice((0, 8, 64, 127, 128, 1024, 8128, 2**31 - 1, 2**64 - 8, 2**64 - 128, 2**64 - 129, 2**64 - 2**31, 2**64 - 8192))
            else: bind[h] = r.choice((number(3), number(5), number(6), number(8), number(31), number(32), number(64), 2**64 - 1, 2**64 - 128, 2**64 - 2**31))
        try: return encode.encode(way, bind, 0)
        except encode.Refuse: pass                              # a number that this way cannot hold, or a mask 0, which would say: no mask


def arm(r, way):
    """An instance of a way of `arm64.tab`."""
    w = way.value
    for low, width in way.fields.values(): w |= (r.randrange(1 << width) if r.random() < 0.8 else r.choice((0, 18, 31)) % (1 << width)) << low
    return w.to_bytes(4, "little")


def flipped(code):
    """The code with one bit changed, for each bit."""
    return [bytes(b ^ (1 << k % 8 if i == k // 8 else 0) for i, b in enumerate(code)) for k in range(8 * len(code))]


def read(target, f):
    """The instructions, in the lines of a statement, by the decoder that the prover asks; None if there is anything else. (x18 is the platform's: that is
    seen to outside the decoder.)"""
    try: rows = instructions(target, f)
    except Unread: return None
    said = [line.lower() for line in lines(rows)]
    return None if target == "arm64" and re.search(r"\bx18\b", " ".join(said)) else said


class Decode(unittest.TestCase):
    def test_the_same_instructions(self):
        r, cases = random.Random(1), []
        for way in decode.WAYS:
            cases += [("x86-64", x86(r, way)) for _ in range(16)] + [("x86-64", code) for code in flipped(x86(r, way, first=True))]
        for way in ARM_WAYS:
            cases += [("arm64", arm(r, way)) for _ in range(16)] + [("arm64", code) for code in flipped(arm(r, way))]
        cases = [(target, Function("f", code + RETURN[target], ((1 if target == "x86-64" else 0, "f"),) if code.startswith(CALL[target]) else ()))
                 for target, code in cases]

        def ask(job):
            k, (target, f) = job
            path = folder / str(k)
            path.write_bytes(File(target, (f,)).bytes())
            answers = []
            for exe in VERIFIERS:
                done = subprocess.run([exe, "--read", path], capture_output=True, text=True)
                assert done.returncode in (0, 1), (exe, f.code.hex(), done.returncode, done.stderr[-300:])   # read, or refused: nothing else
                answers.append(done.stdout.splitlines()[1:] if done.returncode == 0 else None)
            return answers

        with tempfile.TemporaryDirectory(prefix="ode_decode_") as folder, ThreadPoolExecutor(os.cpu_count()) as pool:
            folder = Path(folder)
            read_, refused = 0, 0
            for (target, f), (lean, rust) in zip(cases, pool.map(ask, enumerate(cases))):
                with self.subTest(target, code=f.code.hex()):
                    self.assertEqual(lean, rust)
                    self.assertEqual(lean, read(target, f))
                read_ += lean is not None
                refused += lean is None
        self.assertGreater(min(read_, refused), len(cases) // 5)


if __name__ == "__main__":
    unittest.main()
