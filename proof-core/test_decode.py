#!/usr/bin/env python3
"""Which instructions are these bytes? Both verifiers say the same, and so does the decoder that the prover asks.

For each way in which a row of a table is written, some instances of it, and all bytes that differ from one of these in one bit.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
for folder in ("lang", "core", "arm64"):
    sys.path.insert(0, str(ROOT / folder))
import decode
import encode
import table
import word
from delivered import File, Function

VERIFIERS = (ROOT / "proof-core/.lake/build/bin/odeverify", ROOT / "proof-core/verify2-rs/target/release/ode-verify2")
ARM_WAYS = word.ways(table.read(word.TABLE))
CALL = {"x86-64": b"\xe8\0\0\0\0", "arm64": b"\0\0\0\x94"}            # for a linker to fill
RETURN = {"x86-64": b"\xc3", "arm64": b"\xc0\x03\x5f\xd6"}


def x86(r, way, first=False):
    """An instance of a way of `x86.tab`, as bytes. `first`: with the registers that have the number 0, where there can be such."""
    number = lambda bits: r.choice((0, 1, 2, r.randrange(1 << bits), (1 << bits) - 1, 1 << bits - 1, (1 << bits - 1) - 1))
    names = sorted({h for held in way.fields.values() for h in held if isinstance(h, str)} | set(way.fixed))
    for tried in range(1000):
        low = first and tried < 20
        bind = {"field": bytes(4)}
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


def read(target, code):
    """The instructions, in the lines of a statement, by the decoder that the prover asks; None if there is anything else. (A call is only for a linker to
    fill, here the first instruction, and x18 is the platform's: that is seen to outside the decoder.)"""
    at, lines = 0, []
    while at < len(code):
        if target == "arm64":
            got = word.decode(ARM_WAYS, code[at:at + 4])
            if got is None or "x18" in got[1].values(): return None
            row, bind = got
            way = next(w for w in ARM_WAYS if w.row is row and word.encode(w, bind) == code[at:at + 4])
            if way.late:
                kind, h = way.late
                if bind[h] != 0 or at if kind == "call" else at + bind[h] < 0: return None
                bind = dict(bind, **{h: "f" if kind == "call" else at + bind[h]})
            n, text, need = 4, word.written(row, bind), way.need
        else:
            def late(kind, field, end):
                if kind != "call" or at or code[field:field + 4] != bytes(4): raise encode.Refuse("no call for a linker")
                return ("f",)
            try: got = decode.decode_with_need(code, at, at, late)
            except encode.Refuse: return None
            if got is None or "-" in got[1]: return None            # (a jump to before the function)
            n, text, need = got
            text = text.lower()
        lines.append(f"i {at} {at + n} " + (f"needs={need} " if need else "") + text)
        at += n
    return lines


class Decode(unittest.TestCase):
    def test_the_same_instructions(self):
        r, cases = random.Random(1), []
        for way in decode.WAYS:
            if way.late and way.late[0] != "call": continue     # (it names read-only data, and no file has any)
            cases += [("x86-64", x86(r, way)) for _ in range(16)] + [("x86-64", code) for code in flipped(x86(r, way, first=True))]
        for way in ARM_WAYS:
            cases += [("arm64", arm(r, way)) for _ in range(16)] + [("arm64", code) for code in flipped(arm(r, way))]
        cases = [(target, code + RETURN[target]) for target, code in cases]

        def ask(job):
            k, (target, code) = job
            path = folder / str(k)
            calls = ((1 if target == "x86-64" else 0, "f"),) if code.startswith(CALL[target]) else ()
            path.write_bytes(File(target, (Function("f", code, calls),)).bytes())
            answers = []
            for exe in VERIFIERS:
                done = subprocess.run([exe, "--read", path], capture_output=True, text=True)
                answers.append(done.stdout.splitlines()[1:] if done.returncode == 0 else None)
            return answers

        with tempfile.TemporaryDirectory(prefix="ode_decode_") as folder, ThreadPoolExecutor(os.cpu_count()) as pool:
            folder = Path(folder)
            read_, refused = 0, 0
            for (target, code), (lean, rust) in zip(cases, pool.map(ask, enumerate(cases))):
                with self.subTest(target, code=code.hex()):
                    self.assertEqual(lean, rust)
                    self.assertEqual(lean, read(target, code))
                read_ += lean is not None
                refused += lean is None
        self.assertGreater(min(read_, refused), len(cases) // 5)


if __name__ == "__main__":
    unittest.main()
