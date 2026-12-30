#!/usr/bin/env python3
"""What a program reads and what its contract reads are the same bytes, whatever the width of either.

A word that is read is one number for the verifiers. Where two reads share bytes and are not alike, a proof says so: it splits one word, or
both, into parts. Each row here is such a pair of reads, a program that is right, and one that is wrong by one place or one byte."""
import os
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import ode_audit
import ode_tool

DEFINITIONS = """\
spec fn rd16(b: []u8, o: nat) -> nat { b[o] + 256 * b[o + 1] }
spec fn rd32(b: []u8, o: nat) -> nat { rd16(b, o) + 65536 * rd16(b, o + 2) }
spec fn rd64(b: []u8, o: nat) -> nat { rd32(b, o) + 4294967296 * rd32(b, o + 4) }
"""
# (what is read, parameters, what is promised, right, wrong)
READS = (
    ("a word, spelled out in the contract", "(b: [8]u8) -> u64", "b[2] + 256 * b[3] + 65536 * b[4] + 16777216 * b[5]", "return u64(b.u32(2))", "return u64(b.u32(3))"),
    ("the same by definitions of definitions", "(b: [16]u8) -> u64", "rd64(b, 4)", "return b.u64(4)", "return b.u64(3)"),
    ("the same at a place that is given", "(b: [64]u8, i: vartime u64 in 0..8) -> u64", "rd32(b, 8 * i)", "return u64(b.u32(8 * i))", "return u64(b.u32(8 * i + 4))"),
    ("a word whose bytes the program puts together", "(b: [8]u8) -> u64", "b.u32(1)",
     "return u64(b[1]) | (u64(b[2]) << 8) | (u64(b[3]) << 16) | (u64(b[4]) << 24)", "return u64(b[1]) | (u64(b[2]) << 8) | (u64(b[3]) << 16) | (u64(b[3]) << 24)"),
    ("a word from its halves", "(b: [8]u8) -> u64", "b.u64(0)", "return u64(b.u32(0)) + (u64(b.u32(4)) << 32)", "return u64(b.u32(4)) + (u64(b.u32(0)) << 32)"),
    ("two words that share one byte", "(b: [8]u8) -> u64", "2 * b[3]", "return (u64(b.u32(0)) >> 24) + (u64(b.u32(3)) & 255)",
     "return (u64(b.u32(0)) >> 24) + (u64(b.u32(3)) >> 24)"),
    ("two words that share one byte, under masks", "(out r: [2]u64, b: [16]u8)", "[(b.u32(3) / 4) & 0x03ffff03, (b.u32(6) / 16) & 0x03ffc0ff]",
     "r[0] := (u64(b.u32(3)) >> 2) & 0x03ffff03\n    r[1] := (u64(b.u32(6)) >> 4) & 0x03ffc0ff",
     "r[0] := (u64(b.u32(3)) >> 2) & 0x03ffff03\n    r[1] := (u64(b.u32(7)) >> 4) & 0x03ffc0ff"),
    ("a word over nine others", "(b: [16]u8) -> u64", " + ".join(f"b[{k}]" for k in range(3, 12)) + " + b[3]",
     "let s = " + " + ".join(f"(u64(b.u32({k})) >> 24)" for k in range(9)) + "\n    return s + (b.u64(3) & 255)",
     "let s = " + " + ".join(f"(u64(b.u32({k})) >> 24)" for k in range(9)) + "\n    return s + (b.u64(4) & 255)"),
    ("the same place of two arrays", "(a: [8]u8, b: [8]u8) -> u64", "a[1] + b.u32(0)", "return ((u64(a.u32(0)) >> 8) & 255) + u64(b.u32(0))",
     "return ((u64(b.u32(0)) >> 8) & 255) + u64(b.u32(0))"),
)


class Reads(unittest.TestCase):
    def test_reads_of_any_width_are_of_the_same_bytes(self):
        with tempfile.TemporaryDirectory(prefix="ode_reads_") as td:
            for what, params, promised, right, wrong in READS:
                for arch in ("x86_64", "arm64"):
                    for name, body in (("right", right), ("wrong", wrong)):
                        with self.subTest(what, arch=arch, program=name):
                            path = Path(td) / "p.ode"
                            path.write_text(f'{DEFINITIONS}extern "C" fn go{params}\n    ensures {"r" if "out r" in params else "result"} == {promised}\n    stack(64)\n{{\n    {body}\n}}\n')
                            try: said = ode_audit.pack_verified(str(path), str(Path(td) / "p.o"), fn_name="go", target=arch, verifier="both")["verdict"]
                            except SystemExit as exc: said = str(exc)[:300]
                            if name == "right": self.assertEqual(said, "shown")
                            else: self.assertNotEqual(said, "shown")


if __name__ == "__main__":
    unittest.main()
