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
import ode_unified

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
    ("two bytes at once, spelled out in the contract", "(b: [8]u8) -> u64", "b[3] + 256 * b[4]", "return b.u16(3)", "return b.u16(4)"),
    ("two bytes at once, at a place that is given", "(b: [64]u8, i: vartime u64 in 0..8) -> u64", "rd16(b, 3 * i)", "return b.u16(3 * i)", "return b.u16(3 * i + 1)"),
    ("a word from its halves of two bytes", "(b: [8]u8) -> u64", "b.u32(1)", "return b.u16(1) + (b.u16(3) << 16)", "return b.u16(1) + (b.u16(2) << 16)"),
    ("one byte of two that are read at once", "(b: [8]u8) -> u64", "b[5]", "return b.u16(4) >> 8", "return b.u16(4) & 255"),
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

    def test_one_instruction_reads_or_writes_each_width(self):
        """An element of an array, a field of a record and a view of bytes: one instruction of the access's own width, wherever it lies."""
        source = """\
record Mixed { a: u8, b: u8, w: WIDTH, z: WIDTH }
fn go(mut r: [8]WIDTH, s: [8]WIDTH, m: Mixed, v: [64]u8, i: vartime u64 in 0..8) -> u64
    ensures result == 0
    stack(256)
{
    var t: [8]WIDTH
    LINE
    return 0
}
"""
        lines = {"an element": "r[3] := s[5]", "a place that is given": "r[i] := s[i]", "a field": "r[0] := m.z", "the frame": "t[2] := s[1]\n    r[1] := t[2]",
                 "bytes": "r[0] := v.VIEW(8)", "bytes at an odd place": "r[0] := v.VIEW(9)", "bytes at a place that is given": "r[0] := v.VIEW(i)"}
        word = {1: "byte ptr", 2: "word ptr", 4: "dword ptr", 8: "qword ptr"}
        for size in (1, 2, 4, 8):
            for what, line in lines.items():
                if size == 1 and "VIEW" in line: line = line.replace("v.VIEW(", "v[").replace(")", "]")
                text = source.replace("LINE", line).replace("WIDTH", f"u{8 * size}").replace("VIEW", f"u{8 * size}")
                for arch in ("x86_64", "arm64"):
                    with self.subTest(what, size=size, arch=arch):
                        code = ode_unified.parse_unified(text, "<width>", target=arch)["fns_by_name"]["go"]["impls"][arch]["lines"]
                        used = [l.split("#")[0].split("//")[0].strip() for l in code]
                        used = [l for l in used if "[" in l and not l.startswith("lea")]
                        self.assertEqual(len(used), 4 if what == "the frame" else 2, used)
                        for l in used:
                            if arch == "x86_64": self.assertRegex(l, rf"(?<!\w){word[size]}")
                            else: self.assertEqual({"ldrb": 1, "strb": 1, "ldrh": 2, "strh": 2}.get(l.split()[0]) or (4 if " w" in l.split(",")[0] else 8), size, l)


if __name__ == "__main__":
    unittest.main()
