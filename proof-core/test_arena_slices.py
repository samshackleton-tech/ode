#!/usr/bin/env pypy3
"""TDD test suite for Phase 3 Verified Arena Sub-Region Partitioning & Slicing:
1. Read-only variable-length sub-slice passing `(buf + off, n - off)` into callees (`SVal.slice`).
2. Page-aligned (`4096 B`) runtime arena partitioning into two aligned, page-disjoint read-only slices,
   plus alignment, bounds, and trace-safety negative controls.
3. Pure High-Level Ode write-only (`c.inouts = []`) cache-line (`64 B`) arena partitioning with two
   disjoint worker calls, plus false-sharing negative control.
4. Sequential sub-region pipeline inside one writable aligned arena (write slice 0, then read slice 0
   into disjoint slice 1).

All positive cases are dual-verified (`--verifier both`: Lean 4 `odeverify` + standalone `verify2.py`)
on BOTH x86-64 and AArch64. Fast and deterministic.
"""
import os
import sys
import tempfile
import unittest
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [
    HERE,
    os.path.join(ROOT, "lang"),
    os.path.join(ROOT, "core"),
    os.path.join(ROOT, "kcheck"),
]

import ode_audit

HAVE_LEAN = os.path.isfile(os.path.join(HERE, ".lake", "build", "bin", "odeverify"))
STD_STORES = (os.path.join(ROOT, "std"),)


@unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify binary")
class TestArenaSlices(unittest.TestCase):
    def _pack(self, src, fn_name, arch, verifier="both"):
        with tempfile.TemporaryDirectory(prefix="ode_slice_") as td:
            sp = Path(td) / "prog.ode"
            sp.write_text(src, encoding="utf-8")
            return ode_audit.pack_verified(
                str(sp), None, str(Path(td) / "p.o"), str(Path(td) / "p.proof"),
                fn_name=fn_name, target=arch, c_abi=True, stores=STD_STORES,
                verifier=verifier,
            )

    def test_01_readonly_runtime_subslice_sum(self):
        """Passing a runtime sub-slice `(buf + off, n - off)` into a callee expecting `m bytes`."""
        src = """\
def sum_bytes(b, k) {
    if k == 0 then 0 else sum_bytes(b, k - 1) + b[k - 1]
}

fn sum_u8(buf: m bytes, m: u64) -> u64
    requires m <= 4096
    returns sum_bytes(buf, m)
    trace depends on m
{
    var i: u64 := 0
    var acc: u64 := 0
    while i < m
        maintains 0 <= i, i <= m, acc == sum_bytes(buf, i), acc <= 255 * i
        decreases m - i
    {
        acc += buf[i]
        i += 1
    }
    return acc
}

fn sum_tail(buf: n bytes, n: u64, off: u64) -> u64
    requires n <= 4096, off <= n
    returns sum_bytes(buf[off .. n], n - off)
    trace depends on n, off
{
    if off == n {
        return 0
    }
    return sum_u8(buf + off, n - off)
}
"""
        for arch in ("x86_64", "arm64"):
            res = self._pack(src, "sum_tail", arch, verifier="both")
            self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
            self.assertEqual(list(res["verifiers"].keys()), ["odeverify", "verify2"])

    def test_02_page_aligned_arena_split_readonly_and_controls(self):
        """Split a 4 KiB-aligned arena at runtime page-aligned `split` into two 4096-byte disjoint slices."""
        src = """\
def pair_first_sum(a, b) {
    a[0] + b[0]
}

fn page_pair_sum(a: la bytes, la: u64, b: lb bytes, lb: u64) -> u64
    requires la >= 1, lb >= 1, la <= 65536, lb <= 65536
    requires aligned(a, 4096), aligned(b, 4096)
    requires disjoint(a, b, 4096)
    returns pair_first_sum(a, b)
    trace depends on la, lb
{
    let x: u64 := a[0]
    let y: u64 := b[0]
    return x + y
}

fn arena_split_pages(arena: n bytes, n: u64, split: u64) -> u64
    requires split >= 1, split < n, n <= 65536
    requires aligned(arena, 4096), aligned(split, 4096)
    returns pair_first_sum(arena[0 .. split], arena[split .. n])
    trace depends on n, split
{
    return page_pair_sum(arena, split, arena + split, n - split)
}
"""
        for arch in ("x86_64", "arm64"):
            res = self._pack(src, "arena_split_pages", arch, verifier="both")
            self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")

        # Negative control 2b: `split` only 64-byte aligned, callee demands 4096-byte alignment -> REFUSED
        src_bad_align = src.replace("aligned(split, 4096)", "aligned(split, 64)")
        with self.assertRaises(ode_audit.PackProofError) as ctx_al:
            self._pack(src_bad_align, "arena_split_pages", "x86_64", verifier="odeverify")
        self.assertIn("4096-byte aligned", str(ctx_al.exception))

        # Negative control 2c: out-of-bounds right sub-slice `(arena + split, n)` -> REFUSED
        src_bad_oob = src.replace(
            "page_pair_sum(arena, split, arena + split, n - split)",
            "page_pair_sum(arena, split, arena + split, n)",
        )
        with self.assertRaises(ode_audit.PackProofError):
            self._pack(src_bad_oob, "arena_split_pages", "x86_64", verifier="odeverify")

        # Negative control 2d: trace-safety — `split` hidden from trace while callee depends on `la, lb` -> REFUSED
        src_bad_trace = src.replace("trace depends on n, split", "trace depends on n")
        with self.assertRaises(ode_audit.PackProofError) as ctx_tr:
            self._pack(src_bad_trace, "arena_split_pages", "x86_64", verifier="odeverify")
        self.assertIn("trace", str(ctx_tr.exception).lower())

    def test_03_pure_hl_writeonly_cacheline_arena_partition(self):
        """Pure High-Level Ode write-only worker (`out` NOT read) invoked on two 64B-disjoint arena halves."""
        src = """\
def xor4(a, b) {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}

fn xor_line(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 64)
    requires aligned(out, 64), aligned(a, 64), aligned(b, 64)
    ensures out = bytes_of(xor4(words(a), words(b)))
    trace depends on nothing
{
    out.u32x4(0) := a.u32x4(0) ^ b.u32x4(0)
}

fn xor_two_lines(out_arena: 128 bytes, src_arena: 256 bytes)
    requires disjoint(out_arena, src_arena, 64)
    requires aligned(out_arena, 64), aligned(src_arena, 64)
    ensures out_arena = bytes_of(
        xor4(words(src_arena[0 .. 16]), words(src_arena[64 .. 80])) ++
        words(out_arena[16 .. 64]) ++
        xor4(words(src_arena[128 .. 144]), words(src_arena[192 .. 208])) ++
        words(out_arena[80 .. 128])
    )
    trace depends on nothing
{
    xor_line(out_arena, src_arena, src_arena + 64)
    xor_line(out_arena + 64, src_arena + 128, src_arena + 192)
}
"""
        for arch in ("x86_64", "arm64"):
            res = self._pack(src, "xor_two_lines", arch, verifier="both")
            self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")

        # Negative control 3b: false sharing on input slices at +32 instead of +64 -> REFUSED
        src_fs = src.replace("src_arena + 64", "src_arena + 32").replace("src_arena[64 .. 80]", "src_arena[32 .. 48]")
        with self.assertRaises(ode_audit.PackProofError) as ctx_fs:
            self._pack(src_fs, "xor_two_lines", "x86_64", verifier="odeverify")
        self.assertIn("64-byte", str(ctx_fs.exception))

    def test_04_inout_arena_sequential_slice_pipeline(self):
        """Sequential pipeline inside ONE aligned arena: Stage 1 writes [0..16), Stage 2 reads [0..16) -> writes [64..80)."""
        src = """\
def xor4(a, b) {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}

fn xor_line(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 64)
    requires aligned(out, 64), aligned(a, 64), aligned(b, 64)
    ensures out = bytes_of(xor4(words(a), words(b)))
    trace depends on nothing
{
    out.u32x4(0) := a.u32x4(0) ^ b.u32x4(0)
}

fn pipeline_in_arena(arena: 128 bytes, k0: 16 bytes, k1: 16 bytes)
    requires disjoint(arena, k0, k1, 64)
    requires aligned(arena, 64), aligned(k0, 64), aligned(k1, 64)
    ensures arena = bytes_of(
        xor4(words(k0), words(k1)) ++
        words(arena[16 .. 64]) ++
        xor4(xor4(words(k0), words(k1)), words(k1)) ++
        words(arena[80 .. 128])
    )
    trace depends on nothing
{
    xor_line(arena, k0, k1)
    xor_line(arena + 64, arena, k1)
}
"""
        for arch in ("x86_64", "arm64"):
            res = self._pack(src, "pipeline_in_arena", arch, verifier="both")
            self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")


if __name__ == "__main__":
    unittest.main()
