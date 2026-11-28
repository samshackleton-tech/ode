#!/usr/bin/env pypy3
"""Causal tests for Phase 2.3: hardware prefetch & non-temporal streaming stores.

Follows the Servil Software Factory Causal Testing discipline:
- `test_00` is a pure semantic RED -> GREEN causal witness on BASE: raw x86-64
  `prefetcht0 [rdi + rsi]` with a hidden offset `rsi` compiles cleanly on BASE
  and erroneously verifies as `shown` (because BASE decoded `0F 18 /1` as `nop`);
  under Phase 2.3 (`touch(B, N, S)`) both Lean `odeverify` and `verify2.py` refuse it.
- `test_01`..`test_04` cover the new HL/ISA surface with all five blind-spot rules:
  exact alignment/offset/immediate boundaries, independent execution & decoding
  oracles, verifier-level (not parse-level) negative controls paired with minimal
  positive controls, and exact emitted-row assertions.
"""
import ctypes
import mmap
import os
import platform
import subprocess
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
    os.path.join(ROOT, "advice"),
]

import ode_audit
import ode_canon
import ode_unified
import odec
import estimate
import table

HAVE_LEAN = os.path.isfile(os.path.join(HERE, ".lake", "build", "bin", "odeverify"))
STD_STORES = (os.path.join(ROOT, "std"),)


def _pack(src, fn_name, arch, verifier="both", return_rows=False):
    with tempfile.TemporaryDirectory(prefix="ode_stream_") as td:
        sp = Path(td) / "prog.ode"
        sp.write_text(src, encoding="utf-8")
        obj_p = str(Path(td) / "p.o")
        prf_p = str(Path(td) / "p.proof")
        res = ode_audit.pack_verified(
            str(sp), None, obj_p, prf_p,
            fn_name=fn_name, target=arch, c_abi=True, stores=STD_STORES,
            verifier=verifier,
        )
        if return_rows:
            tgt, dec = estimate.decode_object(obj_p, res["symbol"], target=arch)
            _, heads = estimate.load_table(tgt)
            rows = [table.find(heads, table.parse_row(row_text))[0].name for _, _, row_text in dec]
            return res, rows
        return res


def _assert_verifier_refused(tc, src, fn_name, arch, verifier, msg=""):
    """Assert `src` compiles/assembles cleanly (not a parse/lowering error!) and is refused by verification."""
    try:
        res = _pack(src, fn_name, arch, verifier=verifier)
    except (ode_audit.PackProofError, SystemExit, RuntimeError) as exc:
        # Must be a prover/verifier refusal, NEVER an HL syntax/parse/compile error!
        err = str(exc)
        bad_prefixes = ("not defined in this", "HLErr", "cannot parse", "unexpected token", "syntax")
        for bp in bad_prefixes:
            tc.assertNotIn(bp, err, f"Expected verifier refusal, got compile/parse error ({msg}): {err}")
        return err
    tc.fail(f"Expected verifier refusal ({msg}), but got verdict={res.get('verdict')!r}: {res}")


def _assert_forged_proof_rejected(tc, good_src, good_fn, bad_src, bad_fn, arch, msg=""):
    """Adversarial Bob test: pack `good_src` to get a real `.proof`, compile `bad_src` to a standalone
    ELF `.o` without calling `prove.py`, replay the renamed `.proof` directly against BOTH Lean `odeverify`
    and Python `verify2.py` independently via `audit_binary`, and assert BOTH refuse!"""
    with tempfile.TemporaryDirectory(prefix="ode_forge_") as td:
        gp = Path(td) / "good.ode"
        gp.write_text(good_src, encoding="utf-8")
        g_obj = str(Path(td) / "good.o")
        g_prf = str(Path(td) / "good.proof")
        g_res = ode_audit.pack_verified(
            str(gp), None, g_obj, g_prf,
            fn_name=good_fn, target=arch, c_abi=True, stores=STD_STORES, verifier="both",
        )
        tc.assertEqual(g_res["verdict"], "shown", g_res)
        good_sym = g_res["symbol"]
        proof_txt = Path(g_prf).read_text(encoding="utf-8")

        bp = Path(td) / "bad.ode"
        bp.write_text(bad_src, encoding="utf-8")
        parsed = ode_unified.parse_unified(bad_src, src=str(bp), c_abi_fn=bad_fn, stores=STD_STORES)
        inf = odec.compile_info(str(bp), bad_fn, target=arch, parsed=parsed)
        spec_txt, _ = ode_unified.extract_spec(
            parsed, target_key=arch, fn_name=bad_fn, include_calling=True, src=str(bp),
        )
        canon = ode_canon.canonicalize(spec_txt, contract_name=inf["symbol"])
        bad_sym = canon["symbol"]
        elf_tgt = ode_audit.parse_elf64(inf["elf"])["target"]
        bad_obj_bytes = ode_audit.merge_elf_objects(
            [inf["elf"]], elf_tgt, {inf["symbol"]: bad_sym}, bad_sym,
            embedded_ocl_bytes=canon["canonical"].encode("utf-8"),
        )
        b_obj = str(Path(td) / "bad.o")
        b_prf = str(Path(td) / "forged.proof")
        Path(b_obj).write_bytes(bad_obj_bytes)
        Path(b_prf).write_text(proof_txt.replace(good_sym, bad_sym), encoding="utf-8")

        for verifier in ("lean", "verify2"):
            with tc.subTest(forged_replay=msg, arch=arch, verifier=verifier):
                ares = ode_audit.audit_binary(b_obj, b_prf, verifier=verifier)
                tc.assertNotEqual(
                    ares["verdict"], "shown",
                    f"SECURITY BUG: {verifier} ACCEPTED forged proof for {msg} ({arch}): {ares}",
                )


def _run_x86_so(src, fn_name, invoke_fn):
    """Compile a verified x86-64 `.o` into a shared library and run it natively on Linux x86-64."""
    with tempfile.TemporaryDirectory(prefix="ode_exec_") as td:
        sp = Path(td) / "prog.ode"
        sp.write_text(src, encoding="utf-8")
        obj_p = str(Path(td) / "p.o")
        prf_p = str(Path(td) / "p.proof")
        so_p = str(Path(td) / "p.so")
        res = ode_audit.pack_verified(
            str(sp), None, obj_p, prf_p,
            fn_name=fn_name, target="x86_64", c_abi=True, stores=STD_STORES,
            verifier="both",
        )
        assert res["verdict"] == "shown", res
        subprocess.run(["cc", "-shared", "-o", so_p, obj_p], check=True)
        lib = ctypes.CDLL(so_p)
        return invoke_fn(getattr(lib, res["symbol"]))


@unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify binary")
class TestCacheStreaming(unittest.TestCase):

    def test_00_causal_witness_x86_prefetcht0_hidden_index_rejected(self):
        """Causal RED->GREEN witness: raw x86-64 `prefetcht0 [rdi + rsi]` with hidden `rsi` MUST be refused."""
        leak_asm = """\
fn leak_raw_prefetch(a: n bytes, n: u64, off: u64) -> u64
    requires off < n, n <= 4096
    returns 0
    trace depends on n
{
    for x86_64 stack 0 {
        prefetcht0 [rdi + rdx]
        xor eax, eax
        ret
    }
}
"""
        # Positive control: exact same instruction with clean `rsi` (`n`) MUST verify!
        clean_asm = """\
fn clean_raw_prefetch(a: n bytes, n: u64, off: u64) -> u64
    requires off < n, n <= 4096
    returns 0
    trace depends on n
{
    for x86_64 stack 0 {
        prefetcht0 [rdi + rsi]
        xor eax, eax
        ret
    }
}
"""
        for verifier in ("lean", "verify2"):
            with self.subTest(verifier=verifier):
                _assert_verifier_refused(self, leak_asm, "leak_raw_prefetch", "x86_64", verifier,
                                         "hidden rdx in prefetcht0 [rdi + rdx]")
        res_ok, rows_ok = _pack(clean_asm, "clean_raw_prefetch", "x86_64", verifier="both", return_rows=True)
        self.assertEqual(res_ok["verdict"], "shown", res_ok)
        self.assertIn("prefetcht0i", rows_ok)
        _assert_forged_proof_rejected(
            self, clean_asm, "clean_raw_prefetch", leak_asm, "leak_raw_prefetch",
            "x86_64", "hidden rdx replayed with clean prefetch proof",
        )

    def test_01_prefetch_l1_and_nta_hl_and_boundaries(self):
        """HL `prefetch_l1`/`prefetch_nta` verify on both arches, enforce trace safety & imm boundaries."""
        good = """\
def sum_b(a, k) {
    if k == 0 then 0 else sum_b(a, k - 1) + a[k - 1]
}

fn sum_prefetched(a: n bytes, n: u64) -> u64
    requires n <= 4096
    returns sum_b(a, n)
    trace depends on n
{
    var acc: u64 := 0
    var i: u64 := 0
    prefetch_l1(a, 0)
    prefetch_nta(a, 64)
    while i < n
        maintains 0 <= i, i <= n, acc == sum_b(a, i), acc <= 255 * i
        decreases n - i
    {
        let b: u64 := a[i]
        acc := acc + b
        i := i + 1
    }
    return acc
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch, case="positive"):
                res, rows = _pack(good, "sum_prefetched", arch, verifier="both", return_rows=True)
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                if arch == "x86_64":
                    self.assertIn("prefetcht0", rows)
                    self.assertIn("prefetchnta", rows)
                else:
                    self.assertIn("prfm_l1", rows)
                    self.assertIn("prfm_strm", rows)

        # Exact AArch64 prfm upper immediate boundary: 32760 succeeds, 32768 fails encoding!
        prfm_max = """\
fn prfm_boundary(a: n bytes, n: u64) -> u64
    requires n <= 4096
    returns 0
    trace depends on n
{
    prefetch_l1(a, 32760)
    return 0
}
"""
        res_max, rows_max = _pack(prfm_max, "prfm_boundary", "arm64", verifier="both", return_rows=True)
        self.assertEqual(res_max["verdict"], "shown", res_max)
        self.assertIn("prfm_l1", rows_max)
        with self.assertRaises(Exception):
            _pack(prfm_max.replace("32760", "32768"), "prfm_boundary", "arm64", verifier="lean")

        # Negative control: HL prefetch at a hidden offset leaks into the cache trace!
        leak_hl = """\
fn leak_prefetch(a: n bytes, n: u64, off: u64) -> u64
    requires off < n, n <= 4096
    returns 0
    trace depends on n
{
    let p: u64 := a +% off
    prefetch_l1(p, 0)
    return 0
}
"""
        for arch in ("x86_64", "arm64"):
            for verifier in ("lean", "verify2"):
                with self.subTest(arch=arch, verifier=verifier, case="hidden_hl_prefetch"):
                    _assert_verifier_refused(self, leak_hl, "leak_prefetch", arch, verifier,
                                             f"{arch}/{verifier} hidden offset prefetch")
            clean_hl_same = leak_hl.replace("trace depends on n", "trace depends on n, off")
            _assert_forged_proof_rejected(
                self, clean_hl_same, "leak_prefetch", leak_hl, "leak_prefetch",
                arch, "hidden HL prefetch replayed with clean proof",
            )

    def test_02_x86_streaming_stores_128_and_512_alignment_boundaries(self):
        """x86-64 16B and 64B `vmovntdq` enforce exact alignment boundaries and execute natively."""
        src_16_ok = """\
fn stream_copy32(src: 32 bytes, dst: 32 bytes)
    requires aligned(dst, 16)
    requires disjoint(src, dst, 64)
    ensures dst = bytes_of(words(src))
    trace depends on nothing
{
    let v0: u32x4 := src.u32x4(0)
    let v1: u32x4 := src.u32x4(16)
    stream_u32x4(dst, 0, v0)
    stream_u32x4(dst, 16, v1)
}
"""
        res, rows = _pack(src_16_ok, "stream_copy32", "x86_64", verifier="both", return_rows=True)
        self.assertEqual(res["verdict"], "shown", res)
        self.assertEqual(rows.count("store128nt"), 2)

        # Negative control 1: drop `aligned(dst, 16)` -> both verifiers must refuse (direct & forged replay)!
        src_16_no_align = src_16_ok.replace("    requires aligned(dst, 16)\n", "")
        for verifier in ("lean", "verify2"):
            with self.subTest(case="missing_aligned16", verifier=verifier):
                _assert_verifier_refused(self, src_16_no_align, "stream_copy32", "x86_64", verifier,
                                         "missing aligned(dst, 16)")
        _assert_forged_proof_rejected(
            self, src_16_ok, "stream_copy32", src_16_no_align, "stream_copy32",
            "x86_64", "store128nt without aligned(dst, 16)",
        )

        # Negative control 2: `aligned(dst, 16)` present, but offset = 4 (misaligned!) -> refused!
        src_16_bad_off = """\
fn stream_bad_off(src: 16 bytes, dst: 32 bytes)
    requires aligned(dst, 16)
    requires disjoint(src, dst, 64)
    ensures dst = bytes_of(words(dst[0..4]) ++ words(src) ++ words(dst[20..32]))
    trace depends on nothing
{
    let v0: u32x4 := src.u32x4(0)
    stream_u32x4(dst, 4, v0)
}
"""
        for verifier in ("lean", "verify2"):
            with self.subTest(case="misaligned_off4", verifier=verifier):
                _assert_verifier_refused(self, src_16_bad_off, "stream_bad_off", "x86_64", verifier,
                                         "offset 4 not 16-byte aligned")

        # 64-byte AVX-512 `vmovntdq [dst + N], zmm` at exact boundary 0 and 64
        src_64_ok = """\
fn stream_copy128(src: 128 bytes, dst: 128 bytes)
    requires aligned(dst, 64)
    requires disjoint(src, dst, 64)
    ensures dst = bytes_of(words(src))
    trace depends on nothing
{
    let v0: u32x16 := src.u32x16(0)
    let v1: u32x16 := src.u32x16(64)
    stream_u32x16(dst, 0, v0)
    stream_u32x16(dst, 64, v1)
}
"""
        res64, rows64 = _pack(src_64_ok, "stream_copy128", "x86_64", verifier="both", return_rows=True)
        self.assertEqual(res64["verdict"], "shown", res64)
        self.assertEqual(rows64.count("store512nt"), 2)

        # Negative control 3: `aligned(dst, 32)` is strictly < 64 -> refused (direct & forged replay)!
        src_64_align32 = src_64_ok.replace("aligned(dst, 64)", "aligned(dst, 32)")
        for verifier in ("lean", "verify2"):
            with self.subTest(case="aligned32_not_64", verifier=verifier):
                _assert_verifier_refused(self, src_64_align32, "stream_copy128", "x86_64", verifier,
                                         "aligned(dst, 32) insufficient for 64B vmovntdq")
        _assert_forged_proof_rejected(
            self, src_64_ok, "stream_copy128", src_64_align32, "stream_copy128",
            "x86_64", "store512nt with aligned(dst, 32) < 64",
        )

        # Independent oracle: execute compiled `stream_copy32` and `stream_copy128` natively on x86-64 Linux!
        if sys.platform.startswith("linux") and platform.machine() == "x86_64":
            def _run32(fn):
                fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
                fn.restype = None
                src_b = bytes((i * 37 + 11) & 0xFF for i in range(32))
                buf = mmap.mmap(-1, 4096)  # page-aligned -> 64B & 16B aligned
                try:
                    buf[0:32] = src_b
                    base = ctypes.addressof(ctypes.c_char.from_buffer(buf))
                    fn(base, base + 64)
                    self.assertEqual(bytes(buf[64:96]), src_b)
                finally:
                    buf.close()
            _run_x86_so(src_16_ok, "stream_copy32", _run32)

            def _run128(fn):
                fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
                fn.restype = None
                src_b = bytes((i * 53 + 7) & 0xFF for i in range(128))
                buf = mmap.mmap(-1, 4096)
                try:
                    buf[0:128] = src_b
                    base = ctypes.addressof(ctypes.c_char.from_buffer(buf))
                    fn(base, base + 128)
                    self.assertEqual(bytes(buf[128:256]), src_b)
                finally:
                    buf.close()
            _run_x86_so(src_64_ok, "stream_copy128", _run128)

    def test_03_arm64_streaming_pair_stores_stnp64_and_stnp128_boundaries(self):
        """AArch64 `stnp` 16B scalar pair and 32B NEON pair verify and catch OOB on the 2nd half."""
        src_pair64 = """\
fn stream_pair_u64(src: 32 bytes, dst: 32 bytes)
    requires disjoint(src, dst, 64)
    ensures dst = bytes_of(words(src))
    trace depends on nothing
{
    let w0: u64 := src.u64(0)
    let w1: u64 := src.u64(8)
    let w2: u64 := src.u64(16)
    let w3: u64 := src.u64(24)
    stream_u64x2(dst, 0, w0, w1)
    stream_u64x2(dst, 16, w2, w3)
}
"""
        res, rows = _pack(src_pair64, "stream_pair_u64", "arm64", verifier="both", return_rows=True)
        self.assertEqual(res["verdict"], "shown", res)
        self.assertEqual(rows.count("stnp64"), 2)

        # Negative control: 2nd half of `stnp64` at offset 24 overflows 32-byte `dst` (`[24..40)`)!
        src_pair64_oob = """\
fn stream_pair_u64_oob(src: 16 bytes, dst: 32 bytes)
    requires disjoint(src, dst, 64)
    ensures dst = bytes_of(words(src) ++ words(src))
    trace depends on nothing
{
    let w0: u64 := src.u64(0)
    let w1: u64 := src.u64(8)
    stream_u64x2(dst, 0, w0, w1)
    stream_u64x2(dst, 24, w0, w1)
}
"""
        for verifier in ("lean", "verify2"):
            with self.subTest(case="stnp64_second_half_oob", verifier=verifier):
                _assert_verifier_refused(self, src_pair64_oob, "stream_pair_u64_oob", "arm64", verifier,
                                         "stnp64 second 8B half past end of 32B dst")

        src_pair128 = """\
fn stream_pair_u32x4(src: 64 bytes, dst: 64 bytes)
    requires disjoint(src, dst, 64)
    ensures dst = bytes_of(words(src))
    trace depends on nothing
{
    let v0: u32x4 := src.u32x4(0)
    let v1: u32x4 := src.u32x4(16)
    let v2: u32x4 := src.u32x4(32)
    let v3: u32x4 := src.u32x4(48)
    stream_u32x4x2(dst, 0, v0, v1)
    stream_u32x4x2(dst, 32, v2, v3)
}
"""
        res128, rows128 = _pack(src_pair128, "stream_pair_u32x4", "arm64", verifier="both", return_rows=True)
        self.assertEqual(res128["verdict"], "shown", res128)
        self.assertEqual(rows128.count("stnp128"), 2)

        # Negative control: 2nd half of `stnp128` at offset 48 overflows 64-byte `dst` (`[48..80)`)!
        src_pair128_oob = """\
fn stream_pair_u32x4_oob(src: 32 bytes, dst: 64 bytes)
    requires disjoint(src, dst, 64)
    ensures dst = bytes_of(words(src) ++ words(src))
    trace depends on nothing
{
    let v0: u32x4 := src.u32x4(0)
    let v1: u32x4 := src.u32x4(16)
    stream_u32x4x2(dst, 0, v0, v1)
    stream_u32x4x2(dst, 48, v0, v1)
}
"""
        for verifier in ("lean", "verify2"):
            with self.subTest(case="stnp128_second_half_oob", verifier=verifier):
                _assert_verifier_refused(self, src_pair128_oob, "stream_pair_u32x4_oob", "arm64", verifier,
                                         "stnp128 second 16B half past end of 64B dst")

    def test_04_advice_classifies_all_phase23_rows(self):
        """`advice/estimate.py` classifies all 9 Phase 2.3 rows without falling back to `other`."""
        expected_x86 = {
            "prefetcht0": "prefetch",
            "prefetcht0i": "prefetch",
            "prefetchnta": "prefetch",
            "store128nt": "vec_store",
            "store512nt": "wide_store",
        }
        expected_arm = {
            "prfm_l1": "prefetch",
            "prfm_strm": "prefetch",
            "stnp64": "store",
            "stnp128": "vec_store",
        }
        for row_name, want in expected_x86.items():
            self.assertEqual(estimate.classify_row(row_name, "x86_64"), want, row_name)
        for row_name, want in expected_arm.items():
            self.assertEqual(estimate.classify_row(row_name, "arm64"), want, row_name)
        for arch_key, arch_cfg in estimate.ARCHS.items():
            self.assertIn("prefetch", arch_cfg["classes"], arch_key)


if __name__ == "__main__":
    unittest.main()
