#!/usr/bin/env python3
"""Causal, cross-architecture, native, and adversarial soundness tests for Proposal 2:
scalar bitwise `^`, generalized 64-bit `&`, and symmetric `|` across ISA tables,
Lean verifier (`odeverify`), independent Rust verifier (`ode-verify2`), and High-Level Ode."""

import ctypes
import os
import platform
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "lang"))
sys.path.insert(0, os.path.join(ROOT, "core"))
sys.path.insert(0, os.path.join(ROOT, "kcheck"))

import ode as ode_spec
import ode_audit


HOST_ARCH = "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "x86_64"


def _dual_pack(src_text, fn_name, tmpdir, targets=("x86_64", "arm64")):
    """Compile and dual-verify `fn_name` with both `odeverify` and `ode-verify2` on each target."""
    res = {}
    p = os.path.join(tmpdir, f"{fn_name}.ode")
    with open(p, "w", encoding="utf-8") as f:
        f.write(src_text)
    for tgt in targets:
        obj = os.path.join(tmpdir, f"{fn_name}_{tgt}.o")
        prf = os.path.join(tmpdir, f"{fn_name}_{tgt}.proof")
        info = ode_audit.pack_verified(
            p, None, obj, prf, fn_name=fn_name, target=tgt, c_abi=True,
            verifier="both",
        )
        res[tgt] = {"info": info, "obj": obj, "proof": prf, "ode": p}
    return res


def _load_fn(obj_path, sym_name, so_path, restype, argtypes):
    """Load verified ELF64 function natively on both Linux x86-64 (`cc -shared`) and macOS Apple Silicon (`MAP_JIT`)."""
    if sys.platform != "darwin":
        r = subprocess.run(
            ["cc", "-shared", "-o", so_path, obj_path],
            capture_output=True, text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"link failed:\n{r.stdout}\n{r.stderr}")
        lib = ctypes.CDLL(so_path)
        fn = getattr(lib, sym_name)
        fn.restype = restype
        fn.argtypes = argtypes
        return fn, lib
    with open(obj_path, "rb") as f:
        parsed = ode_audit.parse_elf64(f.read())
    tbuf = parsed["by_name"][".text"][0]["body"]
    entry_off = next(s["value"] for s in parsed["symbols"] if s["name"] == sym_name)
    bin_path = so_path + ".bin"
    with open(bin_path, "wb") as f:
        f.write(tbuf)
    c_path = so_path + ".c"
    with open(c_path, "w", encoding="utf-8") as f:
        f.write(
            "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n"
            "#include <sys/mman.h>\n#include <pthread.h>\n#include <libkern/OSCacheControl.h>\n"
            "void *ode_load_jit(const char *path, size_t n, size_t off) {\n"
            "  FILE *f = fopen(path, \"rb\"); if (!f) return NULL;\n"
            "  uint8_t *tmp = (uint8_t*)malloc(n); if (!tmp) { fclose(f); return NULL; }\n"
            "  size_t got = fread(tmp, 1, n, f); fclose(f);\n"
            "  if (got != n) { free(tmp); return NULL; }\n"
            "  size_t psz = ((n + 16383) / 16384) * 16384; if (psz < 16384) psz = 16384;\n"
            "  void *mem = mmap(NULL, psz, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANONYMOUS|MAP_JIT, -1, 0);\n"
            "  if (mem == MAP_FAILED) { free(tmp); return NULL; }\n"
            "  pthread_jit_write_protect_np(0);\n"
            "  memcpy(mem, tmp, n);\n"
            "  pthread_jit_write_protect_np(1);\n"
            "  free(tmp);\n"
            "  sys_icache_invalidate(mem, n);\n"
            "  return (uint8_t*)mem + off;\n"
            "}\n"
        )
    r = subprocess.run(["cc", "-shared", "-o", so_path, c_path], capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"darwin jit shim build failed:\n{r.stdout}\n{r.stderr}")
    lib = ctypes.CDLL(so_path)
    loader = lib.ode_load_jit
    loader.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_size_t]
    loader.restype = ctypes.c_void_p
    addr = loader(bin_path.encode("utf-8"), len(tbuf), entry_off)
    if not addr:
        raise RuntimeError("ode_load_jit failed")
    fn = ctypes.CFUNCTYPE(restype, *argtypes)(addr)
    return fn, (lib, addr)


class ScalarBitwiseTests(unittest.TestCase):
    def test_01_scalar_xor_and_or_bytes_dual_verify_and_native(self):
        """Scalar `^`, `&`, `|` on bytes dual-verify with identical contract IDs and match real silicon."""
        src = """
fn sb_xor(a: u8, b: u8) -> u8
    returns a ^ b
    trace depends on nothing
{
    return a ^ b
}

fn sb_and(a: u8, b: u8) -> u8
    returns a & b
    trace depends on nothing
{
    return a & b
}

fn sb_or(a: u8, b: u8) -> u8
    returns a | b
    trace depends on nothing
{
    return a | b
}

fn sb_xor_imm(a: u8) -> u8
    returns (a ^ 99) ^ 0
    trace depends on nothing
{
    let t := 0x63 ^ a
    return t ^ 0
}
"""
        with tempfile.TemporaryDirectory() as d:
            for fn_name, py_fn, unary in [
                ("sb_xor", lambda a, b: a ^ b, False),
                ("sb_and", lambda a, b: a & b, False),
                ("sb_or", lambda a, b: a | b, False),
                ("sb_xor_imm", lambda a, _: a ^ 0x63, True),
            ]:
                out = _dual_pack(src, fn_name, tmpdir=d)
                self.assertEqual(out["x86_64"]["info"]["verdict"], "shown")
                self.assertEqual(out["arm64"]["info"]["verdict"], "shown")
                self.assertEqual(
                    out["x86_64"]["info"]["symbol"],
                    out["arm64"]["info"]["symbol"],
                    f"{fn_name} contract ID differed across targets",
                )
                argtypes = [ctypes.c_uint64] if unary else [ctypes.c_uint64, ctypes.c_uint64]
                sym, _keep = _load_fn(
                    out[HOST_ARCH]["obj"], out[HOST_ARCH]["info"]["symbol"],
                    os.path.join(d, f"{fn_name}.so"), ctypes.c_uint64, argtypes,
                )
                if unary:
                    for a in (0, 1, 0x1b, 0x63, 0x80, 0xFF):
                        self.assertEqual(sym(a), py_fn(a, 0))
                else:
                    for a in (0, 1, 0x55, 0xAA, 0x80, 0xFF):
                        for b in (0, 1, 0x33, 0xCC, 0x7F, 0xFF):
                            self.assertEqual(sym(a, b), py_fn(a, b), f"{fn_name}({a}, {b})")

    def test_02_xor_identities_self_cancel_and_bit_hull(self):
        """`(a ^ b) ^ b == a`, `a ^ a == 0`, constant folding, and exact `{0,1}^2` hull dual-verify."""
        src = """
fn sb_cancel(a: u8, b: u8) -> u8
    returns a
    trace depends on nothing
{
    let m := a ^ b
    return m ^ b
}

fn sb_self_zero(a: u8) -> u64
    returns 0
    trace depends on nothing
{
    let z := a ^ a
    let k := (0x1b ^ 0x63) ^ 0x78
    return z + k
}

fn sb_bit_xor(a: u64, b: u64) -> u64
    requires 0 <= a, a <= 1, 0 <= b, b <= 1
    returns (a + b) % 2 below 2
    trace depends on nothing
{
    return a ^ b
}
"""
        with tempfile.TemporaryDirectory() as d:
            for fn_name in ("sb_cancel", "sb_self_zero", "sb_bit_xor"):
                out = _dual_pack(src, fn_name, tmpdir=d)
                self.assertEqual(out["x86_64"]["info"]["verdict"], "shown")
                self.assertEqual(out["arm64"]["info"]["verdict"], "shown")
                self.assertEqual(
                    out["x86_64"]["info"]["symbol"],
                    out["arm64"]["info"]["symbol"],
                )
            sym, _keep = _load_fn(
                out[HOST_ARCH]["obj"], out[HOST_ARCH]["info"]["symbol"],
                os.path.join(d, "sb_bit_xor.so"), ctypes.c_uint64, [ctypes.c_uint64, ctypes.c_uint64],
            )
            for a in (0, 1):
                for b in (0, 1):
                    self.assertEqual(sym(a, b), a ^ b)

    def test_03_gf256_xtime_and_stream_xor_loop_native(self):
        """Constant-time GF(2^8) `xtime` and a variable-length XOR buffer loop dual-verify and run natively."""
        src = """
def gf_xtime(a) {
    if a / 128 == 1 then ((a * 2) % 256) ^ 27 else (a * 2) % 256
}

fn sb_xtime(a: u8) -> u8
    returns gf_xtime(a)
    trace depends on nothing
{
    let sh := (a << 1) & 255
    let hi := a >> 7
    let mask := select(hi == 1, 27, 0)
    return sh ^ mask
}

def xor_stream64(p, k) {
    [ p[j] ^ k[j] for j in 0..64 ]
}

fn sb_xor_buf(dst: 64 bytes, p: n bytes, k: n bytes, n: number)
    requires n == 64
    requires disjoint(dst, p, 1), disjoint(dst, k, 1)
    ensures dst = xor_stream64(p, k)
    trace depends on n
{
    for i in 0..64
        writes dst[..i] = xor_stream64(p, k)
    {
        dst[i] := p[i] ^ k[i]
    }
    return
}
"""
        with tempfile.TemporaryDirectory() as d:
            out_x = _dual_pack(src, "sb_xtime", tmpdir=d)
            out_b = _dual_pack(src, "sb_xor_buf", tmpdir=d)
            self.assertEqual(out_x["x86_64"]["info"]["symbol"], out_x["arm64"]["info"]["symbol"])
            self.assertEqual(out_b["x86_64"]["info"]["symbol"], out_b["arm64"]["info"]["symbol"])

            fx, _kx = _load_fn(
                out_x[HOST_ARCH]["obj"], out_x[HOST_ARCH]["info"]["symbol"],
                os.path.join(d, "sb_xtime.so"), ctypes.c_uint64, [ctypes.c_uint64],
            )
            for a in range(256):
                want = ((a << 1) & 0xFF) ^ (0x1B if (a & 0x80) else 0)
                self.assertEqual(fx(a), want)

            fb, _kb = _load_fn(
                out_b[HOST_ARCH]["obj"], out_b[HOST_ARCH]["info"]["symbol"],
                os.path.join(d, "sb_xor_buf.so"), None,
                [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64],
            )
            pt = bytes((i * 37 + 11) & 0xFF for i in range(64))
            ks = bytes((i * 53 + 99) & 0xFF for i in range(64))
            dst = ctypes.create_string_buffer(64)
            fb(dst, pt, ks, 64)
            self.assertEqual(dst.raw, bytes(a ^ b for a, b in zip(pt, ks)))

    def test_04_adversarial_soundness_rejects_bogus_bounds_both_verifiers(self):
        """Non-0/1 `&` must NEVER prove `<= 1`, non-byte `^` must NEVER prove `< 256`, and wrong ops fail."""
        cases = [
            (
                "bad_and_not_bit",
                """
fn bad_and_not_bit(a: u8, b: u8) -> u64
    returns a & b below 2
    trace depends on nothing
{
    return a & b
}
""",
            ),
            (
                "bad_xor_not_byte",
                """
fn bad_xor_not_byte(a: u64, b: u64) -> u64
    requires 0 <= a, a <= 300, 0 <= b, b <= 300
    returns a ^ b below 256
    trace depends on nothing
{
    return a ^ b
}
""",
            ),
            (
                "bad_or_vs_xor",
                """
fn bad_or_vs_xor(a: u8, b: u8) -> u8
    returns a ^ b
    trace depends on nothing
{
    return a | b
}
""",
            ),
        ]
        for fn_name, src in cases:
            with tempfile.TemporaryDirectory() as d:
                p = os.path.join(d, f"{fn_name}.ode")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(src)
                for tgt in ("x86_64", "arm64"):
                    with self.assertRaises((Exception, SystemExit), msg=f"{fn_name} should have been refused on {tgt}"):
                        ode_audit.pack_verified(
                            p, None, os.path.join(d, f"{tgt}.o"), os.path.join(d, f"{tgt}.p"),
                            fn_name=fn_name, target=tgt, c_abi=True, verifier="both",
                        )

        # Invoke `odeverify` and `ode-verify2` INDEPENDENTLY on forged `.stmt` + `.proof`
        # files across BOTH x86_64 and arm64 (bypassing prefilter and symbol hash), checking
        # that each binary accepts the valid control (`rc == 0`) and cleanly refuses the forged
        # obligation (`rc == 1`, not a crash/signal/usage error).
        forged_cases = [
            (
                "ok_and8",
                """
fn ok_and8(a: u8, b: u8) -> u8
    returns a & b
    trace depends on nothing
{
    return a & b
}
""",
                "retbelow 256",
                "retbelow 2",
            ),
            (
                "ok_xor_wide",
                """
fn ok_xor_wide(a: u64, b: u64) -> u64
    requires 0 <= a, a <= 300, 0 <= b, b <= 300
    returns a ^ b below 65536
    trace depends on nothing
{
    return a ^ b
}
""",
                "retbelow 65536",
                "retbelow 256",
            ),
        ]
        odeverify_bin = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")
        verify2_bin = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")
        tables = {
            "x86_64": os.path.join(ROOT, "core", "x86.tab"),
            "arm64": os.path.join(ROOT, "arm64", "arm64.tab"),
        }
        import ode_canon
        import ode_unified
        import statement as ode_stmt
        for fn_name, src, old_tok, new_tok in forged_cases:
            with tempfile.TemporaryDirectory() as d:
                out = _dual_pack(src, fn_name, tmpdir=d)
                for tgt in ("x86_64", "arm64"):
                    sym_name = out[tgt]["info"]["symbol"]
                    prf_path = out[tgt]["proof"]
                    parsed = ode_unified.parse_unified(src, src=f"{fn_name}.ode", c_abi_fn=fn_name)
                    raw_spec, _ = ode_unified.extract_spec(
                        parsed, target_key=tgt, fn_name=fn_name, include_calling=False, src=f"{fn_name}.ode",
                    )
                    canon = ode_canon.canonicalize(raw_spec, fn_name)
                    ocl_bound = ode_canon.bind_symbol(canon["canonical"], sym_name)
                    stmt_ok = "\n".join(ode_stmt.statement(ocl_bound, [(out[tgt]["obj"], sym_name)])) + "\n"
                    self.assertIn(old_tok, stmt_ok)
                    forged_stmt = stmt_ok.replace(old_tok, new_tok, 1)
                    stmt_path = os.path.join(d, f"{fn_name}_{tgt}_ok.stmt")
                    forged_path = os.path.join(d, f"{fn_name}_{tgt}_forged.stmt")
                    with open(stmt_path, "w", encoding="utf-8") as f:
                        f.write(stmt_ok)
                    with open(forged_path, "w", encoding="utf-8") as f:
                        f.write(forged_stmt)
                    for vname, vbin in [("odeverify", odeverify_bin), ("ode-verify2", verify2_bin)]:
                        r_ok = subprocess.run([vbin, tables[tgt], stmt_path, prf_path], capture_output=True, text=True)
                        self.assertEqual(r_ok.returncode, 0, f"{vname}/{tgt} should accept valid {fn_name}: {r_ok.stdout}{r_ok.stderr}")
                        r_bad = subprocess.run([vbin, tables[tgt], forged_path, prf_path], capture_output=True, text=True)
                        self.assertEqual(
                            r_bad.returncode, 1,
                            f"SOUNDNESS BUG or crash: {vname}/{tgt} rc={r_bad.returncode} on forged {fn_name}!\n{r_bad.stdout}{r_bad.stderr}",
                        )
                        combined = (r_bad.stdout + r_bad.stderr).lower()
                        self.assertTrue(
                            "need entail" in combined or "refused" in combined or "fail" in combined or "proof" in combined,
                            f"unexpected refusal message from {vname}/{tgt}: {combined}",
                        )

    def test_05_kcheck_concrete_eval_scalar_and_word_preserved(self):
        """`kcheck/ode.py` evaluates scalar `^`/`&`/`|` on non-negative integers, rejects negatives, and preserves 32-bit `Word` ops."""
        sp = ode_spec.Spec("""
def f_scalar(a, b) { (a ^ b) + (a & b) + (a | b) }
def f_word(a, b) { word(a) ^ word(b) }
def f_xor(a, b) { a ^ b }
""")
        A = ode_spec.Numbers()
        for a, b in [(0, 0), (1, 1), (0x55, 0xAA), (0x12345678, 0x9ABCDEF0)]:
            got = sp.call(A, "f_scalar", a, b)
            self.assertEqual(got, (a ^ b) + (a & b) + (a | b))
            w = sp.call(A, "f_word", a, b)
            self.assertEqual(w.v, (a ^ b) & 0xFFFFFFFF)
        with self.assertRaises(ode_spec.Err):
            sp.call(A, "f_xor", -1, 1)

    def test_06_audit_regressions_parity_const_and_cancel_trace_and_x86_neg_imm(self):
        """Regression tests for fresh-context audit findings: bit `^ 1` Lean/Rust parity,
        two-constant AND `(3 & 5) == (5 & 3) == 1`, symmetric chained XOR cancellation,
        trace leak refusal on XOR, and x86-64 sign-extended negative `xor` immediates."""
        src = """
fn sb_bit_not_parity(x: u64, y: u8, z: u8) -> u64
    requires 0 <= x, x <= 1
    returns (x ^ 1) + (1 ^ x) + (y ^ z)
    trace depends on nothing
{
    let a: u64 := x ^ 1
    let b: u64 := 1 ^ x
    let c: u64 := y ^ z
    return a + b + c
}

fn sb_const_and_fold(x: u8) -> u64
    returns (3 & 5) + (5 & 3) + (x & 1)
    trace depends on nothing
{
    let a: u64 := 3
    let b: u64 := 5
    return (a & b) + (b & a) + (x & 1)
}

fn sb_chain_cancel(a: u8, b: u8, c: u8) -> u8
    returns c
    trace depends on nothing
{
    let p: u64 := a ^ b
    let q: u64 := p ^ c
    return p ^ q
}
"""
        with tempfile.TemporaryDirectory() as d:
            for fn_name in ("sb_bit_not_parity", "sb_const_and_fold", "sb_chain_cancel"):
                out = _dual_pack(src, fn_name, tmpdir=d)
                self.assertEqual(out["x86_64"]["info"]["verdict"], "shown")
                self.assertEqual(out["arm64"]["info"]["verdict"], "shown")
                self.assertEqual(out["x86_64"]["info"]["symbol"], out["arm64"]["info"]["symbol"])

        # Trace non-interference: branching on `a ^ b` where `a` is kept out of the trace MUST fail.
        leak_src = """
fn sb_xor_leak(a: u8, b: u8) -> u64
    returns 1
    trace depends on b
{
    let c: u64 := a ^ b
    if c == 0 {
        return 1
    }
    return 1
}
"""
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "leak.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(leak_src)
            for tgt in ("x86_64", "arm64"):
                with self.assertRaises((Exception, SystemExit)):
                    ode_audit.pack_verified(
                        p, None, os.path.join(d, f"leak_{tgt}.o"), os.path.join(d, f"leak_{tgt}.p"),
                        fn_name="sb_xor_leak", target=tgt, c_abi=True, verifier="both",
                    )

        # x86-64 negative sign-extended immediate & extended-register decode checks
        from core import asm as x86_asm, decode as x86_decode, table as x86_table
        for line, want_row, want_imm in [
            ("xor rax, -1", "xor64_ri", (1 << 64) - 1),
            ("xor r8, -128", "xor64_ri", (1 << 64) - 128),
            ("xor rax, -2147483648", "xor64_ri", (1 << 64) - (1 << 31)),
        ]:
            _, bs = x86_asm.instruction(line)
            dec = x86_decode.decode(bs, 0, 0, lambda *a: ())
            self.assertIsNotNone(dec, f"decode failed for `{line}`")
            _, text = dec
            row, bind = x86_table.find(x86_decode.HEADS, x86_table.parse_row(text))
            self.assertEqual(row.name, want_row)
            self.assertEqual(int(bind["I"], 0), want_imm)
        # Extended registers: `xor rax, r8` must NOT decode as `xor64_same`!
        for line, want_row in [("xor rax, r8", "xor64_rr"), ("xor r8, rax", "xor64_rr"), ("xor r8, r8", "xor64_same")]:
            _, bs = x86_asm.instruction(line)
            _, text = x86_decode.decode(bs, 0, 0, lambda *a: ())
            row, _ = x86_table.find(x86_decode.HEADS, x86_table.parse_row(text))
            self.assertEqual(row.name, want_row, f"wrong row for `{line}`: {row.name}")

    def test_07_affine_sum_bitwidth_and_symlow_dual_verify(self):
        """`rowBoundedBy` proves affine-sum byte rotations & negative-coeff differences `< 256` in both verifiers."""
        src = """
def rot1(y) { ((y % 128) * 2) + (y / 128) }
def rot2(y) { ((y % 64) * 4) + (y / 64) }
def rot3(y) { ((y % 32) * 8) + (y / 32) }
def rot4(y) { ((y % 16) * 16) + (y / 16) }
def aff_rot(y) {
    ((((y ^ rot1(y)) ^ rot2(y)) ^ rot3(y)) ^ rot4(y)) ^ 99
}

fn sb_aff_rot(y: u8) -> u8
    returns aff_rot(y)
    trace depends on nothing
{
    let r1: u64 := ((y & 127) << 1) + (y >> 7)
    let r2: u64 := ((y & 63) << 2) + (y >> 6)
    let r3: u64 := ((y & 31) << 3) + (y >> 5)
    let r4: u64 := ((y & 15) << 4) + (y >> 4)
    let t1: u64 := y ^ r1
    let t2: u64 := t1 ^ r2
    let t3: u64 := t2 ^ r3
    let t4: u64 := t3 ^ r4
    return (t4 ^ 99) & 255
}

def neg_coeff_xor(y) {
    (128 + (y / 2) - (y % 128)) ^ (y / 128)
}

fn sb_neg_coeff_xor(y: u8) -> u8
    returns neg_coeff_xor(y)
    trace depends on nothing
{
    let d: u64 := (128 + (y >> 1)) - (y & 127)
    let h: u64 := y >> 7
    return (d ^ h) & 255
}
"""
        with tempfile.TemporaryDirectory() as d:
            for fn_name in ("sb_aff_rot", "sb_neg_coeff_xor"):
                out = _dual_pack(src, fn_name, tmpdir=d)
                self.assertEqual(out["x86_64"]["info"]["verdict"], "shown")
                self.assertEqual(out["arm64"]["info"]["verdict"], "shown")
                self.assertEqual(out["x86_64"]["info"]["symbol"], out["arm64"]["info"]["symbol"])
            f_aff, _k1 = _load_fn(
                out_aff := _dual_pack(src, "sb_aff_rot", tmpdir=d)[HOST_ARCH]["obj"],
                _dual_pack(src, "sb_aff_rot", tmpdir=d)[HOST_ARCH]["info"]["symbol"],
                os.path.join(d, "sb_aff_rot.so"), ctypes.c_uint64, [ctypes.c_uint64],
            )
            for y in range(256):
                r1 = ((y & 127) << 1) | (y >> 7)
                r2 = ((y & 63) << 2) | (y >> 6)
                r3 = ((y & 31) << 3) | (y >> 5)
                r4 = ((y & 15) << 4) | (y >> 4)
                self.assertEqual(f_aff(y), y ^ r1 ^ r2 ^ r3 ^ r4 ^ 99)

    def test_08_soundness_rejects_unbounded_affine_xor(self):
        """An affine sum that can reach 257 (`2*(y%128) + y/64`) MUST NOT be bounded `< 256`."""
        bad_src = """
fn sb_bad_affine(y: u8) -> u64
    returns ((((y % 128) * 2) + (y / 64)) ^ y) below 256
    trace depends on nothing
{
    let r: u64 := ((y & 127) << 1) + (y >> 6)
    return r ^ y
}
"""
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "bad_aff.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(bad_src)
            for tgt in ("x86_64", "arm64"):
                with self.assertRaises((Exception, SystemExit)):
                    ode_audit.pack_verified(
                        p, None, os.path.join(d, f"bad_{tgt}.o"), os.path.join(d, f"bad_{tgt}.p"),
                        fn_name="sb_bad_affine", target=tgt, c_abi=True, verifier="both",
                    )


if __name__ == "__main__":
    unittest.main()
