#!/usr/bin/env python3
"""Causal tests for 1-byte stores and loads on local stack `buf` (`frameB`, 7.4).

Tests:
1. Straight-line & `unroll` 1-byte store/load on `buf tmp[16]` (runtime input bytes
   and masked arithmetic), dual-verified (`both`: Lean `odeverify` + Rust `ode-verify2`)
   on both x86_64 and arm64, and executed natively on host silicon.
2. Same-offset overwrite (`tmp[3] := x; tmp[3] := y`) returns `y`, not stale `x`.
3. Cross-width overlap invalidation:
   (a) `tmp.u64(0) := x; tmp[2] := b; return tmp.u64(0)` is refused by the verifier.
   (b) `tmp[2] := b; tmp.u64(0) := x; return tmp[2]` is refused by the verifier.
   (c) `tmp[1] := b; tmp.u32(0) := w; return tmp[1]` is refused by the verifier.
4. Reading a stack byte not yet written (`tmp[5]`) is refused by the verifier.
5. `frameB` bytes above `sp` survive a helper `fn` call and remain exact.
"""
import ctypes
import os
import platform
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "core")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_hl
import odec
import prove

HOST_ARCH = "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "x86_64"


def _pack_both(src: str, fn_name: str, arch: str, td: str):
    p = os.path.join(td, f"{fn_name}.ode")
    with open(p, "w", encoding="utf-8") as f:
        f.write(src)
    obj = os.path.join(td, f"{fn_name}_{arch}.o")
    prf = os.path.join(td, f"{fn_name}_{arch}.proof")
    res = ode_audit.pack_verified(
        p, None, obj, prf, fn_name=fn_name, target=arch, c_abi=True, verifier="both"
    )
    return res, obj


def _assert_verifier_refused(tc, src: str, fn_name: str, arch: str, label: str):
    """Ensure HL compilation succeeds (not HLErr) and BOTH verifiers refuse the stale/empty read."""
    with tempfile.TemporaryDirectory(prefix="ode_fb_bad_") as td:
        p = os.path.join(td, f"{fn_name}.ode")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src)
        for v in ("odeverify", "verify2"):
            obj = os.path.join(td, f"{fn_name}_{arch}_{v}.o")
            prf = os.path.join(td, f"{fn_name}_{arch}_{v}.proof")
            with tc.assertRaises(BaseException, msg=f"{label} ({v}) on {arch} must be refused") as ctx:
                ode_audit.pack_verified(
                    p, None, obj, prf, fn_name=fn_name, target=arch, c_abi=True, verifier=v
                )
            msg = str(ctx.exception)
            tc.assertNotIsInstance(
                ctx.exception,
                ode_hl.HLErr,
                f"{label} ({v}) on {arch} failed at HL compile instead of verifier: {msg}",
            )
            tc.assertIn(
                "nothing was written",
                msg,
                f"{label} ({v}) on {arch} refused with unexpected message: {msg}",
            )


def _extract_arm64_relocated_text(obj_path: str, export_sym: str):
    """Extract `.text` bytes from an AArch64 ELF64 `.o` and patch internal JUMP26/CALL26 relocs."""
    with open(obj_path, "rb") as f:
        raw = f.read()
    e_shoff = struct.unpack_from("<Q", raw, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", raw, 58)
    shdrs = [struct.unpack_from("<IIQQQQIIQQ", raw, e_shoff + i * e_shentsize) for i in range(e_shnum)]
    shstr = raw[shdrs[e_shstrndx][4] : shdrs[e_shstrndx][4] + shdrs[e_shstrndx][5]]
    secs = {}
    for sh in shdrs:
        end = shstr.index(b"\x00", sh[0])
        nm = shstr[sh[0] : end].decode("ascii")
        secs[nm] = raw[sh[4] : sh[4] + sh[5]]
    text_bytes = bytearray(secs[".text"])
    symtab, strtab = secs[".symtab"], secs[".strtab"]
    sym_by_idx = {}
    entry_off = None
    for idx, off in enumerate(range(0, len(symtab), 24)):
        st_name, _info, _other, _shndx, st_val, _sz = struct.unpack_from("<IBBHQQ", symtab, off)
        end = strtab.index(b"\x00", st_name)
        nm = strtab[st_name:end].decode("ascii")
        sym_by_idx[idx] = st_val
        if nm == export_sym:
            entry_off = st_val
    assert entry_off is not None, f"symbol {export_sym} not found in {obj_path}"
    if ".rela.text" in secs:
        rela_data = secs[".rela.text"]
        for off in range(0, len(rela_data), 24):
            r_off, r_info, r_add = struct.unpack_from("<QQq", rela_data, off)
            r_type = r_info & 0xFFFFFFFF
            r_sym = r_info >> 32
            if r_type in (282, 283):  # R_AARCH64_JUMP26 / R_AARCH64_CALL26
                target = sym_by_idx[r_sym] + r_add
                rel = (target - r_off) >> 2
                insn = struct.unpack_from("<I", text_bytes, r_off)[0]
                insn = (insn & 0xFC000000) | (rel & 0x03FFFFFF)
                struct.pack_into("<I", text_bytes, r_off, insn)
    return bytes(text_bytes), entry_off


def _run_native_c_driver(obj_path: str, export_sym: str, c_body: str, td: str):
    """Execute `export_sym` natively on Linux x86-64 or macOS Apple Silicon (`MAP_JIT`)."""
    if sys.platform == "darwin" and HOST_ARCH == "arm64":
        code, entry_off = _extract_arm64_relocated_text(obj_path, export_sym)
        bin_path = os.path.join(td, "code.bin")
        with open(bin_path, "wb") as f:
            f.write(code)
        c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
static uint8_t *load_jit(const char *path, size_t n) {{
    uint8_t *tmp = (uint8_t *)malloc(n);
    FILE *fp = fopen(path, "rb");
    if (!tmp || !fp || fread(tmp, 1, n, fp) != n) exit(2);
    fclose(fp);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC,
                   MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (uint8_t *)p;
}}
#define GET_FN(ty) ((ty)(load_jit("{bin_path}", {len(code)}) + {entry_off}))
{c_body}
"""
        c_path = os.path.join(td, "drv.c")
        exe = os.path.join(td, "drv")
        with open(c_path, "w") as f:
            f.write(c_src)
        subprocess.run(["clang", "-O1", "-o", exe, c_path], check=True)
        r = subprocess.run([exe], check=True, capture_output=True, text=True)
        return r.stdout.strip()
    else:
        c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern void {export_sym}(void);
#define GET_FN(ty) ((ty)(void *)&{export_sym})
{c_body}
"""
        c_path = os.path.join(td, "drv.c")
        exe = os.path.join(td, "drv")
        with open(c_path, "w") as f:
            f.write(c_src)
        subprocess.run(["cc", "-O1", "-o", exe, c_path, obj_path], check=True)
        r = subprocess.run([exe], check=True, capture_output=True, text=True)
        return r.stdout.strip()


class TestByteStackBuf(unittest.TestCase):
    def test_1_stage_bytes_unroll_both_arches_and_native_exec(self):
        src = """\
def stage_xor(a, k) {
    [ (a[i] ^ (k & 255)) for i in 0..16 ]
}

fn stage16(out: 16 bytes, a: n bytes, n: u64, k: u64)
    requires n >= 16
    requires disjoint(out, a, 1)
    ensures out = stage_xor(a, k)
    trace depends on n
{
    buf tmp[16]
    let m: u64 := k & 255
    unroll i in 0..16 {
        let b: u64 := a[i] ^ m
        tmp[i] := b
    }
    unroll i in 0..16 {
        let v: u64 := tmp[i]
        out[i] := v
    }
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_fb_stage_") as td:
            host_obj, host_sym = None, None
            for arch in ("x86_64", "arm64"):
                res, obj = _pack_both(src, "stage16", arch, td)
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                if arch == HOST_ARCH:
                    host_obj, host_sym = obj, res["symbol"]
            c_body = """
typedef void (*fn_t)(uint8_t *, const uint8_t *, uint64_t, uint64_t);
int main(void) {
    fn_t f = GET_FN(fn_t);
    uint8_t inp[16], out[16];
    for (int i = 0; i < 16; i++) inp[i] = (uint8_t)((i * 17 + 5) & 255);
    f(out, inp, 16, 0x5A);
    for (int i = 0; i < 16; i++) {
        if (out[i] != (uint8_t)(inp[i] ^ 0x5A)) return 1;
    }
    printf("STAGE_OK\\n");
    return 0;
}
"""
            self.assertEqual(_run_native_c_driver(host_obj, host_sym, c_body, td), "STAGE_OK")

    def test_2_overwrite_same_byte_slot_returns_latest(self):
        src = """\
fn overwrite_byte(x: u64, y: u64) -> u64
    requires x < 256
    requires y < 256
    returns y
    trace depends on nothing
{
    buf tmp[16]
    tmp[3] := x
    tmp[3] := y
    let r: u64 := tmp[3]
    return r
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_fb_ovw_") as td:
            host_obj, host_sym = None, None
            for arch in ("x86_64", "arm64"):
                res, obj = _pack_both(src, "overwrite_byte", arch, td)
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                if arch == HOST_ARCH:
                    host_obj, host_sym = obj, res["symbol"]
            c_body = """
typedef uint64_t (*fn_t)(uint64_t, uint64_t);
int main(void) {
    fn_t f = GET_FN(fn_t);
    uint64_t got = f(11, 223);
    printf("%llu\\n", (unsigned long long)got);
    return got == 223 ? 0 : 1;
}
"""
            self.assertEqual(_run_native_c_driver(host_obj, host_sym, c_body, td), "223")

    def test_3_mixed_width_overlap_invalidation_refused(self):
        # Use values that agree concretely (`0` overwriting `0`) so concrete prefiltering
        # cannot catch them and BOTH symbolic verifiers must enforce overlap invalidation.
        src_a = """\
fn stale_u64(x: u64, b: u64) -> u64
    requires x == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp.u64(0) := x
    tmp[2] := b
    let r: u64 := tmp.u64(0)
    return r
}
"""
        src_b = """\
fn stale_u8_after_u64(x: u64, b: u64) -> u64
    requires x == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp[2] := b
    tmp.u64(0) := x
    let r: u64 := tmp[2]
    return r
}
"""
        src_c = """\
fn stale_u8_after_u32(w: u64, b: u64) -> u64
    requires w == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp[1] := b
    tmp.u32(0) := w
    let r: u64 := tmp[1]
    return r
}
"""
        for label, fn_name, src in (
            ("u64_then_u8", "stale_u64", src_a),
            ("u8_then_u64", "stale_u8_after_u64", src_b),
            ("u8_then_u32", "stale_u8_after_u32", src_c),
        ):
            for arch in ("x86_64", "arm64"):
                _assert_verifier_refused(self, src, fn_name, arch, label)

    def test_4_empty_stack_byte_read_refused(self):
        # Read a stack byte not yet written (`tmp[5]`) and discard it (`r ^ r == 0`) so
        # concrete execution always returns 0; the symbolic verifier MUST still refuse reading
        # a stack slot with no prior write.
        src = """\
fn read_empty(b: u64) -> u64
    requires b < 256
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp[0] := b
    let r: u64 := tmp[5]
    let z: u64 := r ^ r
    return z
}
"""
        for arch in ("x86_64", "arm64"):
            _assert_verifier_refused(self, src, "read_empty", arch, "unwritten_byte")

    def test_5_frameB_survives_helper_call(self):
        src = """\
fn add1(x: u64) -> u64
    requires x < 200
    returns x + 1
    trace depends on nothing
{
    let r: u64 := x + 1
    return r
}

fn keep_across_call(a: u64, b: u64) -> u64
    requires a < 100
    requires b < 100
    returns a + b + 1
    trace depends on nothing
{
    buf tmp[16]
    tmp[0] := a
    let t: u64 := add1(b)
    let saved: u64 := tmp[0]
    let r: u64 := saved + t
    return r
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_fb_call_") as td:
            host_obj, host_sym = None, None
            for arch in ("x86_64", "arm64"):
                res, obj = _pack_both(src, "keep_across_call", arch, td)
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                if arch == HOST_ARCH:
                    host_obj, host_sym = obj, res["symbol"]
            c_body = """
typedef uint64_t (*fn_t)(uint64_t, uint64_t);
int main(void) {
    fn_t f = GET_FN(fn_t);
    uint64_t got = f(37, 42);
    printf("%llu\\n", (unsigned long long)got);
    return got == 80 ? 0 : 1;
}
"""
            self.assertEqual(_run_native_c_driver(host_obj, host_sym, c_body, td), "80")

    def test_6_verify2_directly_refuses_overlap_and_empty(self):
        """Invoke Rust `ode-verify2` directly on compiled bad ELFs paired with a valid
        prefix `.proof` so `ode-verify2` itself executes the overlap/empty check (rather
        than stopping earlier in `odeprove`)."""
        v2_bin = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")
        self.assertTrue(os.path.exists(v2_bin), f"missing {v2_bin}")
        cases = [
            (
                "u64_then_u8",
                """\
fn probe(x: u64, b: u64) -> u64
    requires x == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp.u64(0) := x
    tmp[2] := b
    return 0
}
""",
                """\
fn probe(x: u64, b: u64) -> u64
    requires x == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp.u64(0) := x
    tmp[2] := b
    let r: u64 := tmp.u64(0)
    return r
}
""",
            ),
            (
                "u8_then_u64",
                """\
fn probe(x: u64, b: u64) -> u64
    requires x == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp[2] := b
    tmp.u64(0) := x
    return 0
}
""",
                """\
fn probe(x: u64, b: u64) -> u64
    requires x == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp[2] := b
    tmp.u64(0) := x
    let r: u64 := tmp[2]
    return r
}
""",
            ),
            (
                "u8_then_u32",
                """\
fn probe(w: u64, b: u64) -> u64
    requires w == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp[1] := b
    tmp.u32(0) := w
    return 0
}
""",
                """\
fn probe(w: u64, b: u64) -> u64
    requires w == 0
    requires b == 0
    returns 0
    trace depends on nothing
{
    buf tmp[16]
    tmp[1] := b
    tmp.u32(0) := w
    let r: u64 := tmp[1]
    return r
}
""",
            ),
        ]
        with tempfile.TemporaryDirectory(prefix="ode_fb_v2_") as td:
            for label, ok_src, bad_src in cases:
                for arch in ("x86_64", "arm64"):
                    ok_p = os.path.join(td, f"{label}_{arch}_ok.ode")
                    bad_p = os.path.join(td, f"{label}_{arch}_bad.ode")
                    with open(ok_p, "w", encoding="utf-8") as f:
                        f.write(ok_src)
                    with open(bad_p, "w", encoding="utf-8") as f:
                        f.write(bad_src)
                    ok_obj = os.path.join(td, f"{label}_{arch}_ok.o")
                    ok_prf = os.path.join(td, f"{label}_{arch}_ok.proof")
                    res = ode_audit.pack_verified(
                        ok_p, None, ok_obj, ok_prf, fn_name="probe", target=arch, c_abi=True, verifier="both"
                    )
                    self.assertEqual(res["verdict"], "shown", f"{label} {arch}")
                    with open(ok_obj, "rb") as f:
                        ok_secs = ode_audit.parse_elf64(f.read())["sections"]
                    ocl_bytes = next(s["body"] for s in ok_secs if s["name"] == ".ode.ocl")
                    inf = odec.compile_info(bad_p, "probe", target=arch)
                    bad_elf = ode_audit.merge_elf_objects(
                        [inf["elf"]],
                        "x86-64" if arch == "x86_64" else "arm64",
                        {inf["symbol"]: res["symbol"]},
                        res["symbol"],
                        embedded_ocl_bytes=ocl_bytes,
                    )
                    bad_obj = os.path.join(td, f"{label}_{arch}_bad.o")
                    with open(bad_obj, "wb") as f:
                        f.write(bad_elf)
                    # Run Rust `ode-verify2` directly on `(bad_obj, ok_prf)` — MUST refuse!
                    aud = ode_audit.audit_binary(bad_obj, ok_prf, verifier="verify2")
                    err_txt = " | ".join(aud.get("errors") or [])
                    self.assertNotEqual(
                        aud["verdict"], "shown",
                        f"ode-verify2 WRONGLY accepted {label} on {arch}!\n{aud}",
                    )
                    self.assertIn(
                        "nothing was written",
                        err_txt,
                        f"ode-verify2 unexpected msg for {label} on {arch}: {err_txt}",
                    )


if __name__ == "__main__":
    unittest.main()
