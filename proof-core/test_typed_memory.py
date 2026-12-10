#!/usr/bin/env python3
"""Causal tests for Task 1: Typed Memory Regions (`N bytes` fixed byte runs vs. `N u32` 4-byte aligned word runs).

- `a: N bytes` is a true fixed-length byte run (byte-addressed `a[i]`, unaligned `.u32(off)`, `len(a) == N`),
  taking 1 register in the ABI and supporting byte-level specs identically to `n bytes`.
- `a: N u32` is an explicit fixed-length 32-bit word run (`4 * N` bytes, ALWAYS 4-byte aligned via automatic
  `align a 4`), mapped to word-mode `fixed`/`inout` runs with direct word specs (no `words(...)`/`bytes_of(...)`).
"""
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (os.path.join(ROOT, "lang"), os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)


def _pack_both(src, arch, fn=None):
    with tempfile.TemporaryDirectory(prefix="t1_tmem_") as td:
        p = os.path.join(td, "t1.ode")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src)
        out_o = os.path.join(td, "t1.o")
        out_p = os.path.join(td, "t1.proof")
        cmd = [
            sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"),
            "pack", p, "--target", arch, "--out", out_o, "--proof", out_p, "--verifier", "both",
        ]
        if fn:
            cmd += ["--fn", fn]
        return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)


def _check_ode(src, arch, fn=None):
    with tempfile.TemporaryDirectory(prefix="t1_tmem_chk_") as td:
        p = os.path.join(td, "t1.ode")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(src)
        cmd = [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"), "check", p, "--target", arch]
        if fn:
            cmd += ["--fn", fn]
        return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)


SRC_FIXED_BYTES = """\
def xor_bytes(a, b, n) {
    if n == 0 then []
    else xor_bytes(a, b, n - 1) ++ [a[n - 1] ^ b[n - 1]]
}

fn xor_fixed16(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = xor_bytes(a, b, 16)
{
    for i in 0..16
        writes out[.. i] = xor_bytes(a, b, i)
    {
        let x: u8 := a[i]
        let y: u8 := b[i]
        out[i] := x ^ y
    }
}

def unaligned_u32_at_1(a) {
    a[1] + 256 * a[2] + 65536 * a[3] + 16777216 * a[4]
}

fn load_unaligned_fixed16(a: 16 bytes) -> u32
    returns unaligned_u32_at_1(a)
{
    return a.u32(1)
}
"""

SRC_FIXED_BYTES_OOB = """\
fn bad_oob16(a: 16 bytes) -> u8
    returns a[0]
{
    return a[16]
}
"""

SRC_FIXED_U32 = """\
def add4(a, b) {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]]
}

fn add_words4(out: 4 u32, a: 4 u32, b: 4 u32)
    requires disjoint(out, a, b, 1)
    ensures out = add4(a, b)
{
    let va: u32x4 := a.u32x4(0)
    let vb: u32x4 := b.u32x4(0)
    out.u32x4(0) := va +% vb
}
"""

SRC_U32_ALIGNMENT_OK = """\
def id4(w) {
    [w[0], w[1], w[2], w[3]]
}

fn copy_words4(out: 4 u32, w: 4 u32)
    requires disjoint(out, w, 1)
    ensures out = id4(w)
{
    let v: u32x4 := w.u32x4(0)
    out.u32x4(0) := v
}

fn call_aligned_ok(out: 4 u32, raw: 32 bytes)
    requires disjoint(out, raw, 1)
    requires aligned(raw, 4)
    ensures out = id4(words(raw[0 .. 16]))
{
    copy_words4(out, raw)
}
"""

SRC_U32_ALIGNMENT_BAD = """\
def id4(w) {
    [w[0], w[1], w[2], w[3]]
}

fn copy_words4(out: 4 u32, w: 4 u32)
    requires disjoint(out, w, 1)
    ensures out = id4(w)
{
    let v: u32x4 := w.u32x4(0)
    out.u32x4(0) := v
}

fn call_unaligned_bad(out: 4 u32, raw: 32 bytes)
    requires disjoint(out, raw, 1)
    ensures out = id4(words(raw[0 .. 16]))
{
    copy_words4(out, raw)
}
"""

SRC_FIXED_TO_DYN_CALL = """\
fn first_dyn(p: n bytes, n: u64) -> u64
    requires n >= 1
    requires n <= 64
    returns p[0] below 256
    trace depends on n
{
    return p[0]
}

fn call_from_fixed16(a: 16 bytes) -> u64
    returns a[0] below 256
{
    return first_dyn(a, 16)
}

fn peek_fixed16(a: 16 bytes) -> u64
    returns a[15] below 256
{
    return a[15]
}

fn call_fixed16_from_dyn(p: n bytes, n: u64) -> u64
    requires n >= 16
    returns p[15] below 256
    trace depends on n
{
    return peek_fixed16(p)
}
"""

SRC_FIXED_TO_DYN_OOB = """\
fn first_dyn(p: n bytes, n: u64) -> u64
    requires n >= 1
    requires n <= 64
    returns p[0] below 256
    trace depends on n
{
    return p[0]
}

fn call_from_fixed16_oob(a: 16 bytes) -> u64
    returns a[0] below 256
{
    return first_dyn(a, 17)
}
"""


class TestTypedMemory(unittest.TestCase):
    def test_01_fixed_bytes_read_write_and_unaligned_dual_verified(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_FIXED_BYTES, arch)
            self.assertEqual(r.returncode, 0, f"fixed_bytes/{arch}:\n{r.stdout}\n{r.stderr}")

    def test_02_fixed_bytes_oob_refused(self):
        r = _check_ode(SRC_FIXED_BYTES_OOB, "x86_64")
        self.assertNotEqual(r.returncode, 0, f"expected OOB on `a: 16 bytes` to be refused:\n{r.stdout}\n{r.stderr}")

    def test_03_fixed_u32_words_dual_verified_and_auto_aligned(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_FIXED_U32, arch)
            self.assertEqual(r.returncode, 0, f"fixed_u32/{arch}:\n{r.stdout}\n{r.stderr}")

    def test_04_unaligned_bytes_passed_to_u32_callee_refused(self):
        for arch in ("x86_64", "arm64"):
            r_ok = _pack_both(SRC_U32_ALIGNMENT_OK, arch)
            self.assertEqual(r_ok.returncode, 0, f"aligned_ok/{arch}:\n{r_ok.stdout}\n{r_ok.stderr}")
            r_bad = _pack_both(SRC_U32_ALIGNMENT_BAD, arch)
            self.assertNotEqual(
                r_bad.returncode, 0,
                f"expected unaligned `raw: 32 bytes` passed to `w: 4 u32` to be refused ({arch}):\n{r_bad.stdout}\n{r_bad.stderr}",
            )
            combined = r_bad.stdout + r_bad.stderr
            self.assertIn("4-byte aligned", combined, f"expected 4-byte alignment refusal ({arch}), got:\n{combined}")

    def test_05_fixed_bytes_to_dynamic_bytes_call_ok_and_oob_refused(self):
        for arch in ("x86_64", "arm64"):
            r = _pack_both(SRC_FIXED_TO_DYN_CALL, arch)
            self.assertEqual(r.returncode, 0, f"fixed_to_dyn/{arch}:\n{r.stdout}\n{r.stderr}")
        r_bad = _check_ode(SRC_FIXED_TO_DYN_OOB, "x86_64", fn="call_from_fixed16_oob")
        self.assertNotEqual(
            r_bad.returncode, 0,
            f"expected passing `16 bytes` with len=17 to be refused:\n{r_bad.stdout}\n{r_bad.stderr}",
        )

    def test_06_independent_lean_and_rust_boundary_rejections(self):
        """Directly run `odeverify` (Lean 4) and `ode-verify2` (Rust) INDEPENDENTLY on tampered
        verifier-boundary fixtures so both verifiers are proven to reject without relying on
        the prover or translator."""
        sys.path.insert(0, os.path.join(ROOT, "proof-core"))
        sys.path.insert(0, os.path.join(ROOT, "lang"))
        import lean_verify, ode_audit, ode_canon, statement
        v2_cmd = ode_audit._find_verify2()
        lean_exe = lean_verify.EXE
        self.assertTrue(os.path.isfile(lean_exe), f"missing {lean_exe}")

        def _extract_stmt_and_raw_proof(src_text, td, tag):
            src_p = os.path.join(td, f"{tag}.ode")
            obj_p = os.path.join(td, f"{tag}.o")
            pf_p = os.path.join(td, f"{tag}.proof")
            with open(src_p, "w", encoding="utf-8") as f:
                f.write(src_text + "\n")
            r = subprocess.run(
                [sys.executable, os.path.join(ROOT, "lang", "ode_tool.py"), "pack", src_p, "--target", "x86_64", "--out", obj_p, "--proof", pf_p, "--verifier", "both"],
                cwd=ROOT, capture_output=True, text=True,
            )
            self.assertEqual(r.returncode, 0, f"pack {tag}:\n{r.stdout}\n{r.stderr}")
            with open(obj_p, "rb") as f:
                elf = ode_audit.parse_elf64(f.read())
            ocl_txt = elf["by_name"][".ode.ocl"][0]["body"].decode("utf-8")
            with open(pf_p, "r", encoding="utf-8") as f:
                order, helper_spec, raw_pf = ode_audit.split_proof_bundle(f.read())
            export_sym = [s["name"] for s in elf["symbols"] if s["name"].startswith("ode_")][0]
            full_spec = ode_canon.bind_symbol(ocl_txt, export_sym) + "\n" + helper_spec
            syms = order if order else [export_sym]
            lines = statement.statement(full_spec, [(obj_p, s) for s in syms])
            stmt_p = os.path.join(td, f"{tag}.statement")
            raw_pf_p = os.path.join(td, f"{tag}.raw.proof")
            with open(stmt_p, "w", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")
            with open(raw_pf_p, "w", encoding="utf-8") as f:
                f.write(raw_pf)
            return statement.table_of(lines), stmt_p, raw_pf_p, "\n".join(lines) + "\n"

        with tempfile.TemporaryDirectory(prefix="ode_tm_bound_") as td:
            # Tamper 1: shrink `arg a0 bytes 16` -> `arg a0 bytes 4` (code reads bytes 1..4 -> OOB!)
            tbl1, stmt1, pf1, txt1 = _extract_stmt_and_raw_proof(SRC_FIXED_BYTES, td, "fb")
            self.assertIn("arg a0 bytes 16", txt1)
            # Pristine passes BOTH verifiers independently
            self.assertEqual(subprocess.run([lean_exe, tbl1, stmt1, pf1], capture_output=True, text=True).returncode, 0)
            self.assertEqual(subprocess.run(v2_cmd + [tbl1, stmt1, pf1], capture_output=True, text=True).returncode, 0)
            bad1 = os.path.join(td, "bad_oob.statement")
            with open(bad1, "w", encoding="utf-8") as f:
                f.write(txt1.replace("arg a0 bytes 16", "arg a0 bytes 4", 1))
            r_lean1 = subprocess.run([lean_exe, tbl1, bad1, pf1], capture_output=True, text=True)
            self.assertNotEqual(r_lean1.returncode, 0, "Lean verifier failed to reject shrunk bytesConst!")
            r_rust1 = subprocess.run(v2_cmd + [tbl1, bad1, pf1], capture_output=True, text=True)
            self.assertNotEqual(r_rust1.returncode, 0, "Rust ode-verify2 failed to reject shrunk bytesConst!")

            # Tamper 2: drop `align a1 4` from SRC_U32_ALIGNMENT_OK -> BOTH verifiers MUST reject!
            tbl2, stmt2, pf2, txt2 = _extract_stmt_and_raw_proof(SRC_U32_ALIGNMENT_OK, td, "al")
            self.assertIn("align a1 4\n", txt2)
            self.assertEqual(subprocess.run([lean_exe, tbl2, stmt2, pf2], capture_output=True, text=True).returncode, 0)
            self.assertEqual(subprocess.run(v2_cmd + [tbl2, stmt2, pf2], capture_output=True, text=True).returncode, 0)
            bad2 = os.path.join(td, "bad_align.statement")
            with open(bad2, "w", encoding="utf-8") as f:
                f.write(txt2.replace("align a1 4\n", "", 1))
            r_lean2 = subprocess.run([lean_exe, tbl2, bad2, pf2], capture_output=True, text=True)
            self.assertNotEqual(r_lean2.returncode, 0, "Lean verifier failed to reject missing align 4!")
            r_rust2 = subprocess.run(v2_cmd + [tbl2, bad2, pf2], capture_output=True, text=True)
            self.assertNotEqual(r_rust2.returncode, 0, "Rust ode-verify2 failed to reject missing align 4!")
            self.assertIn("4-byte aligned", r_rust2.stdout + r_rust2.stderr)

    def test_07_canonical_ocl_roundtrip_preserves_align4(self):
        """Canonical `.ode.ocl` keeps `N u32` types and re-derives `align <arg> 4` deterministically."""
        import ode, ode_canon, ode_unified, statement
        spec_txt = ode_unified.extract_spec(ode_unified.parse_unified(SRC_FIXED_U32), target_key="x86_64")
        if isinstance(spec_txt, tuple):
            spec_txt = spec_txt[0]
        ocl_text = ode_canon.canonicalize(spec_txt, "add_words4")["canonical"]
        self.assertIn("4 u32", ocl_text)
        bound_spec = ode_canon.bind_symbol(ocl_text, "add_words4")
        c = ode.Spec(bound_spec).contracts["add_words4"]
        lines = statement.contract_lines(c, "add_words4")
        for arg in ("a0", "a1", "a2"):
            self.assertIn(f"align {arg} 4", lines, f"missing `align {arg} 4` after canonical round-trip:\n{lines}")

    def test_08_returns_binder_shadowing_allowed(self):
        """A local binder (`[a for a in 0 .. 4]` / `the least number a ...`) shadowing a `4 u32`
        arg name does not falsely trigger the buffer-dependent scalar return refusal."""
        import ode, statement
        spec_shadow = (
            "contract shadow_ret(a: 4 u32, x: number) {\n"
            "    requires x < 100\n"
            "    returns [a for a in 0 .. 4][2] + x\n"
            "    trace depends on x\n"
            "    stack 0\n"
            "}\n"
        )
        c_sh = ode.Spec(spec_shadow).contracts["shadow_ret"]
        lines = statement.contract_lines(c_sh, "shadow_ret")
        self.assertTrue(any(l.startswith("returns ") for l in lines), f"missing returns line:\n{lines}")
        # Free reference to `a` in `returns` MUST still be rejected!
        spec_free = (
            "contract free_ret(a: 4 u32, x: number) {\n"
            "    requires x < 100\n"
            "    returns a[0] + x\n"
            "    trace depends on x\n"
            "    stack 0\n"
            "}\n"
        )
        c_fr = ode.Spec(spec_free).contracts["free_ret"]
        with self.assertRaises(SystemExit):
            statement.contract_lines(c_fr, "free_ret")

    def test_09_inline_fn_u32_run_param(self):
        """`inline fn` accepts `N u32` typed-memory run parameters identically to `fn` contracts."""
        src = (
            "def add4(a, k) {\n"
            "    [a[0] + k[0], a[1] + k[1], a[2] + k[2], a[3] + k[3]]\n"
            "}\n\n"
            "inline fn add_with_k(out: 4 u32, a: 4 u32, k: 4 u32) {\n"
            "    let va: u32x4 := a.u32x4(0)\n"
            "    let vk: u32x4 := k.u32x4(0)\n"
            "    out.u32x4(0) := va +% vk\n"
            "}\n\n"
            "fn sum_with_k(out: 4 u32, a: 4 u32, k: 4 u32)\n"
            "    requires disjoint(out, a, k, 1)\n"
            "    ensures out = add4(a, k)\n"
            "    trace depends on nothing\n"
            "    stack 0\n"
            "{\n"
            "    add_with_k(out, a, k)\n"
            "}\n"
        )
        for target in ("x86_64", "arm64"):
            r = _pack_both(src, target, fn="sum_with_k")
            self.assertEqual(r.returncode, 0, f"pack --verifier both failed on {target}:\n{r.stdout}\n{r.stderr}")


if __name__ == "__main__":
    unittest.main()
