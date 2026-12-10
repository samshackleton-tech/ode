#!/usr/bin/env python3
"""Tests for processor feature requirements (`needs`) in both tables, statement, verifiers, and compiler.

Verifies every requirement of the `needs` design:
  1. Table declarations (`+ word [: parent]`) and per-way `needs=WORD` annotations, with row counts
     locked (115 x86-64, 73 AArch64).
  2. Independent assembler oracle (GNU `as` on x86-64, `llvm-mc` on AArch64): every single way of
     both tables is accepted with its declared feature and refused without it.
  3. End-to-end `pack_verified(..., verifier="both")` for every positive and negative case on both
     x86-64 (`vpblendd`/AVX2, `sha256msg1`/SHA, `vprord`/AVX-512, `pshufb`/SSE4.1, `vpaddd`/AVX,
     unknown `needs quantum`) and AArch64 (`sha256su0`/SHA2, unknown `needs quantum`, wrong `needs sha`),
     plus actionable coder diagnostics naming the line, instruction, missing word, and contract.
  4. One rule for calls and instructions: transitive hardware order (`avx512 > avx2 > avx > sse41`,
     `sha`/`sha2` standalone) and path-conditional `needs W if arg == k`.
  5. Direct adversarial statement tampering checked differentially against BOTH `odeverify` and
     `ode-verify2`: dropped/wrong/bogus instruction `needs=` words and unknown contract `needs` words.
  6. High-level compiler (`ode_unified.py`) infers `needs` from actual assembled ways (AVX2 for
     `blend32`, AVX-512 for `vprord`, SHA2 for arm64 `sha256su0`, without adding redundant words).
  7. `sha256_4way` task uses `needs sha` (x86-64) and `needs sha2` (arm64) and matches its expected
     contract identifiers on both targets.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _d in (
    HERE,
    os.path.join(ROOT, "core"),
    os.path.join(ROOT, "arm64"),
    os.path.join(ROOT, "kcheck"),
    os.path.join(ROOT, "lang"),
):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import built
import decode as x86_decode
import encode as x86_encode
import ode_audit
import ode_tool
import ode_unified
import statement
import table
import word as arm64_word

X86_TAB = os.path.join(ROOT, "core", "x86.tab")
ARM_TAB = os.path.join(ROOT, "arm64", "arm64.tab")
ODEVERIFY = os.path.join(HERE, ".lake", "build", "bin", "odeverify")


def _have_verifiers():
    if not os.path.exists(ODEVERIFY):
        return False
    try:
        ode_audit._find_verify2()
        return True
    except FileNotFoundError:
        return False


def _run_both_verifiers(tab_path, stmt_text, proof_text):
    """Run BOTH `odeverify` and `ode-verify2` on raw statement + proof text.
    Returns `(lean_ok, lean_out, v2_ok, v2_out)`."""
    try:
        v2_cmd = ode_audit._find_verify2()
    except FileNotFoundError:
        v2_cmd = None
    if not os.path.exists(ODEVERIFY) or v2_cmd is None:
        raise unittest.SkipTest("both odeverify and ode-verify2 must be built")
    with tempfile.TemporaryDirectory(prefix="odeneeds-") as td:
        st_p = os.path.join(td, "s.statement")
        pf_p = os.path.join(td, "s.proof")
        with open(st_p, "w", encoding="utf-8") as f:
            f.write(stmt_text)
        with open(pf_p, "w", encoding="utf-8") as f:
            f.write(proof_text)
        p1 = subprocess.run([ODEVERIFY, tab_path, st_p, pf_p], capture_output=True, text=True)
        p2 = subprocess.run(v2_cmd + [tab_path, st_p, pf_p], capture_output=True, text=True)
        out1 = (p1.stdout + p1.stderr).strip()
        out2 = (p2.stdout + p2.stderr).strip()
        ok1 = p1.returncode == 0 and out1.startswith("shown")
        ok2 = p2.returncode == 0 and out2.startswith("shown")
        return ok1, out1, ok2, out2


def _pack_source(src, target, fn_name="f", stores=()):
    """Run `ode_audit.pack_verified(..., verifier="both")` on `src`.
    Returns `(ok, res_or_exc, diag_text)`."""
    with tempfile.TemporaryDirectory(prefix="odeneeds-pack-") as td:
        src_p = os.path.join(td, "src.ode")
        out_o = os.path.join(td, "out.o")
        out_p = os.path.join(td, "out.proof")
        with open(src_p, "w", encoding="utf-8") as f:
            f.write(src)
        try:
            res = ode_audit.pack_verified(
                src_p, None, out_o, out_p, fn_name=fn_name, target=target,
                c_abi=True, stores=stores, verifier="both",
            )
            return True, res, ""
        except ode_audit.PackProofError as exc:
            info = exc.info
            diag, _ = ode_tool.format_source_diagnostic(
                {exc.fn_sym: info} if (exc.fn_sym and info) else {},
                exc.pc, exc.fn_sym, exc.reason, target=target,
                contract=exc.contract, spec_text=exc.spec_text,
            )
            return False, exc, diag
        except Exception as exc:
            return False, exc, str(exc)


def _sample_x86_bind(w):
    if w.literal is not None:
        return {}
    bind = dict(w.fixed)
    for fname, hs in w.fields.items():
        phs = [h for h in hs if isinstance(h, str)]
        if not phs:
            continue
        val = None
        for h in hs:
            if isinstance(h, int):
                val = h
                break
            if h in bind:
                val = bind[h]
                break
        if val is None:
            h0 = phs[0]
            if h0 in table.REGISTERS:
                val = 3 if h0 == "P" else 1 if fname == "index" else 0
            elif h0 in table.VECTORS:
                val = 1 if fname == "reg" else 2 if fname == "vvvv" else 3
            elif h0 in table.MASKS:
                val = 1
            elif fname == "disp":
                val = 0
            elif fname == "rel":
                val = 0x20
            elif fname == "imm":
                if w.below is not None:
                    val = 0
                elif w.imm == "cb":
                    val = 5
                else:
                    val = 8
            else:
                val = 0
        for h in phs:
            bind[h] = val
    for ph in re.findall(r"[^\s()]+", w.row.row):
        k = ph.lstrip(".")
        if k not in bind:
            bind[k] = 0
    if w.late:
        bind["field"] = b"\x00\x00\x00\x00"
    return bind


def _sample_arm64_bind(w):
    bind = {}
    for ph in re.findall(r"[^\s()]+", w.row.row):
        k = ph.lstrip(".")
        if k in bind:
            continue
        if ph.startswith(".") and k in table.REGISTERS:
            bind[k] = "x0" if k == "D" else "x1" if k == "S" else "x2" if k == "B" else "x3"
        elif k in table.VECTORS:
            bind[k] = "XYZ".index(k)
        elif k in table.NUMBERS:
            if k in w.rules:
                _field, how, mult = w.rules[k][0]
                if how == "times":
                    bind[k] = mult
                elif how == "from":
                    bind[k] = mult - 1
                elif how == "pc":
                    bind[k] = 4
            else:
                bind[k] = 1
    return bind


class TestTableFeaturesAndOracle(unittest.TestCase):
    """Table feature declarations, locked row counts, and independent assembler oracles."""

    def test_01_table_feature_order_and_locked_row_counts(self):
        x86_rows = table.read(X86_TAB)
        arm_rows = table.read(ARM_TAB)
        self.assertEqual(len(x86_rows), 118)
        self.assertEqual(len(arm_rows), 76)

        xf = table.features(X86_TAB)
        self.assertEqual(set(xf.keys()), {"sse41", "avx", "avx2", "avx512", "sha"})
        self.assertEqual(xf["sse41"], frozenset({"sse41"}))
        self.assertEqual(xf["avx"], frozenset({"avx", "sse41"}))
        self.assertEqual(xf["avx2"], frozenset({"avx2", "avx", "sse41"}))
        self.assertEqual(xf["avx512"], frozenset({"avx512", "avx2", "avx", "sse41"}))
        self.assertEqual(xf["sha"], frozenset({"sha"}))
        self.assertTrue(table.covers(xf, {"avx512"}, "avx2"))
        self.assertTrue(table.covers(xf, {"avx2"}, "avx"))
        self.assertFalse(table.covers(xf, {"avx"}, "avx2"))
        self.assertFalse(table.covers(xf, {"avx512"}, "sha"))

        af = table.features(ARM_TAB)
        self.assertEqual(set(af.keys()), {"sha2", "sha3"})
        self.assertEqual(af["sha2"], frozenset({"sha2"}))
        self.assertEqual(af["sha3"], frozenset({"sha3"}))

        xways = x86_encode.ways(x86_rows)
        counts = {}
        for w in xways:
            counts[w.need] = counts.get(w.need, 0) + 1
        self.assertEqual(len(xways), 182)
        self.assertEqual(counts, {None: 125, "sse41": 2, "avx": 25, "avx2": 1, "avx512": 26, "sha": 3})

        aways = arm64_word.ways(arm_rows)
        acounts = {}
        for w in aways:
            acounts[w.need] = acounts.get(w.need, 0) + 1
        self.assertEqual(len(aways), 76)
        self.assertEqual(acounts, {None: 71, "sha2": 4, "sha3": 1})

    @unittest.skipUnless(shutil.which("as") and shutil.which("objdump"), "GNU as/objdump not installed")
    def test_02_x86_independent_gnu_as_oracle(self):
        # Verify GNU as supports `--64 -march=generic64+avx2` (skip macOS Apple clang-as wrapper).
        probe = subprocess.run(["as", "--version"], capture_output=True, text=True)
        if "GNU assembler" not in (probe.stdout + probe.stderr):
            self.skipTest("GNU assembler not installed")

        march_ok = {
            None: "generic64",
            "sse41": "generic64+sse4.1",
            "avx": "generic64+avx",
            "avx2": "generic64+avx2",
            "avx512": "generic64+avx512f+avx512vl",
            "sha": "generic64+sha",
        }
        march_without = {
            "sse41": "generic64",
            "avx": "generic64+sse4.1",
            "avx2": "generic64+avx",
            "avx512": "generic64+avx2",
            "sha": "generic64+avx512f+avx512vl",
        }

        def dis_x86(raw):
            with tempfile.NamedTemporaryFile(suffix=".bin") as f:
                f.write(raw)
                f.flush()
                p = subprocess.run(
                    ["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", f.name],
                    capture_output=True, text=True, check=True,
                )
            for ln in p.stdout.splitlines():
                if re.match(r"^\s*0:", ln):
                    parts = ln.split("\t")
                    if len(parts) >= 3:
                        return parts[2].split("#")[0].strip()
            raise AssertionError(f"objdump could not disassemble {raw.hex()}")

        def try_as(march, insn):
            ins = re.sub(r"\b0x[0-9a-fA-F]+\b", "1f", insn) if insn.split()[0].startswith(("j", "call")) else insn
            ins = re.sub(r"^(?:data16\s+)+", "", ins)
            src = f".intel_syntax noprefix\n{ins}\n1:\n"
            p = subprocess.run(["as", "--64", f"-march={march}", "-o", "/dev/null", "-"], input=src, text=True, capture_output=True)
            return p.returncode == 0, p.stderr.strip()

        xways = x86_encode.ways(table.read(X86_TAB))
        for w in xways:
            raw = x86_encode.encode(w, _sample_x86_bind(w), 0)
            if raw == b"\xf3\x0f\x1e\xfa":
                # `endbr64` is in the x86-64 NOP-hint space (`F3 0F 1E FA`), running as a NOP on every CPU.
                continue
            ins = dis_x86(raw)
            ok, err = try_as(march_ok[w.need], ins)
            self.assertTrue(ok, f"{w.row.name} ({w.need}): GNU as -march={march_ok[w.need]} refused `{ins}`: {err}")
            if w.need is not None:
                ok_no, _ = try_as(march_without[w.need], ins)
                self.assertFalse(
                    ok_no,
                    f"{w.row.name} ({w.need}): GNU as -march={march_without[w.need]} unexpectedly accepted `{ins}`",
                )

    @unittest.skipUnless(shutil.which("llvm-mc"), "llvm-mc not installed")
    def test_03_arm64_independent_llvm_mc_oracle(self):
        aways = arm64_word.ways(table.read(ARM_TAB))
        for w in aways:
            raw = arm64_word.encode(w, _sample_arm64_bind(w))
            hex_in = " ".join(f"0x{x:02x}" for x in raw)
            p_dis = subprocess.run(
                ["llvm-mc", "-disassemble", "-triple=aarch64", "-mattr=+sha2,+sha3"],
                input=hex_in + "\n", text=True, capture_output=True, check=True,
            )
            ins = [ln.strip() for ln in p_dis.stdout.splitlines() if ln.strip() and not ln.strip().startswith(".")][0]
            p_plus = subprocess.run(
                ["llvm-mc", "-triple=aarch64", "-mattr=+sha2,+sha3", "-show-encoding"],
                input=ins + "\n", text=True, capture_output=True,
            )
            self.assertEqual(p_plus.returncode, 0, f"{w.row.name}: +sha2,+sha3 refused `{ins}`: {p_plus.stderr}")
            minus_attr = f"-{w.need}" if w.need is not None else "-sha2,-sha3"
            p_minus = subprocess.run(
                ["llvm-mc", "-triple=aarch64", f"-mattr={minus_attr}", "-show-encoding"],
                input=ins + "\n", text=True, capture_output=True,
            )
            if w.need is None:
                self.assertEqual(p_minus.returncode, 0, f"{w.row.name}: {minus_attr} refused `{ins}`: {p_minus.stderr}")
            else:
                self.assertNotEqual(p_minus.returncode, 0, f"{w.row.name}: {minus_attr} unexpectedly accepted `{ins}`")


class TestNeedsEndToEnd(unittest.TestCase):
    """End-to-end verification of all §2 cases, calls, `needs if`, HL inference, and diagnostics."""

    @classmethod
    def setUpClass(cls):
        built.built("odeverify")
        built.built("odeprove")
        if not _have_verifiers():
            raise unittest.SkipTest("odeverify and ode-verify2 required")

    def _x86_vec_src(self, needs_clause, body_lines):
        hdr = f"for x86_64 {needs_clause} {{" if needs_clause else "for x86_64 {"
        body = "\n".join("        " + ln for ln in body_lines)
        return f"""\
fn f(a: 16 bytes) -> u64
    returns 7
    trace depends on nothing
    stack 0
{{
    {hdr}
{body}
        mov rax, 7
        ret
    }}
}}
"""

    def _arm_vec_src(self, needs_clause, body_lines):
        hdr = f"for arm64 {needs_clause} {{" if needs_clause else "for arm64 {"
        body = "\n".join("        " + ln for ln in body_lines)
        return f"""\
fn f(a: 16 bytes) -> u64
    returns 7
    trace depends on nothing
    stack 0
{{
    {hdr}
{body}
        mov x0, 7
        ret
    }}
}}
"""

    def test_04_x86_section2_cases_and_diagnostic(self):
        vpblendd = ["vmovdqu xmm2, [rdi]", "vmovdqu xmm3, [rdi]", "vpblendd xmm1, xmm2, xmm3, 5"]
        sha_sse = ["movups xmm2, [rdi]", "movups xmm3, [rdi]", "sha256msg1 xmm2, xmm3"]
        sha_avx = ["vmovdqu xmm2, [rdi]", "vmovdqu xmm3, [rdi]", "sha256msg1 xmm2, xmm3"]
        vprord = ["vmovdqu xmm2, [rdi]", "vprord xmm1, xmm2, 7"]

        # vpblendd (AVX2): refused under `needs avx` and under nothing; shown under `needs avx2` and `needs avx512`.
        ok, _, diag = _pack_source(self._x86_vec_src("needs avx", vpblendd), "x86_64")
        self.assertFalse(ok, "vpblendd under `needs avx` MUST be refused")
        self.assertIn("vpblendd xmm1, xmm2, xmm3, 5", diag)
        self.assertIn("avx2", diag)
        self.assertIn("needs avx2", diag)
        self.assertIn("line 9:", diag)

        ok, _, _ = _pack_source(self._x86_vec_src("", vpblendd), "x86_64")
        self.assertFalse(ok, "vpblendd under no needs MUST be refused")

        ok, res, diag = _pack_source(self._x86_vec_src("needs avx2", vpblendd), "x86_64")
        self.assertTrue(ok, diag)
        self.assertEqual(res["verdict"], "shown")

        ok, res, diag = _pack_source(self._x86_vec_src("needs avx512", vpblendd), "x86_64")
        self.assertTrue(ok, diag)
        self.assertEqual(res["verdict"], "shown")

        # sha256msg1 (SHA): refused under `needs sse41` and `needs avx512`; shown under `needs sha` (SSE2 loads) and `needs avx needs sha`.
        ok, _, diag = _pack_source(self._x86_vec_src("needs sse41", sha_sse), "x86_64")
        self.assertFalse(ok, "sha256msg1 under `needs sse41` MUST be refused")
        self.assertIn("sha", diag)

        ok, _, _ = _pack_source(self._x86_vec_src("needs avx512", sha_avx), "x86_64")
        self.assertFalse(ok, "sha256msg1 under `needs avx512` (without `needs sha`) MUST be refused")

        ok, res, diag = _pack_source(self._x86_vec_src("needs sha", sha_sse), "x86_64")
        self.assertTrue(ok, diag)

        ok, res, diag = _pack_source(self._x86_vec_src("needs avx needs sha", sha_avx), "x86_64")
        self.assertTrue(ok, diag)

        # vprord (AVX-512): refused under `needs avx2`, shown under `needs avx512`.
        ok, _, _ = _pack_source(self._x86_vec_src("needs avx2", vprord), "x86_64")
        self.assertFalse(ok, "vprord under `needs avx2` MUST be refused")

        ok, res, diag = _pack_source(self._x86_vec_src("needs avx512", vprord), "x86_64")
        self.assertTrue(ok, diag)

        # Unknown feature word `needs quantum`: MUST be refused.
        ok, _, diag = _pack_source(self._x86_vec_src("needs quantum", []), "x86_64")
        self.assertFalse(ok, "`needs quantum` MUST be refused")
        self.assertIn("quantum", diag)

    def test_05_arm64_section2_cases(self):
        sha_arm = ["ldr q1, [x0, 0]", "ldr q2, [x0, 0]", "sha256su0 v1.4s, v2.4s"]

        ok, _, diag = _pack_source(self._arm_vec_src("", sha_arm), "arm64")
        self.assertFalse(ok, "arm64 sha256su0 without `needs sha2` MUST be refused")
        self.assertIn("sha2", diag)

        ok, res, diag = _pack_source(self._arm_vec_src("needs sha2", sha_arm), "arm64")
        self.assertTrue(ok, diag)
        self.assertEqual(res["verdict"], "shown")

        ok, _, diag = _pack_source(self._arm_vec_src("needs quantum", []), "arm64")
        self.assertFalse(ok, "arm64 `needs quantum` MUST be refused")
        self.assertIn("quantum", diag)

        ok, _, diag = _pack_source(self._arm_vec_src("needs sha", sha_arm), "arm64")
        self.assertFalse(ok, "arm64 `needs sha` (x86 word) MUST be refused")

    def test_06_transitive_calls_and_conditional_needs_if(self):
        # Caller with `needs avx512` calls helper with `needs avx` -> SHOWN!
        src_call_ok = """\
fn helper(x: u64) -> u64
    returns 7
    trace depends on nothing
    stack 0
{
    for x86_64 needs avx {
        vmovq xmm1, rdi
        mov rax, 7
        ret
    }
}

fn caller(x: u64) -> u64
    returns 7
    trace depends on nothing
    stack 8
{
    for x86_64 needs avx512 {
        call helper
        ret
    }
}
"""
        ok, res, diag = _pack_source(src_call_ok, "x86_64", fn_name="caller")
        self.assertTrue(ok, diag)
        self.assertEqual(res["verdict"], "shown")

        # Caller with `needs avx` calls helper with `needs avx2` -> REFUSED!
        src_call_avx2_bad = """\
fn helper(x: u64) -> u64
    returns 7
    trace depends on nothing
    stack 0
{
    for x86_64 needs avx2 {
        vmovq xmm1, rdi
        vpblendd xmm2, xmm1, xmm1, 5
        mov rax, 7
        ret
    }
}

fn caller(x: u64) -> u64
    returns 7
    trace depends on nothing
    stack 8
{
    for x86_64 needs avx {
        call helper
        ret
    }
}
"""
        ok, _, _ = _pack_source(src_call_avx2_bad, "x86_64", fn_name="caller")
        self.assertFalse(ok, "avx caller calling avx2 callee MUST be refused")

        # Caller with `needs avx512` calls helper with `needs sha` -> REFUSED!
        src_call_sha_bad = """\
fn helper(x: u64) -> u64
    returns 7
    trace depends on nothing
    stack 0
{
    for x86_64 needs sha {
        movq xmm1, rdi
        sha256msg1 xmm1, xmm1
        mov rax, 7
        ret
    }
}

fn caller(x: u64) -> u64
    returns 7
    trace depends on nothing
    stack 8
{
    for x86_64 needs avx512 {
        call helper
        ret
    }
}
"""
        ok, _, _ = _pack_source(src_call_sha_bad, "x86_64", fn_name="caller")
        self.assertFalse(ok, "avx512 caller calling sha callee MUST be refused")

        # Conditional `needs avx512 if plat == 5`: guarded `vpblendd` (covered by avx512!) passes;
        # `vpblendd` without a guard is refused.
        src_if_ok = """\
fn f(x: u64, plat: u64) -> u64
    returns 7
    trace depends on plat
    stack 0
{
    for x86_64 needs avx512 if plat == 5 {
        cmp rsi, 5
        jne @skip
        vmovq xmm2, rdi
        vpblendd xmm1, xmm2, xmm2, 5
    @skip:
        mov rax, 7
        ret
    }
}
"""
        ok, res, diag = _pack_source(src_if_ok, "x86_64")
        self.assertTrue(ok, diag)

        src_if_bad = """\
fn f(x: u64, plat: u64) -> u64
    returns 7
    trace depends on plat
    stack 0
{
    for x86_64 needs avx512 if plat == 5 {
        vmovq xmm2, rdi
        vpblendd xmm1, xmm2, xmm2, 5
        mov rax, 7
        ret
    }
}
"""
        ok, _, _ = _pack_source(src_if_bad, "x86_64")
        self.assertFalse(ok, "vpblendd without guard under `needs avx512 if plat == 5` MUST be refused")

    def test_07_direct_verifier_tampering_and_differential_parity(self):
        """Both `odeverify` and `ode-verify2` independently refuse tampered/missing/bogus features
        and agree on every positive and negative case."""
        cases = [
            # (label, tab, stmt, proof, expect_ok)
            (
                "x86 vpblendd with needs=avx2 and contract needs avx2",
                X86_TAB,
                "fn f\narg a fixed 16\nreturns (num 7)\nneeds avx2\nstack 0\n"
                "i 0 4 needs=avx .xloadu 2 .rdi 0x0\n"
                "i 4 8 needs=avx .xloadu 3 .rdi 0x0\n"
                "i 8 14 needs=avx2 .xpblendd 1 2 3 5\n"
                "i 14 21 .mov 64 (.reg .rax) (.imm 0x7)\n"
                "i 21 22 .ret\n",
                "for f\n",
                True,
            ),
            (
                "x86 vpblendd with needs=avx2 and contract needs avx (REFUSE)",
                X86_TAB,
                "fn f\narg a fixed 16\nreturns (num 7)\nneeds avx\nstack 0\n"
                "i 0 4 needs=avx .xloadu 2 .rdi 0x0\n"
                "i 4 8 needs=avx .xloadu 3 .rdi 0x0\n"
                "i 8 14 needs=avx2 .xpblendd 1 2 3 5\n"
                "i 14 21 .mov 64 (.reg .rax) (.imm 0x7)\n"
                "i 21 22 .ret\n",
                "for f\n",
                False,
            ),
            (
                "x86 statement drops needs=avx2 on vpblendd (REFUSE)",
                X86_TAB,
                "fn f\narg a fixed 16\nreturns (num 7)\nneeds avx2\nstack 0\n"
                "i 0 4 .xloadu 2 .rdi 0x0\n"
                "i 4 8 .xloadu 3 .rdi 0x0\n"
                "i 8 14 .xpblendd 1 2 3 5\n"
                "i 14 21 .mov 64 (.reg .rax) (.imm 0x7)\n"
                "i 21 22 .ret\n",
                "for f\n",
                False,
            ),
            (
                "x86 statement fakes needs=sse41 on sha256msg1 (REFUSE)",
                X86_TAB,
                "fn f\narg a fixed 16\nreturns (num 7)\nneeds sse41\nstack 0\n"
                "i 0 4 .xloadu 2 .rdi 0x0\n"
                "i 4 8 .xloadu 3 .rdi 0x0\n"
                "i 8 12 needs=sse41 .sha256msg1 2 3\n"
                "i 12 19 .mov 64 (.reg .rax) (.imm 0x7)\n"
                "i 19 20 .ret\n",
                "for f\n",
                False,
            ),
            (
                "x86 statement puts bogus needs=avx on mov64_ri (REFUSE)",
                X86_TAB,
                "fn f\nreturns (num 7)\nneeds avx\nstack 0\n"
                "i 0 7 needs=avx .mov 64 (.reg .rax) (.imm 0x7)\n"
                "i 7 8 .ret\n",
                "for f\n",
                False,
            ),
            (
                "x86 unknown contract feature needs quantum (REFUSE)",
                X86_TAB,
                "fn f\nreturns (num 7)\nneeds quantum\nstack 0\n"
                "i 0 7 .mov 64 (.reg .rax) (.imm 0x7)\n"
                "i 7 8 .ret\n",
                "for f\n",
                False,
            ),
            (
                "x86 unknown contract conditional feature needsif quantum (REFUSE)",
                X86_TAB,
                "fn f\narg x number\nreturns (num 7)\nneedsif quantum x 1\nstack 0\n"
                "i 0 7 .mov 64 (.reg .rax) (.imm 0x7)\n"
                "i 7 8 .ret\n",
                "for f\n",
                False,
            ),
            (
                "arm64 sha256su0 with needs=sha2 and contract needs sha2 (SHOWN)",
                ARM_TAB,
                "fn f\nmachine arm64\narg a fixed 16\nreturns (num 7)\nneeds sha2\nstack 0\n"
                "i 0 4 .ldr128 1 .x0 0x0\n"
                "i 4 8 .ldr128 2 .x0 0x0\n"
                "i 8 12 needs=sha2 .sha256su0 1 2\n"
                "i 12 16 .movi .x0 0x7\n"
                "i 16 20 .ret\n",
                "for f\n",
                True,
            ),
            (
                "arm64 statement drops needs=sha2 on sha256su0 (REFUSE)",
                ARM_TAB,
                "fn f\nmachine arm64\narg a fixed 16\nreturns (num 7)\nneeds sha2\nstack 0\n"
                "i 0 4 .ldr128 1 .x0 0x0\n"
                "i 4 8 .ldr128 2 .x0 0x0\n"
                "i 8 12 .sha256su0 1 2\n"
                "i 12 16 .movi .x0 0x7\n"
                "i 16 20 .ret\n",
                "for f\n",
                False,
            ),
            (
                "arm64 sha256su0 with needs=sha2 and no contract needs (REFUSE)",
                ARM_TAB,
                "fn f\nmachine arm64\narg a fixed 16\nreturns (num 7)\nstack 0\n"
                "i 0 4 .ldr128 1 .x0 0x0\n"
                "i 4 8 .ldr128 2 .x0 0x0\n"
                "i 8 12 needs=sha2 .sha256su0 1 2\n"
                "i 12 16 .movi .x0 0x7\n"
                "i 16 20 .ret\n",
                "for f\n",
                False,
            ),
        ]
        for label, tab, st, pf, want_ok in cases:
            with self.subTest(label=label):
                ok1, out1, ok2, out2 = _run_both_verifiers(tab, st, pf)
                self.assertEqual(ok1, want_ok, f"odeverify mismatch on {label}: {out1}")
                self.assertEqual(ok2, want_ok, f"ode-verify2 mismatch on {label}: {out2}")
                self.assertEqual(ok1, ok2, f"verifier disagreement on {label}: lean={out1} vs v2={out2}")

    def test_08_hl_auto_inferred_needs_from_table_ways(self):
        # 1. HL x86_64 using blend32 -> auto-infers `needs avx2` (no regex, no redundant `needs avx`).
        src_blend = """\
def b(a, c) { [c[0], a[1], c[2], a[3]] }

fn f(out: 4 u32, a: 4 u32, c: 4 u32)
    requires disjoint(out, a, c, 1)
    ensures out = b(a, c)
    trace depends on nothing
for x86_64 {
    let va: u32x4 := a.u32x4(0)
    let vc: u32x4 := c.u32x4(0)
    out.u32x4(0) := blend32(va, vc, 5)
}
"""
        parsed = ode_unified.parse_unified(src_blend, src="<blend>", c_abi_fn="f")
        spec_txt, _ = ode_unified.extract_spec(parsed, target_key="x86_64", src="<blend>")
        self.assertIn("needs avx2", spec_txt)
        self.assertNotIn("needs avx\n", spec_txt)
        ok, res, diag = _pack_source(src_blend, "x86_64")
        self.assertTrue(ok, diag)

        # 2. HL arm64 using sha256su0 -> auto-infers `needs sha2`.
        tasks = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
        src_arm_sha = """\
use spec = "wcnemo3me6sc6h3bhpmf643xiljll7sxguyi3eyguff6p36gx6yq"
def su0(x, y) { [x[0] + spec.sm_s0(x[1]), x[1] + spec.sm_s0(x[2]), x[2] + spec.sm_s0(x[3]), x[3] + spec.sm_s0(y[0])] }

fn f(out: 4 u32, a: 4 u32, b: 4 u32)
    requires disjoint(out, a, b, 1)
    ensures out = su0(a, b)
    trace depends on nothing
for arm64 {
    var x: u32x4 := a.u32x4(0)
    let y: u32x4 := b.u32x4(0)
    x := sha256su0(x, y)
    out.u32x4(0) := x
}
"""
        parsed_a = ode_unified.parse_unified(src_arm_sha, src="<armsha>", c_abi_fn="f", stores=(tasks,))
        spec_a, _ = ode_unified.extract_spec(parsed_a, target_key="arm64", src="<armsha>")
        self.assertIn("needs sha2", spec_a)
        ok, res, diag = _pack_source(src_arm_sha, "arm64", stores=(tasks,))
        self.assertTrue(ok, diag)

        # 3. HL x86_64 with explicit `needs avx needs avx512` using blend32 keeps exact clauses (no redundant `needs avx2`).
        src_keep = src_blend.replace("for x86_64 {", "for x86_64 needs avx needs avx512 {")
        parsed_k = ode_unified.parse_unified(src_keep, src="<keep>", c_abi_fn="f")
        spec_k, _ = ode_unified.extract_spec(parsed_k, target_key="x86_64", src="<keep>")
        self.assertIn("needs avx", spec_k)
        self.assertIn("needs avx512", spec_k)
        self.assertNotIn("needs avx2", spec_k)

    def test_09_sha256_4way_task_needs_and_contract_ids(self):
        tasks_dir = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
        with open(os.path.join(tasks_dir, "sha256_4way.json"), encoding="utf-8") as f:
            task = json.load(f)
        self.assertIn("needs sha", task["target_block_header"]["x86_64"])
        self.assertIn("needs sha2", task["target_block_header"]["arm64"])
        ref_p = os.path.join(tasks_dir, "sha256_4way_reference.ode")
        stores = (os.path.join(ROOT, "std"), tasks_dir)
        for tgt in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory(prefix="odesha4-") as td:
                res = ode_audit.pack_verified(
                    ref_p, None, os.path.join(td, "o.o"), os.path.join(td, "o.proof"),
                    fn_name="sha256_4way", target=tgt, c_abi=True, stores=stores,
                    verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"sha256_4way/{tgt}: {res}")
                self.assertEqual(res["contract_b32"], task["expected_contract_ids"][tgt])

    def test_10_table_validation_hl_callee_propagation_and_diag_fallback(self):
        """Error paths on malformed feature declarations and way notes, HL callee `needs` propagation,
        and fallback diagnostic formatting when no source line row is available."""
        with tempfile.TemporaryDirectory(prefix="odetaberr-") as td:
            for tag, body, want in (
                ("bad_name", "+ 123bad\n", "bad feature declaration"),
                ("dup", "+ foo\n+ foo\n", "duplicate feature declaration"),
                ("missing_parent", "+ bar : nope\n", "not declared earlier"),
            ):
                p = os.path.join(td, tag + ".tab")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(body)
                with self.assertRaisesRegex(ValueError, want):
                    table.read(p)

        # Malformed `needs=` notes on x86 and arm64 ways
        x_row = table.read(X86_TAB)[0]
        with self.assertRaisesRegex(ValueError, "bad `needs=`"):
            x86_encode.Way(x_row, "REX.W 01 /r ; rm=D reg=S needs=")
        with self.assertRaisesRegex(ValueError, "unknown feature"):
            x86_encode.Way(x_row, "REX.W 01 /r ; rm=D reg=S needs=quantum")

        a_row = table.read(ARM_TAB)[0]
        with self.assertRaisesRegex(ValueError, "duplicate `needs=sha2`"):
            arm64_word.Way(a_row, "1 01 01010 00 0 SSSSS 000000 11111 DDDDD ; needs=sha2 needs=sha2")
        with self.assertRaisesRegex(ValueError, "unknown feature"):
            arm64_word.Way(a_row, "1 01 01010 00 0 SSSSS 000000 11111 DDDDD ; needs=quantum")

        # HL caller calling HL helper inherits helper's auto-inferred `needs`
        src_prop = """\
def add4_w(a, b) { [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]] }

fn h(out: 4 u32, a: 4 u32, b: 4 u32)
    requires disjoint(out, a, b, 1)
    ensures out = add4_w(a, b)
    trace depends on nothing
for x86_64 {
    let va: u32x4 := a.u32x4(0)
    let vb: u32x4 := b.u32x4(0)
    out.u32x4(0) := va +% vb
}

fn caller(out: 4 u32, a: 4 u32, b: 4 u32)
    requires disjoint(out, a, b, 1)
    ensures out = add4_w(a, b)
    trace depends on nothing
for x86_64 {
    h(out, a, b)
}
"""
        parsed = ode_unified.parse_unified(src_prop, src="<prop>", c_abi_fn="caller")
        spec_txt, _ = ode_unified.extract_spec(parsed, target_key="x86_64", src="<prop>")
        self.assertGreaterEqual(spec_txt.count("needs avx"), 2)

        # Fallback diagnostic when `row is None`
        hint = ode_tool._diagnostic_hint(
            "instruction needs `avx2` of the processor, which this function's contract does not cover",
            "x86_64",
            contract={"needs": [("avx", None)]},
            row=None,
        )
        self.assertIn("write `needs avx2`", hint)
        self.assertIn("needs avx", hint)


if __name__ == "__main__":
    unittest.main()
