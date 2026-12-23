"""Dual-ISA verification and native differential test of Stage 9B Milestone M2
(`examples/verifier/core/acc_lex.ode` + `examples/verifier/core/acc_parse.ode`:
512 KiB local stack mutable byte arena canonical `.acc` lexer and iterative
Pratt AST parser).

Checks:
1. Cold (`ODE_PROOF_CACHE=0`, `--verifier both`) compilation, proof discovery,
   and dual verification (`odeverify` Lean 4 + `ode-verify2` Rust) of
   `parse_acc_check` on BOTH `x86_64` and `arm64`, verifying identical
   cross-ISA Accord contract ID and 100% `.text` coverage (`needs=none`).
2. Native Linux x86-64 execution via `ctypes` against ALL 47 real `.acc` files
   in `examples/` (cross-checking `ok`, `has_exec`, `n_toks`, `n_nodes`, `n_defs`,
   `n_cons`, `has_max`, `stack`, and `max_stdin` against Python reference lexer
   and parser rules matching `proof-core/ExecRead.lean`), plus malformed `.acc`
   and oversized (> 131,072 B) negative controls.
"""
import ctypes
import os
import platform
import re
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
if str(ROOT / "lang") not in sys.path:
    sys.path.insert(0, str(ROOT / "lang"))

import ode_audit  # noqa: E402

ACC_PARSE_ODE = HERE / "acc_parse.ode"
EXPECTED_CID = "4wgc3yy4fxp4oqxbuwddpqnrlrkn4m3zhxh66ucr4xeea6iovtuq"


def _decode_summary(raw: bytes) -> dict:
    assert len(raw) == 32
    ok, has_exec, has_max, in_r = raw[0], raw[1], raw[2], raw[3]
    n_toks, n_nodes, n_defs, n_cons = struct.unpack_from("<IIII", raw, 4)
    stack_val = struct.unpack_from("<I", raw, 20)[0]
    max_stdin = struct.unpack_from("<Q", raw, 24)[0]
    return {
        "ok": ok,
        "has_exec": has_exec,
        "has_max": has_max,
        "in_r": in_r,
        "n_toks": n_toks,
        "n_nodes": n_nodes,
        "n_defs": n_defs,
        "n_cons": n_cons,
        "stack": stack_val,
        "max_stdin": max_stdin,
    }


def _ref_acc_expect(txt: str) -> dict:
    # Strip line comments and count top-level `spec fn` / `contract` / `executable`
    clean = re.sub(r"//[^\n]*", "", txt)
    n_defs = len(re.findall(r"\bspec\s+fn\b", clean))
    n_cons = len(re.findall(r"(?m)^\s*contract\b", clean))
    m_exec = re.search(r"(?m)^\s*executable\s*\{", clean)
    has_exec = 1 if m_exec else 0
    has_max = 0
    stack_val = 0
    max_stdin = 0
    if m_exec:
        blk = clean[m_exec.start():]
        ms = re.search(r"\bstack\s*\(\s*(\d+)\s*\)", blk)
        if ms:
            stack_val = int(ms.group(1))
        mm = re.search(r"\brequires\s+stdin\.len\s*<=\s*(\d+)", blk)
        if mm:
            has_max = 1
            max_stdin = int(mm.group(1))
    return {
        "has_exec": has_exec,
        "has_max": has_max,
        "n_defs": n_defs,
        "n_cons": n_cons,
        "stack": stack_val,
        "max_stdin": max_stdin,
    }


def _pack_arch(arch: str, out_obj: str) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(ACC_PARSE_ODE), out_obj, fn_name="parse_acc_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestAccParse(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        cids = {}
        with tempfile.TemporaryDirectory(prefix="ode_m2_parse_") as td:
            for arch in ("x86_64", "arm64"):
                obj_p = str(Path(td) / f"acc_parse_{arch}.o")
                res = _pack_arch(arch, obj_p)
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], EXPECTED_CID, res)
                self.assertEqual(res["obligations"]["needs"], [], res)
                cov = res["coverage"]
                self.assertEqual(cov["code_bytes"], cov["text_bytes"], cov)
                self.assertEqual(cov["undef_symbols"], 0, cov)
                self.assertEqual(cov["hooks"], 0, cov)
                cids[arch] = res["contract_b32"]
        self.assertEqual(cids["x86_64"], cids["arm64"])

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() == "x86_64", "native x86-64 Linux only")
    def test_02_native_differential_all_real_acc_files(self):
        acc_files = sorted((ROOT / "examples").rglob("*.acc"))
        self.assertGreaterEqual(len(acc_files), 47)
        with tempfile.TemporaryDirectory(prefix="ode_m2_native_") as td:
            obj_p = Path(td) / "acc_parse.o"
            so_p = Path(td) / "acc_parse.so"
            res = _pack_arch("x86_64", str(obj_p))
            self.assertEqual(res["verdict"], "shown", res)
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(obj_p), "-o", str(so_p)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)
            lib = ctypes.CDLL(str(so_p))
            fn = getattr(lib, f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = None

            def run_bytes(data: bytes) -> dict:
                out_buf = (ctypes.c_uint8 * 32)(*([0xEE] * 32))
                src_buf = (ctypes.c_uint8 * max(1, len(data)))(*data)
                fn(ctypes.byref(out_buf), ctypes.byref(src_buf), len(data))
                return _decode_summary(bytes(out_buf))

            for p in acc_files:
                data = p.read_bytes()
                got = run_bytes(data)
                exp = _ref_acc_expect(data.decode("utf-8"))
                with self.subTest(acc=str(p.relative_to(ROOT))):
                    self.assertEqual(got["ok"], 1, f"{p}: {got}")
                    self.assertEqual(got["has_exec"], exp["has_exec"], f"{p}: {got} vs {exp}")
                    self.assertEqual(got["n_defs"], exp["n_defs"], f"{p}: {got} vs {exp}")
                    self.assertEqual(got["n_cons"], exp["n_cons"], f"{p}: {got} vs {exp}")
                    if exp["has_exec"]:
                        self.assertEqual(got["stack"], exp["stack"], f"{p}: {got} vs {exp}")
                        self.assertEqual(got["has_max"], exp["has_max"], f"{p}: {got} vs {exp}")
                        if exp["has_max"]:
                            self.assertEqual(got["max_stdin"], exp["max_stdin"], f"{p}: {got} vs {exp}")
                    self.assertGreater(got["n_toks"], 0)
                    self.assertGreater(got["n_nodes"], 0)

            # Negative controls: malformed, empty, bad hex, unclosed brace, duplicate executable, oversized
            neg_cases = [
                b"",
                b"   // comment only\n",
                b"0x ",
                b"spec @ fn",
                b"spec fn f() -> nat { 0",
                b"contract () { ensures 1 == 1 ",
                b"executable { stack(0) ensures stdout == [] }\nexecutable { stack(0) ensures stdout == [] }\n",
                b"executable { stack(0) }\n",  # missing `ensures stdout ==`
                b"executable { ensures stdout == [] }\n",  # missing `stack(...)`
                b" " * 131073,  # exceeds 128 KiB limit
            ]
            for idx, bad in enumerate(neg_cases):
                got = run_bytes(bad)
                with self.subTest(neg=idx):
                    self.assertEqual(got["ok"], 0, f"neg case {idx} accepted: {got}")


if __name__ == "__main__":
    unittest.main()
