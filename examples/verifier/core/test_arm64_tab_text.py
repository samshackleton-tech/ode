"""Dual-ISA verification and native self-decoding tests for `arm64_tab_text.ode`:
parses raw `arm64/arm64.tab` text and decodes an entire AArch64 `.text` section
in one dual-verified pure-Ode function (`arm64_tab_check_text`)."""
import ctypes
import os
import platform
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
import ode_tool  # noqa: E402

EXPECTED_CID = "luyqw3jcq2oiy5ft2y4kamvdhixtw4a4jvjosb4kaxaeg3tilytq"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "arm64_tab_text.ode"), str(out_obj),
            fn_name="arm64_tab_check_text", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _extract_text(obj_path: Path) -> bytes:
    sec_out = subprocess.check_output(["readelf", "-S", "-W", str(obj_path)], text=True)
    for ln in sec_out.splitlines():
        if " .text " in ln:
            parts = ln.split()
            idx = parts.index(".text")
            off, sz = int(parts[idx + 3], 16), int(parts[idx + 4], 16)
            return obj_path.read_bytes()[off:off + sz]
    raise AssertionError(f"no .text section in {obj_path}")


class TestArm64TabText(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_a64_txt_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(arch, Path(td) / f"txt_{arch}.o")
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
    def test_02_native_self_decode_own_arm64_text_and_errors(self):
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        with tempfile.TemporaryDirectory(prefix="ode_a64_self_") as td:
            tdp = Path(td)
            x86_obj, x86_so = tdp / "txt_x86.o", tdp / "txt_x86.so"
            a64_obj = tdp / "txt_a64.o"
            self.assertEqual(_pack("x86_64", x86_obj)["verdict"], "shown")
            self.assertEqual(_pack("arm64", a64_obj)["verdict"], "shown")
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(x86_obj), "-o", str(x86_so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(x86_so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = None

            def run(tab_bytes: bytes, code_bytes: bytes):
                out = (ctypes.c_ubyte * 16)()
                tb = (ctypes.c_ubyte * len(tab_bytes)).from_buffer_copy(tab_bytes)
                cb = (ctypes.c_ubyte * max(1, len(code_bytes)))()
                if code_bytes:
                    ctypes.memmove(cb, code_bytes, len(code_bytes))
                fn(out, tb, len(tab_bytes), cb, len(code_bytes))
                return struct.unpack("<QQ", bytes(out))

            # 1. Self-decode the entire compiled AArch64 `.text` section of arm64_tab_check_text itself!
            own_text = _extract_text(a64_obj)
            self.assertGreater(len(own_text), 8000)
            self.assertEqual(len(own_text) % 4, 0)
            status, count = run(raw_tab, own_text)
            self.assertEqual((status, count), (0, len(own_text) // 4))

            # 2. Corrupting instruction #42 to 0x00000000 is caught at exact index 42 (status 3)
            bad_text = bytearray(own_text)
            bad_text[42 * 4:43 * 4] = b"\x00\x00\x00\x00"
            self.assertEqual(run(raw_tab, bytes(bad_text)), (3, 42))

            # 3. Unaligned `.text` length rejected with status 2
            self.assertEqual(run(raw_tab, own_text[:7]), (2, 0))

            # 4. Malformed `arm64.tab` rejected with status 1
            self.assertEqual(run(b"= 0000\n", own_text[:8]), (1, 0))

            # 5. Empty `.text` cleanly accepted with (0, 0)
            self.assertEqual(run(raw_tab, b""), (0, 0))

    def test_03_negative_contract_mutation_refused(self):
        src = (HERE / "arm64_tab_text.ode").read_text(encoding="utf-8")
        bad = src.replace("make_out_fn(mut out_r, 3, i)", "make_out_fn(mut out_r, 0, i)", 1)
        self.assertNotEqual(bad, src)
        with tempfile.TemporaryDirectory(prefix="ode_a64_tneg_") as td:
            tdp = Path(td)
            for fn in (
                "arm64_tab_parse_spec.ode", "arm64_tab_parse.ode",
                "arm64_tab_decode_spec.ode", "arm64_tab_decode.ode",
                "arm64_tab_text_spec.ode",
            ):
                (tdp / fn).write_text((HERE / fn).read_text(encoding="utf-8"), encoding="utf-8")
            bad_path = tdp / "arm64_tab_text.ode"
            bad_path.write_text(bad, encoding="utf-8")
            old = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = "0"
            try:
                r = ode_tool.run_check(str(bad_path), fn_names=["step_insn_fn"], target="arm64", verifier="both")
            finally:
                if old is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old
            self.assertNotEqual(r["verdict"], "shown", r)


if __name__ == "__main__":
    unittest.main()
