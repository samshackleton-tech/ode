"""Dual-ISA verification and native self-decoding tests for `x86_tab_text.ode`
(`2 >> 1` twin of `arm64_tab_text.ode`): parses raw `core/x86.tab` via
`x86_tab_parse` and decodes EVERY instruction byte of its own compiled x86-64
`.text` section via `x86_tab_decode` (zero `.btab` compiler in Carol's reliance set)."""
import ctypes
import os
import platform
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

EXPECTED_CID = "vsm2lhjg7lrftw3e5xg76mtf4dj5tle3dpro6war7ae4yoi3jfha"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "x86_tab_text.ode"), str(out_obj),
            fn_name="x86_tab_check_text", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _read_text_sec(obj_path: Path) -> bytes:
    sec_out = subprocess.check_output(["readelf", "-S", "-W", str(obj_path)], text=True)
    for ln in sec_out.splitlines():
        if " .text " in ln:
            p = ln.split()
            i = p.index(".text")
            off, sz = int(p[i + 3], 16), int(p[i + 4], 16)
            return obj_path.read_bytes()[off:off + sz]
    raise AssertionError(f"missing .text in {obj_path}")


class TestX86TabText(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_x86tt_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"x86tt_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(arch, p)

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_01_cold_dual_isa_pack_and_audit(self):
        cids = {}
        for arch in ("x86_64", "arm64"):
            res = self.res[arch]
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
    def test_02_native_self_decodes_own_x86_text_and_negatives(self):
        raw_tab = (ROOT / "core" / "x86.tab").read_bytes()
        with tempfile.TemporaryDirectory(prefix="ode_x86ttnat_") as td:
            so = Path(td) / "x86tt.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
            fn.restype = ctypes.c_uint64

            tb = (ctypes.c_ubyte * len(raw_tab)).from_buffer_copy(raw_tab)

            def run(code: bytes, allow: int = 0) -> int:
                cb = (ctypes.c_ubyte * max(1, len(code))).from_buffer_copy(code or b"\x00")
                return int(fn(tb, len(raw_tab), cb, len(code), allow))

            # 1. Self-decoding: x86_tab_text's OWN compiled x86-64 `.text` section decodes 100% cleanly under allow=0!
            own_text = _read_text_sec(self.objs["x86_64"])
            self.assertGreater(len(own_text), 1000)
            self.assertEqual(run(own_text, 0), 1)

            # 2. Negative: `ud2` (`0F 0B`) rejected -> 0
            self.assertEqual(run(b"\x0f\x0b", 0), 0)

            # 3. Negative: truncated instruction (`48 01` missing ModRM) rejected -> 0
            self.assertEqual(run(b"\x48\x01", 0), 0)

            # 4. Negative: empty `.text` rejected -> 0
            self.assertEqual(run(b"", 0), 0)

            # 5. Feature policy: SSE4.1 `pshufb xmm0, xmm1` (`66 0F 38 00 C1`) rejected under allow=0, accepted under allow=1!
            sse41_insn = bytes([0x66, 0x0F, 0x38, 0x00, 0xC1])
            self.assertEqual(run(sse41_insn, 0), 0)
            self.assertEqual(run(sse41_insn, 1), 1)


if __name__ == "__main__":
    unittest.main()
