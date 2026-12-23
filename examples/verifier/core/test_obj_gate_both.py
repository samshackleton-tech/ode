"""Dual-ISA verification and native tests for `obj_gate_both.ode`:
one unified pure-Ode `needs=[]` entry point verifying BOTH x86-64 (`e_machine == 62`)
and AArch64 (`e_machine == 183`) compiled ELF64 `.o` files across all 4 layers
(ELF64 + `.accord` + `.accord.proof` 254-bit Farkas `q` rows + full `.text` decode)."""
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

EXPECTED_CID = "pwbbnqn2rhvruxculsdrvbk5jewk5wkjoeicmigt3xjknhtlx2na"


def _pack(src: Path, fn_name: str, arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(src), str(out_obj),
            fn_name=fn_name, target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestObjGateBoth(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_ogb_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"ogb_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(HERE / "obj_gate_both.ode", "obj_gate_check", arch, p)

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
    def test_02_native_verifies_both_x86_and_arm64_objects(self):
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        with tempfile.TemporaryDirectory(prefix="ode_ogbnat_") as td:
            tdp = Path(td)
            so = tdp / "ogb.so"
            dec_x86, dec_a64 = tdp / "dec_x86.o", tdp / "dec_a64.o"
            rx = _pack(HERE / "arm64_tab_decode.ode", "arm64_decode_word", "x86_64", dec_x86)
            ra = _pack(HERE / "arm64_tab_decode.ode", "arm64_decode_word", "arm64", dec_a64)
            self.assertEqual(rx["verdict"], "shown")
            self.assertEqual(ra["verdict"], "shown")
            self.assertEqual(rx["contract_b32"], ra["contract_b32"])
            cid = rx["contract_b32"]

            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = ctypes.c_uint64
            tb = (ctypes.c_ubyte * len(raw_tab)).from_buffer_copy(raw_tab)

            def run(elf_bytes: bytes, want_cid: str) -> int:
                eb = (ctypes.c_ubyte * len(elf_bytes)).from_buffer_copy(elf_bytes)
                wb = (ctypes.c_ubyte * 52).from_buffer_copy(want_cid.encode("ascii"))
                return int(fn(eb, len(elf_bytes), wb, tb, len(raw_tab)))

            # 1. Real x86-64 .o passes all 4 layers (verdict == 0)
            self.assertEqual(run(dec_x86.read_bytes(), cid), 0)
            # 2. Real AArch64 .o passes all 4 layers (verdict == 0)
            self.assertEqual(run(dec_a64.read_bytes(), cid), 0)
            # 3. Unknown e_machine (e.g. RISC-V = 243) rejected -> 1
            bad_mach = bytearray(dec_x86.read_bytes())
            bad_mach[18] = 243
            bad_mach[19] = 0
            self.assertEqual(run(bytes(bad_mach), cid), 1)


if __name__ == "__main__":
    unittest.main()
