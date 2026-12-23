"""Dual-ISA verification and native execution tests for `x86_sym_bridge.ode`
(`2 >> 1` twin of `arm64_sym_bridge.ode`): composes `x86_tab_parse` +
`x86_tab_decode` + `sym_exec` to symbolically execute real x86-64 machine code
from raw `core/x86.tab` with constant-time trace noninterference."""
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

EXPECTED_CID = "stiaeovv4l7v7wlaoixaajndzqsmkdmhnq4n3pydscnjjbbylokq"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "x86_sym_bridge.ode"), str(out_obj),
            fn_name="x86_sym_check_code", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _decode_summary(raw: bytes) -> dict:
    ok, err, n_steps, sp_off, next_id, join_mask, r0_meta, r0_val = struct.unpack("<8I", raw)
    return {
        "ok": ok, "err": err, "n_steps": n_steps, "sp_off": sp_off,
        "next_id": next_id, "join_mask": join_mask,
        "r0_tag": r0_meta & 0xFFFF, "r0_clean": (r0_meta >> 16) & 0xFFFF,
        "r0_val": r0_val,
    }


class TestX86SymBridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_x86sb_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"x86sb_{arch}.o"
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
    def test_02_native_symbolic_execution_of_real_x86_machine_code(self):
        raw_tab = (ROOT / "core" / "x86.tab").read_bytes()
        with tempfile.TemporaryDirectory(prefix="ode_x86sbnat_") as td:
            so = Path(td) / "x86sb.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
            fn.restype = None

            tb = (ctypes.c_ubyte * len(raw_tab)).from_buffer_copy(raw_tab)

            def run(code: bytes, clean_mask: int) -> dict:
                dst = (ctypes.c_ubyte * 32)()
                cb = (ctypes.c_ubyte * max(1, len(code))).from_buffer_copy(code or b"\x00")
                fn(dst, tb, len(raw_tab), cb, len(code), clean_mask)
                return _decode_summary(bytes(dst))

            # A. Concrete folding: mov rax, 10; mov rcx, 32; add rax, rcx; ret -> r0 == 42, clean
            code_a = (
                bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 10) +
                bytes([0x48, 0xC7, 0xC1]) + struct.pack("<I", 32) +
                bytes([0x48, 0x01, 0xC8]) +
                bytes([0xC3])
            )
            ra = run(code_a, 0)
            self.assertEqual((ra["ok"], ra["err"], ra["r0_tag"], ra["r0_val"], ra["r0_clean"]), (1, 0, 0, 42, 1), ra)

            # B. Algebraic self-cancellation: xor rax, rax; ret -> r0 == 0 even when rax is kept out of trace
            code_b = bytes([0x48, 0x31, 0xC0, 0xC3])
            rb = run(code_b, 0)
            self.assertEqual((rb["ok"], rb["err"], rb["r0_tag"], rb["r0_val"]), (1, 0, 0, 0), rb)

            # C. Constant-time cmove on non-vartime inputs is accepted
            code_c = bytes([0x48, 0x39, 0xC8, 0x48, 0x0F, 0x44, 0xC1, 0xC3])  # cmp rax, rcx; cmove rax, rcx; ret
            rc = run(code_c, 0)
            self.assertEqual((rc["ok"], rc["err"]), (1, 0), rc)

            # D. Branch on non-vartime comparison refused (err == 4), accepted when inputs are vartime
            code_d = bytes([0x48, 0x39, 0xC8, 0x74, 0x00, 0xC3])  # cmp rax, rcx; je +0; ret
            rd_leak = run(code_d, 0)
            self.assertEqual((rd_leak["ok"], rd_leak["err"]), (0, 4), rd_leak)
            rd_ok = run(code_d, 0b11)
            self.assertEqual((rd_ok["ok"], rd_ok["err"]), (1, 0), rd_ok)

            # E. Unknown/illegal x86-64 opcode (`ud2` = 0F 0B) refused (err == 5)
            re_bad = run(bytes([0x0F, 0x0B]), 0)
            self.assertEqual((re_bad["ok"], re_bad["err"]), (0, 5), re_bad)


if __name__ == "__main__":
    unittest.main()
