"""Dual-ISA verification and native cryptographic contract-ID binding tests for
`acc_cid_gate.ode`: hashes embedded `.accord` section bytes with Lean-anchored
BLAKE3-256 (`b3_slice`) and verifies RFC 4648 base-32 equality to Carol's `want`."""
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

EXPECTED_CID = "hdan7upbdxtzuzq5zbejdnb4h3o2qjk7u32xat6rvq5riptjm4ia"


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


class TestAccCidGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_acg_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"acg_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(HERE / "acc_cid_gate.ode", "check_acc_cid", arch, p)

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
    def test_02_native_blake3_contract_id_binding_and_tamper(self):
        with tempfile.TemporaryDirectory(prefix="ode_acgnat_") as td:
            so = Path(td) / "acg.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p]
            fn.restype = ctypes.c_uint64

            # Extract `.accord` offset/size from `acg_x86.o` ITSELF (self-hashing its own `.accord`!)
            raw_obj = self.objs["x86_64"].read_bytes()
            elf = ode_audit.parse_elf64(raw_obj)
            acc_sec = elf["by_name"][".accord"][0]
            a_off, a_sz = acc_sec["offset"], acc_sec["size"]

            def run(buf: bytes, off: int, sz: int, cid: str) -> int:
                eb = (ctypes.c_ubyte * len(buf)).from_buffer_copy(buf)
                wb = (ctypes.c_ubyte * 52).from_buffer_copy(cid.encode("ascii"))
                return int(fn(eb, len(buf), off, sz, wb))

            # 1. Self-check: BLAKE3-256 of own `.accord` matches EXPECTED_CID -> 1!
            self.assertEqual(run(raw_obj, a_off, a_sz, EXPECTED_CID), 1)

            # 2. Negative: flip 1 byte inside `.accord` -> cryptographic mismatch -> 0!
            tampered = bytearray(raw_obj)
            tampered[a_off + a_sz // 2] ^= 0x01
            self.assertEqual(run(bytes(tampered), a_off, a_sz, EXPECTED_CID), 0)

            # 3. Negative: flip 1 char of `want` -> 0!
            bad_cid = ("a" if EXPECTED_CID[0] != "a" else "b") + EXPECTED_CID[1:]
            self.assertEqual(run(raw_obj, a_off, a_sz, bad_cid), 0)


if __name__ == "__main__":
    unittest.main()
