"""Dual-ISA verification and native execution tests for `x86_proof_run.ode`
(`2 >> 1` twin of `arm64_proof_run.ode`): composes `x86_tab_parse` +
`x86_tab_decode` + `x86_sym_bridge` (`sym_exec`) + `row` (`arith256`) into one
`needs=[]` pure-Ode x86-64 symbolic + 254-bit Farkas proof-stream verifier."""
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
for d in ("lang", "examples/verifier/core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import test_row  # noqa: E402

EXPECTED_CID = "hxvpipes64nffq2b3qsxqnvgg5ju27h3tiirc3mufmieugcaaxsa"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "x86_proof_run.ode"), str(out_obj),
            fn_name="x86_proof_run_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _read_proof_sec(obj_path: Path) -> str:
    sec_out = subprocess.check_output(["readelf", "-S", "-W", str(obj_path)], text=True)
    for ln in sec_out.splitlines():
        if " .accord.proof " in ln:
            p = ln.split()
            i = p.index(".accord.proof")
            off, sz = int(p[i + 3], 16), int(p[i + 4], 16)
            return obj_path.read_bytes()[off:off + sz].decode("utf-8")
    raise AssertionError(f"missing .accord.proof in {obj_path}")


class TestX86ProofRun(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_x86pr_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"x86pr_{arch}.o"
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
    def test_02_native_sym_and_farkas_proof_verdicts(self):
        raw_tab = (ROOT / "core" / "x86.tab").read_bytes()
        good_code = bytes([0x48, 0x31, 0xC0, 0x48, 0x39, 0xC8, 0x48, 0x0F, 0x44, 0xC1, 0xC3])
        leak_code = bytes([0x48, 0x39, 0xC8, 0x74, 0x00, 0xC3])
        bad_code = bytes([0x0F, 0x0B])

        with tempfile.TemporaryDirectory(prefix="ode_x86prnat_") as td:
            so = Path(td) / "x86pr.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            prf_text = _read_proof_sec(self.objs["x86_64"])
            secs = test_row._extract_proof_groups(prf_text)
            good_proof, n_grp = test_row._pack_stream_batches(secs[:2])[0]
            self.assertGreater(n_grp, 0)
            lines = good_proof.decode("utf-8").splitlines()
            g_idx = next(i for i, ln in enumerate(lines) if ln.startswith("g "))
            bad_proof = ("\n".join(lines[:g_idx] + lines[g_idx + 1:]) + "\n").encode("utf-8")

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
            ]
            fn.restype = ctypes.c_uint64
            tb = (ctypes.c_ubyte * len(raw_tab)).from_buffer_copy(raw_tab)

            def run(code: bytes, proof: bytes) -> int:
                cb = (ctypes.c_ubyte * max(1, len(code))).from_buffer_copy(code or b"\x00")
                pb = (ctypes.c_ubyte * max(1, len(proof))).from_buffer_copy(proof or b"\x00")
                return int(fn(tb, len(raw_tab), cb, len(code), pb, len(proof)))

            # 1. Constant-time x86-64 code + live Farkas proofs from x86pr_x86.o -> 0 (shown)
            self.assertEqual(run(good_code, good_proof), 0)
            # 2. Trace-leaking branch on kept-out-of-trace registers -> 4
            self.assertEqual(run(leak_code, good_proof), 4)
            # 3. Illegal opcode (`ud2`) -> 5
            self.assertEqual(run(bad_code, good_proof), 5)
            # 4. Missing-premise Farkas proof -> 6
            self.assertEqual(run(good_code, bad_proof), 6)
            # 5. Empty proof -> 6
            self.assertEqual(run(good_code, b""), 6)


if __name__ == "__main__":
    unittest.main()
