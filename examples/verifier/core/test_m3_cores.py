"""Dual-ISA verification and native tests for Stage 9B M3/M4 arena components
(`examples/verifier/core/sym_join.ode` and `examples/verifier/core/sval_intern.ode`,
produced in Crucible 34B and verified cold under both `odeverify` and `ode-verify2`)."""
import ctypes
import os
import platform
import random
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

SYMJ_CID = "rixjmy5uzho5wf3zv2rb7hborjk6bsvcfggarplkautzfab3sc2q"
INTERN_CID = "6siflfrnwrxqjahu6ow2v2nuyxxcrhgaiw4wjinbh6epujtycb4q"


def _pack(src: Path, fn_name: str, arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(src), str(out_obj), fn_name=fn_name, target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestM3Cores(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_m3_cores_") as td:
            for fname, entry, want_cid in (
                ("sym_join.ode", "sym_join", SYMJ_CID),
                ("sval_intern.ode", "sval_intern", INTERN_CID),
            ):
                cids = {}
                for arch in ("x86_64", "arm64"):
                    res = _pack(HERE / fname, entry, arch, Path(td) / f"{entry}_{arch}.o")
                    self.assertEqual(res["verdict"], "shown", f"{entry}/{arch}: {res}")
                    self.assertEqual(res["contract_b32"], want_cid, res)
                    self.assertEqual(res["obligations"]["needs"], [], res)
                    cov = res["coverage"]
                    self.assertEqual(cov["code_bytes"], cov["text_bytes"], cov)
                    self.assertEqual(cov["undef_symbols"], 0, cov)
                    self.assertEqual(cov["hooks"], 0, cov)
                    cids[arch] = res["contract_b32"]
                self.assertEqual(cids["x86_64"], cids["arm64"])

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() == "x86_64", "native x86-64 Linux only")
    def test_02_native_sym_join_and_sval_intern(self):
        rng = random.Random(29501)
        with tempfile.TemporaryDirectory(prefix="ode_m3_nat_") as td:
            tdp = Path(td)
            # 1. sym_join
            o1, s1 = tdp / "sym_join.o", tdp / "sym_join.so"
            self.assertEqual(_pack(HERE / "sym_join.ode", "sym_join", "x86_64", o1)["verdict"], "shown")
            lk = subprocess.run(["gcc", "-shared", "-Wl,-z,noexecstack", str(o1), "-o", str(s1)], capture_output=True, text=True)
            self.assertEqual(lk.returncode, 0, lk.stderr)
            fn1 = getattr(ctypes.CDLL(str(s1)), f"accord_{SYMJ_CID}")
            fn1.argtypes = [ctypes.c_void_p]
            fn1.restype = ctypes.c_uint64
            for trial in range(50):
                buf = bytearray(rng.getrandbits(8) for _ in range(4096))
                struct.pack_into("<II", buf, 0, rng.randint(1, 900000), 0xFFFF)
                for r in range(16):
                    ta, va, ca = rng.randint(0, 4), rng.randint(0, 50), rng.randint(0, 1)
                    tb, vb = (ta, va) if rng.random() < 0.5 else (rng.randint(0, 4), rng.randint(0, 50))
                    cb = rng.randint(0, 1)
                    struct.pack_into("<III", buf, 64 + r * 12, ta, va, ca)
                    struct.pack_into("<III", buf, 256 + r * 12, tb, vb, cb)
                want = bytearray(buf)
                struct.pack_into("<I", want, 4, 0)
                for r in range(16):
                    oa, ob = 64 + r * 12, 256 + r * 12
                    ta, va, ca = struct.unpack_from("<III", want, oa)
                    tb, vb, cb = struct.unpack_from("<III", want, ob)
                    struct.pack_into("<I", want, oa + 8, ca & cb)
                    if not (ta == tb and va == vb):
                        nid, msk = struct.unpack_from("<II", want, 0)
                        struct.pack_into("<II", want, oa, 1, nid)
                        struct.pack_into("<II", want, 0, (nid + 1) & 0xFFFFFFFF, msk | (1 << r))
                arr = (ctypes.c_uint8 * 4096)(*buf)
                got_mask = fn1(ctypes.byref(arr))
                self.assertEqual(got_mask, struct.unpack_from("<I", want, 4)[0], f"trial {trial}")
                self.assertEqual(bytes(arr), bytes(want), f"trial {trial}")

            # 2. sval_intern
            o2, s2 = tdp / "sval_intern.o", tdp / "sval_intern.so"
            self.assertEqual(_pack(HERE / "sval_intern.ode", "sval_intern", "x86_64", o2)["verdict"], "shown")
            lk2 = subprocess.run(["gcc", "-shared", "-Wl,-z,noexecstack", str(o2), "-o", str(s2)], capture_output=True, text=True)
            self.assertEqual(lk2.returncode, 0, lk2.stderr)
            fn2 = getattr(ctypes.CDLL(str(s2)), f"accord_{INTERN_CID}")
            fn2.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
            fn2.restype = ctypes.c_uint64
            buf = bytearray(4096)
            seq = [(k % 7, k * 3, k ^ 5, k) for k in range(128)] + [(0, 0, 0, 0), (127 % 7, 381, 122, 127), (9, 9, 9, 9)]
            for step_i, (tag, a, b, c) in enumerate(seq):
                n = struct.unpack_from("<I", buf, 0)[0]
                want = bytearray(buf)
                found = next((i for i in range(n) if struct.unpack_from("<IIII", buf, 64 + i * 16) == (tag, a, b, c)), 128)
                if found < n:
                    w_ret = found
                elif n >= 128:
                    w_ret = 128
                else:
                    struct.pack_into("<IIII", want, 64 + n * 16, tag, a, b, c)
                    struct.pack_into("<I", want, 0, n + 1)
                    w_ret = n
                arr = (ctypes.c_uint8 * 4096)(*buf)
                got = fn2(ctypes.byref(arr), tag, a, b, c)
                self.assertEqual(got, w_ret, f"step {step_i}")
                self.assertEqual(bytes(arr), bytes(want), f"step {step_i}")
                buf = bytearray(arr)
            # Negative control: corrupted header count n = 129
            bad = bytearray(4096)
            struct.pack_into("<I", bad, 0, 129)
            arr = (ctypes.c_uint8 * 4096)(*bad)
            self.assertEqual(fn2(ctypes.byref(arr), 1, 2, 3, 4), 128)
            self.assertEqual(bytes(arr), bytes(bad))


if __name__ == "__main__":
    unittest.main()
