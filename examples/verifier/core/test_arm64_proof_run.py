"""Dual-ISA verification and native execution tests for `arm64_proof_run.ode`:
composes `arm64_tab_parse` + `arm64_tab_decode` + `arm64_sym_bridge` (`sym_exec`)
+ `row` (`arith256`) into one `needs=[]` pure-Ode AArch64 symbolic + Farkas
proof-stream verifier."""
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
for d in ("lang", "arm64", "core", "examples/verifier/core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import table as tab_mod  # noqa: E402
import word as arm64_word  # noqa: E402
import test_row  # noqa: E402

EXPECTED_CID = "abwmpikfwebz2bl4phuw2l66nhpfrv4z37fqfkfguwazlo4dsboa"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "arm64_proof_run.ode"), str(out_obj),
            fn_name="arm64_proof_run_check", target=arch, verifier="both",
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


class TestArm64ProofRun(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_a64_pr_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(arch, Path(td) / f"pr_{arch}.o")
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
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}

        def enc(seq):
            return b"".join(arm64_word.encode(ways[mn], ops) for mn, ops in seq)

        good_code = enc([
            ("eor_rrr", {"D": "x0", "S": "x0", "P": "x0"}),
            ("cmp_rr", {"S": "x0", "P": "x1"}),
            ("csel_eq", {"D": "x0", "S": "x1", "P": "x2"}),
            ("ret", {}),
        ])
        leak_code = enc([
            ("cmp_rr", {"S": "x0", "P": "x1"}),
            ("b_eq", {"I": 8}),
            ("ret", {}),
        ])
        bad_word = struct.pack("<I", 0xFFFFFFFF)

        with tempfile.TemporaryDirectory(prefix="ode_a64_prnat_") as td:
            obj = Path(td) / "pr_x86.o"
            so = Path(td) / "pr_x86.so"
            self.assertEqual(_pack("x86_64", obj)["verdict"], "shown")
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(obj), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            # Extract real Report-269 `q` Farkas proof certificates from `pr_x86.o` itself!
            prf_text = _read_proof_sec(obj)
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

            # 1. Valid constant-time AArch64 code + real live Farkas proofs from pr_x86.o -> 0 (shown)
            self.assertEqual(run(good_code, good_proof), 0)
            # 2. Trace-leaking branch on kept-out-of-trace x0 -> 4
            self.assertEqual(run(leak_code, good_proof), 4)
            # 3. Unknown AArch64 instruction word -> 5
            self.assertEqual(run(bad_word, good_proof), 5)
            # 4. Valid AArch64 code + missing-premise Farkas proof -> 6
            self.assertEqual(run(good_code, bad_proof), 6)
            # 5. Valid AArch64 code + empty proof -> 6
            self.assertEqual(run(good_code, b""), 6)


if __name__ == "__main__":
    unittest.main()
