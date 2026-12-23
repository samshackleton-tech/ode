"""Dual-ISA verification and native raw-section tests for `proof_row_gate.ode`:
verifies the LITERAL raw `.accord.proof` section bytes of real compiled ELF64 `.o`
files (both x86-64 and AArch64) with zero Python preprocessing — checking BOTH
`bundle_gate` S-expression structure AND every 254-bit Farkas `q` linear-arithmetic
proof row in `row.ode`'s 128 KiB binary arena."""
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

EXPECTED_CID = "3eejt2rkd6e4s4bnanwubuwgsudkj3yxtp74zgizuuh4ipkzknka"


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


def _read_proof_bytes(obj_path: Path) -> bytes:
    sec_out = subprocess.check_output(["readelf", "-S", "-W", str(obj_path)], text=True)
    for ln in sec_out.splitlines():
        if " .accord.proof " in ln:
            parts = ln.split()
            idx = parts.index(".accord.proof")
            off, sz = int(parts[idx + 3], 16), int(parts[idx + 4], 16)
            return obj_path.read_bytes()[off:off + sz]
    raise AssertionError(f"missing .accord.proof in {obj_path}")


class TestProofRowGate(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_prg_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(HERE / "proof_row_gate.ode", "verify_proof_section", arch, Path(td) / f"prg_{arch}.o")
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
    def test_02_native_raw_accord_proof_sections_and_tampering(self):
        with tempfile.TemporaryDirectory(prefix="ode_prgnat_") as td:
            tdp = Path(td)
            prg_x86, prg_so = tdp / "prg_x86.o", tdp / "prg_x86.so"
            dec_x86, dec_a64 = tdp / "dec_x86.o", tdp / "dec_a64.o"
            self.assertEqual(_pack(HERE / "proof_row_gate.ode", "verify_proof_section", "x86_64", prg_x86)["verdict"], "shown")
            self.assertEqual(_pack(HERE / "arm64_tab_decode.ode", "arm64_decode_word", "x86_64", dec_x86)["verdict"], "shown")
            self.assertEqual(_pack(HERE / "arm64_tab_decode.ode", "arm64_decode_word", "arm64", dec_a64)["verdict"], "shown")

            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(prg_x86), "-o", str(prg_so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(prg_so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = ctypes.c_uint64

            def run(raw: bytes) -> int:
                buf = (ctypes.c_ubyte * max(1, len(raw))).from_buffer_copy(raw or b"\x00")
                return int(fn(buf, len(raw)))

            # 1. Self-verification: literal raw `.accord.proof` (~758 KiB, all 125 fns) from `prg_x86.o` itself -> 1!
            self.assertEqual(run(_read_proof_bytes(prg_x86)), 1)

            # 2. Real raw `.accord.proof` from x86-64 arm64_tab_decode.o -> 1
            raw_x86 = _read_proof_bytes(dec_x86)
            self.assertEqual(run(raw_x86), 1)

            # 3. Real raw `.accord.proof` from AArch64 arm64_tab_decode.o -> 1
            raw_a64 = _read_proof_bytes(dec_a64)
            self.assertEqual(run(raw_a64), 1)

            # 3. Negative: corrupt bundle header -> 0
            self.assertEqual(run(b"XXXX" + raw_x86[4:]), 0)

            # 4. Negative: tamper a real `q ` Farkas proof row (flip first step multiplier) -> 0
            lines = raw_x86.decode("utf-8").splitlines()
            q_idx = next(i for i, ln in enumerate(lines) if ln.startswith("q ") and " | " in ln)
            left, right = lines[q_idx].split(" | ", 1)
            toks = right.split()
            toks[0] = "999999" if toks[0] != "999999" else "888888"
            lines[q_idx] = left + " | " + " ".join(toks)
            tampered = ("\n".join(lines) + "\n").encode("utf-8")
            self.assertEqual(run(tampered), 0)

            # 5. Single-function `.accord.proof` (`for <sym>\nt open 0\n`) -> 1; bogus op -> 0
            self.assertEqual(run(b"for accord_aaaa\nt open 0\n"), 1)
            self.assertEqual(run(b"for accord_aaaa\nbogus 1\n"), 0)

            # 6. Negative: empty buffer -> 0
            self.assertEqual(run(b""), 0)


if __name__ == "__main__":
    unittest.main()
