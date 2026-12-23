"""Dual-ISA verification and native execution tests for `x86_obj_gate.ode`:
composes `elf_gate` + `acc_parse` + `bundle_gate` (`sp_parse`) + `x86_text_gate`
(`x86_decode`) into a 4-layer x86-64 ELF64 `.o` gate (`2 >> 1` twin of `arm64_obj_gate`)."""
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

EXPECTED_CID = "kfmeacwatcrmwsynyjmsh2427zwctx6eqrhtaqg3ec73lqfk7oza"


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


def _sec_range(obj_path: Path, sec_name: str):
    sec_out = subprocess.check_output(["readelf", "-S", "-W", str(obj_path)], text=True)
    for ln in sec_out.splitlines():
        if f" {sec_name} " in ln:
            parts = ln.split()
            idx = parts.index(sec_name)
            return int(parts[idx + 3], 16), int(parts[idx + 4], 16)
    raise AssertionError(f"no {sec_name} section in {obj_path}")


class TestX86ObjGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_x86_og_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"xog_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(HERE / "x86_obj_gate.ode", "x86_obj_gate_check", arch, p)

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
    def test_02_native_x86_objects_and_all_4_layer_negatives(self):
        with tempfile.TemporaryDirectory(prefix="ode_x86_ognat_") as td:
            tdp = Path(td)
            x86_obj, x86_so = self.objs["x86_64"], tdp / "xog_x86.so"
            a64_obj = self.objs["arm64"]
            dec_x86 = tdp / "dec_x86.o"
            txt_x86 = tdp / "txt_x86.o"
            r_dec = _pack(HERE / "arm64_tab_decode.ode", "arm64_decode_word", "x86_64", dec_x86)
            self.assertEqual(r_dec["verdict"], "shown")
            r_txt = _pack(HERE / "arm64_tab_text.ode", "arm64_tab_check_text", "x86_64", txt_x86)
            self.assertEqual(r_txt["verdict"], "shown")

            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(x86_obj), "-o", str(x86_so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(x86_so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = ctypes.c_uint64

            def run(elf_bytes: bytes, want_cid: str, allow: int = 0) -> int:
                eb = (ctypes.c_ubyte * len(elf_bytes)).from_buffer_copy(elf_bytes)
                wb = (ctypes.c_ubyte * 52).from_buffer_copy(want_cid.encode("ascii"))
                return int(fn(eb, len(elf_bytes), wb, allow))

            # 1. Real x86-64 arm64_tab_decode.o passes all 4 layers (verdict == 0)
            dec_bytes = dec_x86.read_bytes()
            self.assertEqual(run(dec_bytes, r_dec["contract_b32"], 0), 0)

            # 2. Real x86-64 arm64_tab_text.o passes all 4 layers (verdict == 0)
            self.assertEqual(run(txt_x86.read_bytes(), r_txt["contract_b32"], 0), 0)

            # 3. Layer 1 negative: wrong contract ID -> 1
            wrong_cid = ("a" if r_dec["contract_b32"][0] != "a" else "b") + r_dec["contract_b32"][1:]
            self.assertEqual(run(dec_bytes, wrong_cid, 0), 1)

            # 4. Layer 1 negative: AArch64 .o passed as x86-64 -> 1 (e_machine != 62)
            self.assertEqual(run(a64_obj.read_bytes(), EXPECTED_CID, 0), 1)

            # 5. Layer 2 negative: corrupted .accord contract syntax -> 2
            a_off, a_sz = _sec_range(dec_x86, ".accord")
            bad_acc = bytearray(dec_bytes)
            bad_acc[a_off:a_off + 4] = b"@@@@"
            self.assertEqual(run(bytes(bad_acc), r_dec["contract_b32"], 0), 2)

            # 5b. Layer 2 cryptographic negative: syntactically valid `.accord` with 1-digit change in `stack(...)` -> 2!
            acc_txt = dec_bytes[a_off:a_off + a_sz].decode("utf-8")
            stk_pos = acc_txt.rindex("stack(") + 6
            forged_acc = bytearray(dec_bytes)
            forged_acc[a_off + stk_pos] = ord("9") if forged_acc[a_off + stk_pos] != ord("9") else ord("8")
            self.assertEqual(run(bytes(forged_acc), r_dec["contract_b32"], 0), 2)

            # 6. Layer 3 negative: corrupted .accord.proof bundle header -> 3
            p_off, p_sz = _sec_range(dec_x86, ".accord.proof")
            bad_prf = bytearray(dec_bytes)
            bad_prf[p_off:p_off + 4] = b"XXXX"
            self.assertEqual(run(bytes(bad_prf), r_dec["contract_b32"], 0), 3)

            # 6b. Layer 3 semantic negative: valid bundle & S-expr syntax, but tampered `q ` Farkas multiplier -> 3
            prf_txt = dec_bytes[p_off:p_off + p_sz].decode("utf-8")
            q_pos = prf_txt.index("\nq ") + 1
            bar_pos = prf_txt.index(" | ", q_pos) + 3
            bad_q = bytearray(dec_bytes)
            orig_ch = bad_q[p_off + bar_pos]
            bad_q[p_off + bar_pos] = ord("9") if orig_ch != ord("9") else ord("8")
            self.assertEqual(run(bytes(bad_q), r_dec["contract_b32"], 0), 3)

            # 7. Layer 4 negative: illegal x86-64 instruction (`ud2` = 0F 0B) in .text -> 4
            t_off, _t_sz = _sec_range(dec_x86, ".text")
            bad_txt = bytearray(dec_bytes)
            bad_txt[t_off:t_off + 2] = b"\x0f\x0b"
            self.assertEqual(run(bytes(bad_txt), r_dec["contract_b32"], 0), 4)


if __name__ == "__main__":
    unittest.main()
