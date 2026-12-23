"""Dual-ISA verification and native self-check tests for `arm64_obj_gate.ode`:
composes `elf_gate` + `acc_parse` + `bundle_gate` (`sp_parse`) + `arm64_tab_text`
(`arm64_tab_parse` + `arm64_tab_decode`) into a 4-layer AArch64 ELF64 `.o` gate."""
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
import ode_tool  # noqa: E402

EXPECTED_CID = "msauyb2skbizyqlh34rjvigv36lcjw4zl4rcf7sjv6626pzfsj7a"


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


class TestArm64ObjGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_a64_og_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"og_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(HERE / "arm64_obj_gate.ode", "arm64_obj_gate_check", arch, p)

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
    def test_02_native_self_check_and_all_4_layer_negatives(self):
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        with tempfile.TemporaryDirectory(prefix="ode_a64_ognat_") as td:
            tdp = Path(td)
            x86_obj, x86_so = self.objs["x86_64"], tdp / "og_x86.so"
            a64_obj = self.objs["arm64"]
            dec_a64 = tdp / "dec_a64.o"
            txt_a64 = tdp / "txt_a64.o"
            r_dec = _pack(HERE / "arm64_tab_decode.ode", "arm64_decode_word", "arm64", dec_a64)
            self.assertEqual(r_dec["verdict"], "shown")
            r_txt = _pack(HERE / "arm64_tab_text.ode", "arm64_tab_check_text", "arm64", txt_a64)
            self.assertEqual(r_txt["verdict"], "shown")

            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(x86_obj), "-o", str(x86_so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            fn = getattr(ctypes.CDLL(str(x86_so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
            fn.restype = ctypes.c_uint64

            tb = (ctypes.c_ubyte * len(raw_tab)).from_buffer_copy(raw_tab)

            def run(elf_bytes: bytes, want_cid: str) -> int:
                eb = (ctypes.c_ubyte * len(elf_bytes)).from_buffer_copy(elf_bytes)
                wb = (ctypes.c_ubyte * 52).from_buffer_copy(want_cid.encode("ascii"))
                return int(fn(eb, len(elf_bytes), wb, tb, len(raw_tab)))

            # 1. Real AArch64 arm64_tab_decode.o passes all 4 layers (verdict == 0)
            dec_bytes = dec_a64.read_bytes()
            self.assertEqual(run(dec_bytes, r_dec["contract_b32"]), 0)

            # 2. Real AArch64 arm64_tab_text.o (44 fns, 9.4 KiB .text) passes all 4 layers (verdict == 0)
            self.assertEqual(run(txt_a64.read_bytes(), r_txt["contract_b32"]), 0)

            # 3. Oversized .o (arm64_obj_gate's own .accord exceeds 16,384-token AST arena,
            #    or .accord.proof > 1 MiB cap) fails closed cleanly; explicit > 1 MiB proof -> 1
            self_bytes = a64_obj.read_bytes()
            self.assertIn(run(self_bytes, EXPECTED_CID), (1, 2))
            p_off0, p_sz0 = _sec_range(dec_a64, ".accord.proof")
            elf_dec = ode_audit.parse_elf64(dec_bytes)
            big_secs = []
            for s in elf_dec["sections"]:
                sc = dict(s)
                if sc["name"] == ".accord.proof":
                    sc["body"] = sc["body"] + b" " * (1048577 - len(sc["body"]))
                    sc["size"] = len(sc["body"])
                big_secs.append(sc)
            big_elf = ode_audit._rebuild_elf64(183, elf_dec["e_shstrndx"], big_secs)
            self.assertEqual(run(big_elf, r_dec["contract_b32"]), 1)

            # 4. Layer 1 negative: wrong contract ID -> 1
            wrong_cid = ("a" if EXPECTED_CID[0] != "a" else "b") + EXPECTED_CID[1:]
            self.assertEqual(run(dec_bytes, wrong_cid), 1)

            # 5. Layer 1 negative: x86-64 .o passed as AArch64 -> 1 (e_machine != 183)
            self.assertEqual(run(x86_obj.read_bytes(), EXPECTED_CID), 1)

            # 6. Layer 2 negative: corrupted .accord contract syntax -> 2
            a_off, a_sz = _sec_range(dec_a64, ".accord")
            bad_acc = bytearray(dec_bytes)
            bad_acc[a_off:a_off + 4] = b"@@@@"
            self.assertEqual(run(bytes(bad_acc), r_dec["contract_b32"]), 2)

            # 6b. Layer 2 cryptographic negative: syntactically valid `.accord` with 1-digit change in `stack(...)` -> 2!
            acc_txt = dec_bytes[a_off:a_off + a_sz].decode("utf-8")
            stk_pos = acc_txt.rindex("stack(") + 6
            forged_acc = bytearray(dec_bytes)
            forged_acc[a_off + stk_pos] = ord("9") if forged_acc[a_off + stk_pos] != ord("9") else ord("8")
            self.assertEqual(run(bytes(forged_acc), r_dec["contract_b32"]), 2)

            # 7. Layer 3 negative: corrupted .accord.proof bundle header -> 3
            p_off, p_sz = _sec_range(dec_a64, ".accord.proof")
            bad_prf = bytearray(dec_bytes)
            bad_prf[p_off:p_off + 4] = b"XXXX"
            self.assertEqual(run(bytes(bad_prf), r_dec["contract_b32"]), 3)

            # 7b. Layer 3 semantic negative: valid bundle & S-expr syntax, but tampered `q ` Farkas multiplier -> 3
            prf_txt = dec_bytes[p_off:p_off + p_sz].decode("utf-8")
            q_pos = prf_txt.index("\nq ") + 1
            bar_pos = prf_txt.index(" | ", q_pos) + 3
            bad_q = bytearray(dec_bytes)
            orig_ch = bad_q[p_off + bar_pos]
            bad_q[p_off + bar_pos] = ord("9") if orig_ch != ord("9") else ord("8")
            self.assertEqual(run(bytes(bad_q), r_dec["contract_b32"]), 3)

            # 8. Layer 4 negative: corrupted instruction word in .text -> 4
            t_off, _t_sz = _sec_range(dec_a64, ".text")
            bad_txt = bytearray(dec_bytes)
            bad_txt[t_off + 16:t_off + 20] = b"\x00\x00\x00\x00"
            self.assertEqual(run(bytes(bad_txt), r_dec["contract_b32"]), 4)

    def test_03_subslice_call_lowering_positive_and_negative(self):
        """Passing `buf[lo..hi]` to a read-only `[]u8` callee works on both ISAs and refuses out-of-bounds."""
        tmpl = """spec fn first_byte(s: []u8) -> u64 {{
    if s.len == 0 {{ 0 }} else {{ u64(s[0]) }}
}}
fn head(s: []vartime u8) -> vartime u64 in 0..256
    ensures result == first_byte(s)
    stack(0)
{{
    if s.len == 0 {{ return 0 }}
    let v: vartime u64 = s[0]
    return v
}}
extern "C" fn caller(buf: []vartime u8, lo: vartime u64, n: vartime u64) -> vartime u64 in 0..256
    requires {req}
    ensures result == first_byte(buf[lo..lo + n])
    stack(32)
{{
    return head(buf[lo..lo + n])
}}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory(prefix="ode_subsl_") as td:
                for req, expect in (("lo < buf.len, n <= buf.len - lo", "shown"), ("lo <= buf.len", "not shown")):
                    p = Path(td) / f"sl_{expect.replace(' ', '_')}.ode"
                    p.write_text(tmpl.format(req=req), encoding="utf-8")
                    old = os.environ.get("ODE_PROOF_CACHE")
                    os.environ["ODE_PROOF_CACHE"] = "0"
                    try:
                        r = ode_tool.run_check(str(p), fn_names=["head", "caller"], target=arch, verifier="both")
                    finally:
                        if old is None:
                            os.environ.pop("ODE_PROOF_CACHE", None)
                        else:
                            os.environ["ODE_PROOF_CACHE"] = old
                    if expect == "shown":
                        self.assertEqual(r["verdict"], "shown", (arch, r))
                    else:
                        self.assertNotEqual(r["verdict"], "shown", (arch, r))


if __name__ == "__main__":
    unittest.main()
