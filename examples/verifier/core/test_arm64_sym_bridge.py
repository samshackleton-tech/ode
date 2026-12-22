"""Dual-ISA verification and native end-to-end AArch64 symbolic verification tests
for `arm64_sym_bridge.ode` (composing `arm64_tab_parse` + `arm64_tab_decode` + `sym_exec`)."""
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
for d in ("lang", "core", "arm64"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import ode_tool  # noqa: E402
import table as tab_mod  # noqa: E402
import word as arm64_word  # noqa: E402

EXPECTED_CID = "tfb6js4o6vescvm3dvlxiquvq7rhxps75dxib7ighqpxlub6oeva"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "arm64_sym_bridge.ode"), str(out_obj),
            fn_name="arm64_sym_check_code", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _asm(ways_by_name: dict, seq) -> bytes:
    out = bytearray()
    for name, bind in seq:
        out += arm64_word.encode(ways_by_name[name], bind)
    return bytes(out)


def _decode_summary(raw: bytes) -> dict:
    ok, err, n_steps, sp_off, next_id, join_mask, r0_meta, r0_val = struct.unpack("<8I", raw)
    return {
        "ok": ok, "err": err, "n_steps": n_steps, "sp_off": sp_off,
        "next_id": next_id, "join_mask": join_mask,
        "r0_tag": r0_meta & 0xFFFF, "r0_clean": (r0_meta >> 16) & 0xFFFF,
        "r0_val": r0_val,
    }


class TestArm64SymBridge(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_a64_sb_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack(arch, Path(td) / f"sb_{arch}.o")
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
    def test_02_native_symbolic_execution_of_real_arm64_machine_code(self):
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        rows = tab_mod.read(str(ROOT / "arm64" / "arm64.tab"))
        ways_by_name = {w.row.name: w for w in arm64_word.ways(rows)}

        with tempfile.TemporaryDirectory(prefix="ode_a64_sbnat_") as td:
            tdp = Path(td)
            obj, so = tdp / "sb.o", tdp / "sb.so"
            self.assertEqual(_pack("x86_64", obj)["verdict"], "shown")
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(obj), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)
            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64]
            fn.restype = None

            tb = (ctypes.c_ubyte * len(raw_tab)).from_buffer_copy(raw_tab)

            def run(code: bytes, clean_mask: int) -> dict:
                dst = (ctypes.c_ubyte * 32)()
                cb = (ctypes.c_ubyte * max(1, len(code)))()
                if code:
                    ctypes.memmove(cb, code, len(code))
                fn(dst, tb, len(raw_tab), cb, len(code), clean_mask)
                return _decode_summary(bytes(dst))

            # A. Concrete folding: mov x0, 10; mov x1, 32; add x0, x0, x1; ret -> r0 == 42
            code_a = _asm(ways_by_name, [
                ("mov_ri", {"D": "x0", "I": 10}),
                ("mov_ri", {"D": "x1", "I": 32}),
                ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}),
                ("ret", {}),
            ])
            ra = run(code_a, 0)
            self.assertEqual((ra["ok"], ra["err"], ra["r0_tag"], ra["r0_val"], ra["r0_clean"]), (1, 0, 0, 42, 1), ra)

            # B. Algebraic self-cancellation: eor x0, x0, x0; ret -> r0 == 0 even when x0 is kept out of trace
            code_b = _asm(ways_by_name, [
                ("eor_rrr", {"D": "x0", "S": "x0", "P": "x0"}),
                ("ret", {}),
            ])
            rb = run(code_b, 0)
            self.assertEqual((rb["ok"], rb["err"], rb["r0_tag"], rb["r0_val"]), (1, 0, 0, 0), rb)

            # C. Constant-time csel on non-vartime inputs is accepted
            code_c = _asm(ways_by_name, [
                ("cmp_rr", {"S": "x0", "P": "x1"}),
                ("csel_eq", {"D": "x0", "S": "x1", "P": "x2"}),
                ("ret", {}),
            ])
            rc = run(code_c, 0)
            self.assertEqual((rc["ok"], rc["err"]), (1, 0), rc)

            # D. Branch on non-vartime comparison refused (err == 4), accepted when inputs are vartime
            code_d = _asm(ways_by_name, [
                ("cmp_rr", {"S": "x0", "P": "x1"}),
                ("b_eq", {"I": 8}),
                ("ret", {}),
            ])
            rd_leak = run(code_d, 0)
            self.assertEqual((rd_leak["ok"], rd_leak["err"]), (0, 4), rd_leak)
            rd_ok = run(code_d, 0b11)
            self.assertEqual((rd_ok["ok"], rd_ok["err"]), (1, 0), rd_ok)

            # E. Memory load via non-vartime base register refused (err == 4), accepted when base is concrete vartime
            code_e_leak = _asm(ways_by_name, [
                ("ldr64", {"D": "x0", "B": "x1", "N": 8}),
                ("ret", {}),
            ])
            re_leak = run(code_e_leak, 0b01)
            self.assertEqual((re_leak["ok"], re_leak["err"]), (0, 4), re_leak)
            code_e_ok = _asm(ways_by_name, [
                ("mov_ri", {"D": "x1", "I": 0}),
                ("ldr64", {"D": "x0", "B": "x1", "N": 8}),
                ("ret", {}),
            ])
            re_ok = run(code_e_ok, 0b11)
            self.assertEqual((re_ok["ok"], re_ok["err"]), (1, 0), re_ok)

            # F. Invalid instruction word refused (err == 5)
            rf = run(b"\x00\x00\x00\x00", 0b1111)
            self.assertEqual((rf["ok"], rf["err"]), (0, 5), rf)

    def test_03_negative_contract_mutation_refused(self):
        src = (HERE / "arm64_sym_bridge.ode").read_text(encoding="utf-8")
        bad = src.replace("se.exec_cmd_fn(mut st, 11, w - 43, 0, 0)", "se.exec_cmd_fn(mut st, 11, w - 42, 0, 0)", 1)
        self.assertNotEqual(bad, src)
        with tempfile.TemporaryDirectory(prefix="ode_a64_sbneg_") as td:
            tdp = Path(td)
            for fn in (
                "arm64_tab_parse_spec.ode", "arm64_tab_parse.ode",
                "arm64_tab_decode_spec.ode", "arm64_tab_decode.ode",
                "sym_exec_spec.ode", "sym_exec.ode",
                "arm64_sym_bridge_spec.ode",
            ):
                (tdp / fn).write_text((HERE / fn).read_text(encoding="utf-8"), encoding="utf-8")
            bad_path = tdp / "arm64_sym_bridge.ode"
            bad_path.write_text(bad, encoding="utf-8")
            old = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = "0"
            try:
                r = ode_tool.run_check(str(bad_path), fn_names=["exec_decoded_fn"], target="arm64", verifier="both")
            finally:
                if old is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old
            self.assertNotEqual(r["verdict"], "shown", r)


if __name__ == "__main__":
    unittest.main()
