"""Dual-ISA verification and native execution tests for `x86_cfg_verify.ode`
(`2 >> 1` twin of `test_arm64_cfg_verify.py`): composes `x86_tab_parse` +
`x86_tab_decode` + `cfg_verify` (`sym_exec` + `row`) to verify REAL
variable-length x86-64 machine code with `je..jbe` `rel8` conditional branches,
`jmp` `rel8` loops, mid-instruction jump rejection, well-founded measure
decreases, 254-bit Farkas dead-branch refutations, and constant-time trace
noninterference (`needs=[]`)."""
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
for d in ("lang", "examples/verifier/core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import test_row  # noqa: E402

EXPECTED_CID = "25bv5agmebrobshpqriiwpkyxw6q5afwwtpcjx623zv3476c775q"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "x86_cfg_verify.ode"), str(out_obj),
            fn_name="x86_cfg_verify_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _pbuf(clean_mask: int, loop_pc: int, dec_reg: int, pops: bytes, farkas: bytes = b"") -> bytes:
    return struct.pack("<4I", clean_mask, loop_pc, dec_reg, len(pops)) + pops + farkas


class TestX86CfgVerify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_x86cfg_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"x86cfg_{arch}.o"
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
    def test_02_native_real_x86_branches_loops_farkas_mid_insn_and_trace_leaks(self):
        raw_tab = (ROOT / "core" / "x86.tab").read_bytes()
        with tempfile.TemporaryDirectory(prefix="ode_x86cfgnat_") as td:
            so = Path(td) / "x86cfg.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            elf = ode_audit.parse_elf64(self.objs["x86_64"].read_bytes())
            prf_txt = elf["by_name"][".accord.proof"][0]["body"].decode("utf-8")
            good_farkas, n_grp = test_row._pack_stream_batches(test_row._extract_proof_groups(prf_txt)[:1])[0]
            self.assertGreater(n_grp, 0)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
            ]
            fn.restype = ctypes.c_uint64
            tb = (ctypes.c_ubyte * len(raw_tab)).from_buffer_copy(raw_tab)

            def run(code: bytes, pbuf: bytes) -> int:
                cb = (ctypes.c_ubyte * max(1, len(code))).from_buffer_copy(code or b"\x00")
                pb = (ctypes.c_ubyte * max(1, len(pbuf))).from_buffer_copy(pbuf or b"\x00")
                return int(fn(tb, len(raw_tab), cb, len(code), pb, len(pbuf)))

            # 1. Real x86-64 diamond branch:
            #    0: 48 39 C8              cmp rax, rcx
            #    3: 74 08                 je +8  (-> offset 13)
            #    5: 48 C7 C0 01 00 00 00  mov rax, 1
            #   12: C3                    ret
            #   13: 48 C7 C0 02 00 00 00  mov rax, 2
            #   20: C3                    ret
            diamond = (
                bytes([0x48, 0x39, 0xC8])
                + bytes([0x74, 0x08])
                + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 1)
                + bytes([0xC3])
                + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 2)
                + bytes([0xC3])
            )
            # Clean rax, rcx (clean_mask = 0b11), both edges live -> 0 (shown)!
            self.assertEqual(run(diamond, _pbuf(0b11, 999, 0, bytes([1, 1]))), 0)
            # Adversarial negative: reachable branch (`rax != rcx`) paired with foreign Farkas proof -> 10 (refused)!
            self.assertEqual(run(diamond, _pbuf(0b11, 999, 0, bytes([1, 0]), good_farkas)), 10)
            # Sound Farkas dead branch (`cmp rax, rax; jne +8`: taken `rax != rax` refuted by `q 0\nq 0\n`) -> 0!
            self_dead = (
                bytes([0x48, 0x39, 0xC0])
                + bytes([0x75, 0x08])
                + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 1)
                + bytes([0xC3])
                + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 2)
                + bytes([0xC3])
            )
            self.assertEqual(run(self_dead, _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n")), 0)
            self.assertEqual(run(self_dead, _pbuf(0b1, 999, 0, bytes([0, 1]), b"")), 10)
            # Trace leak: rax kept out of trace (clean_mask = 0) -> 4 (err=4 trace_leak)!
            self.assertEqual(run(diamond, _pbuf(0, 999, 0, bytes([1, 1]))), 4)

            # 2. Mid-instruction jump (`je +1` lands in middle of `48 C7 C0 ...`) -> refused (!= 0)!
            mid_jump = (
                bytes([0x48, 0x39, 0xC8])
                + bytes([0x74, 0x01])
                + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 1)
                + bytes([0xC3])
            )
            self.assertNotEqual(run(mid_jump, _pbuf(0b11, 999, 0, bytes([1, 1]))), 0)

            # 3. Real x86-64 decreasing loop:
            #    0 (pc 0): mov rdx, 10        (7 B: 48 C7 C2 0A 00 00 00)
            #    7 (pc 1): mov rbx, 1         (7 B: 48 C7 C3 01 00 00 00)
            #   14 (pc 2): nop [loop_pc=2]    (1 B: 90)
            #   15 (pc 3): sub rdx, rbx       (3 B: 48 29 DA)
            #   18 (pc 4): jmp -6 (-> 14)     (2 B: EB FA)
            good_loop = (
                bytes([0x48, 0xC7, 0xC2]) + struct.pack("<I", 10)
                + bytes([0x48, 0xC7, 0xC3]) + struct.pack("<I", 1)
                + bytes([0x90])
                + bytes([0x48, 0x29, 0xDA])
                + bytes([0xEB, 0xFA])
            )
            self.assertEqual(run(good_loop, _pbuf(0, 2, 2, b"")), 0)

            # 4. Real x86-64 non-decreasing loop: `mov rdx, 10; nop [loop_pc=1]; jmp -3` -> 7!
            bad_loop = (
                bytes([0x48, 0xC7, 0xC2]) + struct.pack("<I", 10)
                + bytes([0x90])
                + bytes([0xEB, 0xFD])
            )
            self.assertEqual(run(bad_loop, _pbuf(0, 1, 2, b"")), 7)

            # 5. Real x86-64 `push`/`pop` stack roundtrip (`mov rbx, 42; push rbx; pop rax; ret`) -> 0!
            push_pop_ok = (
                bytes([0x48, 0xC7, 0xC3]) + struct.pack("<I", 42)
                + bytes([0x53])            # push rbx
                + bytes([0x58])            # pop rax
                + bytes([0xC3])            # ret
            )
            self.assertEqual(run(push_pop_ok, _pbuf(0, 999, 0, b"")), 0)

            # 5b. Negative: `pop rax` on empty stack -> REFUSED err=3 (bad_slot)!
            pop_underflow = bytes([0x58, 0xC3])
            self.assertEqual(run(pop_underflow, _pbuf(0, 999, 0, b"")), 3)

            # 5c. Negative: standalone `call rel32` -> REFUSED err=5!
            unlinked_call = (
                bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 5)
                + bytes([0xE8, 0x00, 0x00, 0x00, 0x00])
                + bytes([0xC3])
            )
            self.assertEqual(run(unlinked_call, _pbuf(0, 999, 0, b"")), 5)

            # 6. Causal condition-code test: `mov rax, 50; cmp rax, 200; jae +8` (`50 >= 200` dead -> `q 0` -> 0;
            #    `250 >= 200` reachable -> REFUSED err=10!).
            def _jae_prog(val: int) -> bytes:
                return (
                    bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", val)      # mov rax, val
                    + bytes([0x48, 0x81, 0xF8]) + struct.pack("<I", 200)    # cmp rax, 200
                    + bytes([0x73, 0x08])                                    # jae +8
                    + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 42)
                    + bytes([0xC3])
                    + bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 99)
                    + bytes([0xC3])
                )
            self.assertEqual(run(_jae_prog(50), _pbuf(0, 999, 0, bytes([0, 1]), b"q 0\n")), 0)
            self.assertEqual(run(_jae_prog(250), _pbuf(0, 999, 0, bytes([0, 1]), b"q 0\n")), 10)


if __name__ == "__main__":
    unittest.main()
