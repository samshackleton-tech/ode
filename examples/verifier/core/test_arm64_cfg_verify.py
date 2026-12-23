"""Dual-ISA verification and native execution tests for `arm64_cfg_verify.ode`:
composes `arm64_tab_parse` + `arm64_tab_decode` + `cfg_verify` (`sym_exec` + `row`)
to verify REAL AArch64 machine code with conditional branches (`b_eq..b_ls`),
backward loops (`b`), well-founded measure decreases, 254-bit Farkas dead-branch
refutations, and constant-time trace noninterference (`needs=[]`)."""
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

EXPECTED_CID = "3jytqjmn3ajfbmjqm4ema66fz7vk7yx3iwsh5oy7ytpt2lz6awkq"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "arm64_cfg_verify.ode"), str(out_obj),
            fn_name="arm64_cfg_verify_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _pbuf(clean_mask: int, loop_pc: int, dec_reg: int, pops: bytes, farkas: bytes = b"") -> bytes:
    return struct.pack("<4I", clean_mask, loop_pc, dec_reg, len(pops)) + pops + farkas


class TestArm64CfgVerify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_a64cfg_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"a64cfg_{arch}.o"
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
    def test_02_native_real_arm64_branches_loops_farkas_and_trace_leaks(self):
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}

        def asm(seq):
            return b"".join(arm64_word.encode(ways[mn], ops) for mn, ops in seq)

        with tempfile.TemporaryDirectory(prefix="ode_a64cfgnat_") as td:
            so = Path(td) / "a64cfg.so"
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

            # 1. Real AArch64 diamond branch (`cmp x0, x1; b_eq +8; mov x0, #1; ret; mov x0, #2; ret`)
            diamond = asm([
                ("cmp_rr", {"S": "x0", "P": "x1"}),
                ("b_eq", {"I": 12}),          # pc 1 -> pc 4 (+12 bytes)
                ("mov_ri", {"D": "x0", "I": 1}),
                ("ret", {}),
                ("mov_ri", {"D": "x0", "I": 2}),
                ("ret", {}),
            ])
            # Clean x0, x1 (clean_mask = 0b11), both edges live -> 0 (shown)!
            self.assertEqual(run(diamond, _pbuf(0b11, 999, 0, bytes([1, 1]))), 0)
            # Adversarial negative: reachable branch (`x0 != x1`) paired with foreign Farkas proof -> 10 (refused)!
            self.assertEqual(run(diamond, _pbuf(0b11, 999, 0, bytes([1, 0]), good_farkas)), 10)
            # Sound Farkas dead branch (`cmp x0, x0; b_ne +12`: taken `x0 != x0` refuted by `q 0\nq 0\n`) -> 0!
            self_dead = asm([
                ("cmp_rr", {"S": "x0", "P": "x0"}),
                ("b_ne", {"I": 12}),
                ("mov_ri", {"D": "x0", "I": 1}),
                ("ret", {}),
                ("mov_ri", {"D": "x0", "I": 2}),
                ("ret", {}),
            ])
            self.assertEqual(run(self_dead, _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n")), 0)
            self.assertEqual(run(self_dead, _pbuf(0b1, 999, 0, bytes([0, 1]), b"")), 10)
            # Trace leak: x0 kept out of trace (clean_mask = 0) -> 4 (err=4 trace_leak)!
            self.assertEqual(run(diamond, _pbuf(0, 999, 0, bytes([1, 1]))), 4)

            # 2. Real AArch64 decreasing loop: `mov x2, #10; mov x3, #1; nop [loop_pc=2]; sub x2, x2, x3; b -8`
            good_loop = asm([
                ("mov_ri", {"D": "x2", "I": 10}),
                ("mov_ri", {"D": "x3", "I": 1}),
                ("nop", {}),                  # pc 2 = loop place (dec_reg = x2)
                ("sub_rrr", {"D": "x2", "S": "x2", "P": "x3"}),
                ("b", {"I": -8}),             # pc 4 -> pc 2 (-8 bytes)
            ])
            self.assertEqual(run(good_loop, _pbuf(0, 2, 2, b"")), 0)

            # 3. Real AArch64 non-decreasing loop: `mov x2, #10; nop [loop_pc=1]; b -4` -> 7 (refused)!
            bad_loop = asm([
                ("mov_ri", {"D": "x2", "I": 10}),
                ("nop", {}),                  # pc 1 = loop place (dec_reg = x2)
                ("b", {"I": -4}),             # pc 2 -> pc 1 (-4 bytes) without decreasing x2
            ])
            self.assertEqual(run(bad_loop, _pbuf(0, 1, 2, b"")), 7)

            # 4. Real AArch64 memory load/store (`str64`/`ldr64`) roundtrip with trace-clean base -> 0!
            mem_ok = asm([
                ("mov_ri", {"D": "x5", "I": 0}),       # base slot 0 (clean)
                ("mov_ri", {"D": "x1", "I": 77}),
                ("str64", {"S": "x1", "B": "x5", "N": 8}),
                ("ldr64", {"D": "x0", "B": "x5", "N": 8}),
                ("ret", {}),
            ])
            self.assertEqual(run(mem_ok, _pbuf(0, 999, 0, b"")), 0)

            # 4b. Negative: `ldr64` through non-clean base register `x0` -> REFUSED err=4 (trace leak)!
            mem_leak = asm([
                ("ldr64", {"D": "x1", "B": "x0", "N": 0}),
                ("ret", {}),
            ])
            self.assertEqual(run(mem_leak, _pbuf(0, 999, 0, b"")), 4)

            # 4c. Negative: standalone `bl #0` with no callee contract bound -> REFUSED err=5!
            unlinked_bl = asm([
                ("mov_ri", {"D": "x0", "I": 5}),
                ("bl", {"I": 0}),
                ("ret", {}),
            ])
            self.assertEqual(run(unlinked_bl, _pbuf(0, 999, 0, b"")), 5)

            # 5. Causal condition-code test: `cmp x0, #200; b_hs dead` (`50 >= 200` dead -> `q 0` -> 0;
            #    `250 >= 200` reachable -> REFUSED err=10!).
            bhs_dead = asm([
                ("mov_ri", {"D": "x0", "I": 50}),
                ("cmp_ri", {"S": "x0", "I": 200}),
                ("b_hs", {"I": 12}),
                ("mov_ri", {"D": "x0", "I": 42}),
                ("ret", {}),
                ("mov_ri", {"D": "x0", "I": 99}),
                ("ret", {}),
            ])
            self.assertEqual(run(bhs_dead, _pbuf(0, 999, 0, bytes([0, 1]), b"q 0\n")), 0)
            bhs_reach = asm([
                ("mov_ri", {"D": "x0", "I": 250}),
                ("cmp_ri", {"S": "x0", "I": 200}),
                ("b_hs", {"I": 12}),
                ("mov_ri", {"D": "x0", "I": 42}),
                ("ret", {}),
                ("mov_ri", {"D": "x0", "I": 99}),
                ("ret", {}),
            ])
            self.assertEqual(run(bhs_reach, _pbuf(0, 999, 0, bytes([0, 1]), b"q 0\n")), 10)


if __name__ == "__main__":
    unittest.main()
