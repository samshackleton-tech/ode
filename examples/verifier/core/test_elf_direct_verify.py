"""Dual-ISA verification and native execution tests for `elf_direct_verify.ode`:
ZERO-SIDECAR 5-layer pure-Ode (`needs=[]`, O(1) stack, `2 >> 1`) ELF64 `.o`
symbolic verifier taking ONLY `(elf, tab_src, want)` — zero external `proof_buf`
and zero `req_buf`!

Reads `.accord`, `.accord.proof` (extracting native `Core.lean` `t live`, `t dead`,
`place N`, and `q ...` lines via `proof_extract.ode`), and `.text` directly from
real `ode_audit.pack_verified`-compiled x86-64 and AArch64 ELF64 `.o` files and
branching `.o` files with Farkas dead-branch refutations."""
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
import test_elf_carol_verify as ecv_t  # noqa: E402

EXPECTED_CID = "fqlzicciogvagqyrd2z574ckhvw45pbogn5vyglwixpingse6elq"


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "elf_direct_verify.ode"), str(out_obj),
            fn_name="elf_direct_verify_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestElfDirectVerify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_elfdirect_")
        cls.tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = cls.tdp / f"elfdirect_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(arch, p)

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_01_dual_isa_both_verifiers_and_contract_id(self):
        for arch in ("x86_64", "arm64"):
            res = self.res[arch]
            self.assertEqual(res["verdict"], "shown", (arch, res))
            self.assertEqual(res["contract_b32"], EXPECTED_CID, res)
            self.assertEqual(res["obligations"]["needs"], [], res)
            cov = res["coverage"]
            self.assertEqual(cov["code_bytes"], cov["text_bytes"], cov)
            self.assertEqual(cov["undef_symbols"], 0, cov)
            self.assertEqual(cov["hooks"], 0, cov)

    def test_02_native_zero_sidecar_verification_real_compiled_and_farkas_branch(self):
        host = platform.machine().lower()
        if host in ("x86_64", "amd64"):
            arch = "x86_64"
        elif host in ("arm64", "aarch64"):
            arch = "arm64"
        else:
            self.skipTest(f"unknown host arch {host}")
        if platform.system() != "Linux":
            self.skipTest("Linux ELF64 .so dlopen test")

        so = self.tdp / f"elfdirect_{arch}.so"
        subprocess.run(["cc", "-shared", "-o", str(so), str(self.objs[arch])], check=True)
        fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
        fn.argtypes = [ctypes.c_char_p, ctypes.c_uint64, ctypes.c_char_p, ctypes.c_uint64, ctypes.c_char_p]
        fn.restype = ctypes.c_uint64

        def run(elf_b: bytes, tab_b: bytes, want_cid: str) -> int:
            wb = want_cid.encode("ascii")
            assert len(wb) == 52
            return int(fn(elf_b, len(elf_b), tab_b, len(tab_b), wb))

        x86_tab = (ROOT / "core" / "x86.tab").read_bytes()
        arm_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()

        # 1. Freshly `ode_audit.pack_verified`-compiled x86-64 `.o` -> ZERO sidecar proof_buf -> 0!
        real_x86, real_x86_cid, real_x86_toff = ecv_t._pack_real_demo(self.tdp, "x86_64")
        self.assertEqual(run(real_x86, x86_tab, real_x86_cid), 0)

        # 1b. 1-byte flip in real x86-64 `.text` -> refused (!= 0)!
        bad_x86 = bytearray(real_x86)
        bad_x86[real_x86_toff + 3] ^= 1
        self.assertNotEqual(run(bytes(bad_x86), x86_tab, real_x86_cid), 0)

        # 2. Freshly `ode_audit.pack_verified`-compiled AArch64 `.o` -> ZERO sidecar proof_buf -> 0!
        real_arm, real_arm_cid, real_arm_toff = ecv_t._pack_real_demo(self.tdp, "arm64")
        self.assertEqual(run(real_arm, arm_tab, real_arm_cid), 0)

        # 2b. 1-byte flip in real AArch64 `.text` -> refused (!= 0)!
        bad_arm = bytearray(real_arm)
        bad_arm[real_arm_toff + 1] ^= 1
        self.assertNotEqual(run(bytes(bad_arm), arm_tab, real_arm_cid), 0)

        # 3. Branching AArch64 `.o` with native `Core.lean` `t dead` + `t live` + `q 0` inside `.accord.proof`!
        #    mov x0, #5; mov x1, #5; cmp x0, x1; b_ne +8 (DEAD: 5 != 5 refuted by two `q 0` lines!);
        #    mov x0, #42; ret; mov x0, #99; ret
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}
        br_text = b"".join(
            arm64_word.encode(ways[nm], ops)
            for nm, ops in [
                ("mov_ri", {"D": "x0", "I": 5}),
                ("mov_ri", {"D": "x1", "I": 5}),
                ("cmp_rr", {"S": "x0", "P": "x1"}),
                ("b_ne", {"I": 12}),       # pc 3 -> pc 6 (DEAD: 5 != 5!)
                ("mov_ri", {"D": "x0", "I": 42}),
                ("ret", {}),
                ("mov_ri", {"D": "x0", "I": 99}),
                ("ret", {}),
            ]
        )
        br_acc = b"executable {\n  stack(0)\n  ensures stdout == 42\n}\n"
        # Native single-function `.accord.proof`: `for accord_...` + `d -1` + `t dead` + `t live` + two `q 0` lines!
        # (For `!=`, `path_farkas` checks two `q` lines: 5 < 5 -> `-1 >= 0` (`q 0`), and 5 > 5 -> `-1 >= 0` (`q 0`)!)
        br_prf = (
            b"for accord_" + b"a" * 52 + b"\n"
            b"d -1\n"
            b"t dead\n"
            b"q 0\n"
            b"q 0\n"
            b"t live\n"
        )
        br_elf, br_cid = ecv_t._make_elf_rel(183, br_text, br_acc, br_prf)
        self.assertEqual(run(br_elf, arm_tab, br_cid), 0)

        # 3b. Adversarial: make taken branch REACHABLE (`mov x1, #6` so 5 != 6 is feasible!) -> REFUSED (10)!
        reach_text = b"".join(
            arm64_word.encode(ways[nm], ops)
            for nm, ops in [
                ("mov_ri", {"D": "x0", "I": 5}),
                ("mov_ri", {"D": "x1", "I": 6}),
                ("cmp_rr", {"S": "x0", "P": "x1"}),
                ("b_ne", {"I": 12}),
                ("mov_ri", {"D": "x0", "I": 42}),
                ("ret", {}),
                ("mov_ri", {"D": "x0", "I": 99}),
                ("ret", {}),
            ]
        )
        reach_elf, reach_cid = ecv_t._make_elf_rel(183, reach_text, br_acc, br_prf)
        self.assertEqual(run(reach_elf, arm_tab, reach_cid), 10)

        # 4. Wrong Carol `want` CID -> refused (1)!
        wrong_cid = ("a" if real_x86_cid[0] != "a" else "b") + real_x86_cid[1:]
        self.assertEqual(run(real_x86, x86_tab, wrong_cid), 1)


if __name__ == "__main__":
    unittest.main()
