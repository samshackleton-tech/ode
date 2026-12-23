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

EXPECTED_CID = "gq3dze6mjspkiyr3gmy5rtiyizsbdpodor2356bogl2g4d4ks4oa"

REAL_BRANCH_ODE = """spec fn want() -> u64 { 42 }

extern "C" fn branch_demo(x: vartime u64 in 0..100) -> vartime u64 in 0..4294967296
    ensures result == want()
    stack(0)
{
    if x < 200 { return 42 }
    return 99
}
"""

REAL_BRANCH_ARITH_ODE = """spec fn want() -> u64 { 42 }

extern "C" fn branch_arith_demo(x: vartime u64 in 0..100) -> vartime u64 in 0..4294967296
    ensures result == want()
    stack(0)
{
    let y: vartime u64 = x + 5
    if y >= 200 { return 99 }
    return 42
}
"""

REAL_BRANCH_ADD2_ODE = """spec fn want() -> u64 { 42 }

extern "C" fn branch_add2_demo(
    x: vartime u64 in 0..100,
    y: vartime u64 in 0..50,
) -> vartime u64 in 0..4294967296
    ensures result == want()
    stack(0)
{
    let z: vartime u64 = x + y
    if z >= 200 { return 99 }
    return 42
}
"""

REAL_COUNT_LOOP_ODE = """extern "C" fn count_loop(n: vartime u64 in 0..100) -> vartime u64 in 0..4294967296
    ensures result == n
    stack(0)
{
    var acc: vartime u64 := 0
    for i in 0..n
        invariant acc == i
    {
        acc := acc + 1
    }
    return acc
}
"""


def _pack_real_branch(td: Path, arch: str) -> tuple[bytes, str, int]:
    src = td / f"real_branch_{arch}.ode"
    obj = td / f"real_branch_{arch}.o"
    src.write_text(REAL_BRANCH_ODE)
    res = ode_audit.pack_verified(str(src), str(obj), fn_name="branch_demo", target=arch, verifier="both")
    assert res["verdict"] == "shown", res
    raw = obj.read_bytes()
    elf = ode_audit.parse_elf64(raw)
    t_off = elf["by_name"][".text"][0]["offset"]
    return raw, res["contract_b32"], t_off


def _pack_real_branch_arith(td: Path, arch: str) -> tuple[bytes, str, int]:
    src = td / f"real_branch_arith_{arch}.ode"
    obj = td / f"real_branch_arith_{arch}.o"
    src.write_text(REAL_BRANCH_ARITH_ODE)
    res = ode_audit.pack_verified(str(src), str(obj), fn_name="branch_arith_demo", target=arch, verifier="both")
    assert res["verdict"] == "shown", res
    raw = obj.read_bytes()
    elf = ode_audit.parse_elf64(raw)
    t_off = elf["by_name"][".text"][0]["offset"]
    return raw, res["contract_b32"], t_off


def _pack_real_branch_add2(td: Path, arch: str) -> tuple[bytes, str, int]:
    src = td / f"real_branch_add2_{arch}.ode"
    obj = td / f"real_branch_add2_{arch}.o"
    src.write_text(REAL_BRANCH_ADD2_ODE)
    res = ode_audit.pack_verified(str(src), str(obj), fn_name="branch_add2_demo", target=arch, verifier="both")
    assert res["verdict"] == "shown", res
    raw = obj.read_bytes()
    elf = ode_audit.parse_elf64(raw)
    t_off = elf["by_name"][".text"][0]["offset"]
    return raw, res["contract_b32"], t_off


def _pack_real_count_loop(td: Path, arch: str) -> tuple[bytes, str, int]:
    src = td / f"real_count_loop_{arch}.ode"
    obj = td / f"real_count_loop_{arch}.o"
    src.write_text(REAL_COUNT_LOOP_ODE)
    res = ode_audit.pack_verified(str(src), str(obj), fn_name="count_loop", target=arch, verifier="both")
    assert res["verdict"] == "shown", res
    raw = obj.read_bytes()
    elf = ode_audit.parse_elf64(raw)
    t_off = elf["by_name"][".text"][0]["offset"]
    return raw, res["contract_b32"], t_off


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

        # 2c. GENUINE `ode_audit.pack_verified`-compiled BRANCHING `.o` with symbolic `x: vartime u64 in 0..100`
        #     and native `Core.lean` `t live` / `t dead` / `d -200 ...` / `d 99 ...` / `q 0 1` on BOTH ISAs!
        br_real_x86, br_x86_cid, br_x86_toff = _pack_real_branch(self.tdp, "x86_64")
        self.assertEqual(run(br_real_x86, x86_tab, br_x86_cid), 0)
        # Tamper `cmp rdi, 200` (0xC8 at t_off + 3) -> `cmp rdi, 50` (0x32): taken branch is now REACHABLE!
        bad_br_x86 = bytearray(br_real_x86)
        bad_br_x86[br_x86_toff + 3] = 50
        self.assertEqual(run(bytes(bad_br_x86), x86_tab, br_x86_cid), 10)

        br_real_arm, br_arm_cid, br_arm_toff = _pack_real_branch(self.tdp, "arm64")
        self.assertEqual(run(br_real_arm, arm_tab, br_arm_cid), 0)
        # Tamper `movz x0, #42` -> `#43` in real AArch64 branching `.o`: refused (11)!
        bad_br_arm = bytearray(br_real_arm)
        bad_br_arm[br_arm_toff + 8] ^= 0x20
        self.assertNotEqual(run(bytes(bad_br_arm), arm_tab, br_arm_cid), 0)

        # 2d. Gap #2: GENUINE `ode_audit.pack_verified`-compiled ARITHMETIC + BRANCHING `.o`
        #     (`let y = x + 5; if y >= 200 { return 99 } return 42`) with `jb`/`b.lo` (odd cond!)
        #     and `d -195 <col>:1` on BOTH x86-64 AND AArch64!
        ba_x86, ba_x86_cid, ba_x86_toff = _pack_real_branch_arith(self.tdp, "x86_64")
        self.assertEqual(run(ba_x86, x86_tab, ba_x86_cid), 0)
        # Tamper `add r9, 5` -> `add r9, 120` (makes `y >= 200` reachable for x in 80..99): REFUSED (10)!
        bad_ba_x86 = bytearray(ba_x86)
        self.assertEqual(bad_ba_x86[ba_x86_toff + 6], 5)
        bad_ba_x86[ba_x86_toff + 6] = 120
        self.assertEqual(run(bytes(bad_ba_x86), x86_tab, ba_x86_cid), 10)

        ba_arm, ba_arm_cid, ba_arm_toff = _pack_real_branch_arith(self.tdp, "arm64")
        self.assertEqual(run(ba_arm, arm_tab, ba_arm_cid), 0)
        # Tamper `add x8, x0, #5` -> `#133` (flip bit 17 = +128): REFUSED (10)!
        bad_ba_arm = bytearray(ba_arm)
        bad_ba_arm[ba_arm_toff + 2] ^= 0x02
        self.assertEqual(run(bytes(bad_ba_arm), arm_tab, ba_arm_cid), 10)

        # 2e. Gap #3: GENUINE `ode_audit.pack_verified`-compiled 2-PARAM `add` + BRANCHING `.o`
        #     (`let z = x + y; if z >= 200 { return 99 } return 42`) with persistent `d`-pool
        #     wrap-check neutralization + 2-var affine `d -200 <c1>:1 <c2>:1` on BOTH ISAs!
        b2_x86, b2_x86_cid, b2_x86_toff = _pack_real_branch_add2(self.tdp, "x86_64")
        self.assertEqual(run(b2_x86, x86_tab, b2_x86_cid), 0)
        # Tamper `cmp r9, 200` -> `cmp r9, 100` (reachable since 99+49 = 148 >= 100): REFUSED (10)!
        bad_b2_x86 = bytearray(b2_x86)
        self.assertEqual(bad_b2_x86[b2_x86_toff + 9], 200)
        bad_b2_x86[b2_x86_toff + 9] = 100
        self.assertEqual(run(bytes(bad_b2_x86), x86_tab, b2_x86_cid), 10)

        b2_arm, b2_arm_cid, b2_arm_toff = _pack_real_branch_add2(self.tdp, "arm64")
        self.assertEqual(run(b2_arm, arm_tab, b2_arm_cid), 0)
        # Tamper `cmp x8, #200` -> `#72` (flip bit 17 = -128): REFUSED (10)!
        bad_b2_arm = bytearray(b2_arm)
        bad_b2_arm[b2_arm_toff + 6] ^= 0x02
        self.assertEqual(run(bytes(bad_b2_arm), arm_tab, b2_arm_cid), 10)

        # 2f. Gap #4: GENUINE `ode_audit.pack_verified`-compiled FOR-LOOP `.o`
        #     (`count_loop(n: vartime u64 in 0..100)` with `ensures result == n`,
        #     native `place`/`name`/`fact`/`decreases`, inductive preservation,
        #     `keep` snapshot, strict measure decrease, and symbolic return) on BOTH ISAs!
        lp_x86, lp_x86_cid, lp_x86_toff = _pack_real_count_loop(self.tdp, "x86_64")
        self.assertEqual(run(lp_x86, x86_tab, lp_x86_cid), 0)
        # Tamper `add r9, 1` -> `add r9, 2` (breaks `acc == i` invariant): REFUSED (7)!
        bad_lp_x86 = bytearray(lp_x86)
        self.assertEqual(bad_lp_x86[lp_x86_toff + 22], 1)
        bad_lp_x86[lp_x86_toff + 22] = 2
        self.assertEqual(run(bytes(bad_lp_x86), x86_tab, lp_x86_cid), 7)

        lp_arm, lp_arm_cid, lp_arm_toff = _pack_real_count_loop(self.tdp, "arm64")
        self.assertEqual(run(lp_arm, arm_tab, lp_arm_cid), 0)
        # Tamper `add x8, x8, #1` -> `#2` (`0x05 -> 0x09` at byte `toff + 17`): REFUSED (7)!
        bad_lp_arm = bytearray(lp_arm)
        self.assertEqual(bad_lp_arm[lp_arm_toff + 17], 0x05)
        bad_lp_arm[lp_arm_toff + 17] = 0x09
        self.assertEqual(run(bytes(bad_lp_arm), arm_tab, lp_arm_cid), 7)

        # 3. Synthetic branching AArch64 `.o` with `Core.lean` order (`t live` fall-through, `t dead` taken):
        #    mov x0, #5; mov x1, #5; cmp x0, x1; b_ne +12 (DEAD: 5 != 5); mov x0, #42; ret; mov x0, #99; ret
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
        # Native single-function `.accord.proof` (`d -1` matches synthesized `5 < 5` / `5 > 5` row `-1 >= 0`!):
        br_prf = (
            b"for accord_" + b"a" * 52 + b"\n"
            b"t live\n"
            b"t dead\n"
            b"d -1\n"
            b"q 0\n"
            b"d -1\n"
            b"q 0\n"
        )
        br_elf, br_cid = ecv_t._make_elf_rel(183, br_text, br_acc, br_prf)
        self.assertEqual(run(br_elf, arm_tab, br_cid), 0)

        # 3b. Adversarial: make taken branch REACHABLE (`mov x1, #6` so 5 != 6 is feasible!) EVEN WITH
        #     SMUGGLED `d -1` + `q 0` in `.accord.proof` -> `row_in_pool` REFUSES IT (err = 10)!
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
