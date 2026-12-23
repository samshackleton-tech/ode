"""End-to-end dual-ISA standalone ZERO-SIDECAR zero-libc executable verification of
`./ode-verify` (`elf_direct_exec.ode`): one static zero-libc Linux `ET_EXEC` binary
accepting ONLY `want (52 B) || tab_len (u32 LE) || raw .tab || ELF64 .o` on stdin —
zero sidecar `proof_buf`, zero `req_buf`, zero libc, zero Python, zero Rust, and
zero Lean at runtime."""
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
for d in ("lang", "proof-core", "arm64", "core", "examples/verifier/core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import ode_exec  # noqa: E402
import ode_exec_prove  # noqa: E402
import ode_link  # noqa: E402
import test_elf_carol_verify as ecv_t  # noqa: E402
import test_elf_direct_verify as edv_t  # noqa: E402

MAX_STDIN = 1048576
EXEC_STACK = 1656000


def _derive_exec_contract(lib_acc_bytes: bytes) -> bytes:
    txt = lib_acc_bytes.decode("utf-8")
    idx = txt.rindex("\ncontract (")
    prefix = txt[:idx]
    return (
        prefix
        + f"\n\nexecutable {{\n    requires stdin.len <= {MAX_STDIN}\n"
        + f"    ensures stdout == f0(stdin)\n    stack({EXEC_STACK})\n}}\n"
    ).encode("utf-8")


def _wire(want_cid: str, tab_b: bytes, elf_b: bytes) -> bytes:
    wb = want_cid.encode("ascii")
    assert len(wb) == 52
    return wb + struct.pack("<I", len(tab_b)) + tab_b + elf_b


class TestElfDirectExec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_elfdirect_exec_")
        cls.tdp = Path(cls._td.name)
        os.environ["ODE_PROOF_CACHE"] = "0"

        cls.objs = {}
        cls.res = {}
        for arch, tag in (("x86_64", "x86"), ("arm64", "arm")):
            p = cls.tdp / f"elfdirect_{tag}.o"
            cls.objs[tag] = p
            cls.res[tag] = ode_audit.pack_verified(
                str(HERE / "elf_direct_exec.ode"), str(p),
                fn_name="elf_direct_filter", target=arch, verifier="both",
            )
            assert cls.res[tag]["verdict"] == "shown", cls.res[tag]
        assert cls.res["x86"]["contract_b32"] == cls.res["arm"]["contract_b32"]
        cls.order_a_cid = cls.res["x86"]["contract_b32"]

        elf_x86 = ode_audit.parse_elf64(cls.objs["x86"].read_bytes())
        order_a_bytes = elf_x86["by_name"][".accord"][0]["body"]
        orders_dir = cls.tdp / "orders"
        orders_dir.mkdir()
        (orders_dir / f"{cls.order_a_cid}.acc").write_bytes(order_a_bytes)
        cls.needs = ode_link.orders(orders_dir)
        cls.order_b = _derive_exec_contract(order_a_bytes)
        cls.order_b_path = cls.tdp / "carol_direct_exec.acc"
        cls.order_b_path.write_bytes(cls.order_b)

        cls.exes = {}
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [cls.order_a_cid], aud_r
            lib_a = ode_link.archive([cls.objs[tag].read_bytes()])
            exe_path = cls.tdp / f"ode-verify-{tag}"
            _, link_res = ode_link.link(
                lib_a, runner_a, cls.needs, cls.order_b, str(exe_path), verifier="both",
            )
            assert link_res["verdict"] == "shown", link_res
            cls.exes[tag] = exe_path

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_01_both_isas_standalone_zero_libc_et_exec_verified(self):
        cids = {}
        for tag in ("x86", "arm"):
            exe = self.exes[tag]
            self.assertTrue(exe.exists())
            aud = ode_exec.audit_executable(
                str(exe), expect_ocl_path=str(self.order_b_path), verifier="both",
            )
            self.assertEqual(aud["verdict"], "shown", (tag, aud))
            self.assertEqual(aud["coverage"]["code_bytes"], aud["coverage"]["text_bytes"])
            self.assertTrue(aud["verifiers"]["odeverify"]["ok"])
            self.assertTrue(aud["verifiers"]["verify2"]["ok"])
            cids[tag] = aud["contract_b32"]

            raw = bytearray(exe.read_bytes())
            elf = ode_exec.parse_elf64_exec(bytes(raw))
            tsec = elf["by_name"][".text"][0]
            raw[tsec["offset"]] ^= 0x01
            bad_bin = self.tdp / f"mut_{tag}"
            bad_bin.write_bytes(raw)
            bad_aud = ode_exec.audit_executable(
                str(bad_bin), expect_ocl_path=str(self.order_b_path), verifier="both",
            )
            self.assertNotEqual(bad_aud["verdict"], "shown", bad_aud)
        self.assertEqual(cids["x86"], cids["arm"])

    def test_02_live_zero_sidecar_verification_of_real_compiled_objects(self):
        if platform.system() != "Linux":
            self.skipTest("live ELF64 Linux execution requires Linux")
        host = platform.machine().lower()
        tag = "x86" if host in ("x86_64", "amd64") else "arm"
        exe = self.exes[tag]

        def run(payload: bytes) -> bytes:
            r = subprocess.run([str(exe)], input=payload, capture_output=True, check=True)
            return r.stdout

        x86_tab = (ROOT / "core" / "x86.tab").read_bytes()
        arm_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()

        # 1. Real compiled x86-64 `.o` -> ZERO sidecar proof_buf -> b"1\n"!
        real_x86, real_x86_cid, real_x86_toff = ecv_t._pack_real_demo(self.tdp, "x86_64")
        self.assertEqual(run(_wire(real_x86_cid, x86_tab, real_x86)), b"1\n")

        # 1b. 1-byte flip in real x86-64 `.text` -> b"0\n"!
        bad_x86 = bytearray(real_x86)
        bad_x86[real_x86_toff + 3] ^= 1
        self.assertEqual(run(_wire(real_x86_cid, x86_tab, bytes(bad_x86))), b"0\n")

        # 2. Real compiled AArch64 `.o` -> ZERO sidecar proof_buf -> b"1\n"!
        real_arm, real_arm_cid, real_arm_toff = ecv_t._pack_real_demo(self.tdp, "arm64")
        self.assertEqual(run(_wire(real_arm_cid, arm_tab, real_arm)), b"1\n")

        # 2b. 1-byte flip in real AArch64 `.text` -> b"0\n"!
        bad_arm = bytearray(real_arm)
        bad_arm[real_arm_toff + 1] ^= 1
        self.assertEqual(run(_wire(real_arm_cid, arm_tab, bytes(bad_arm))), b"0\n")

        # 2c. REAL unmodified `ode_audit.pack_verified`-compiled BRANCHING `.o` with symbolic
        #     `x: vartime u64 in 0..100` & native `Core.lean` `d`/`q` Farkas proof (BOTH ISAs!) -> b"1\n"!
        br_x86, br_x86_cid, br_x86_toff = edv_t._pack_real_branch(self.tdp, "x86_64")
        self.assertEqual(run(_wire(br_x86_cid, x86_tab, br_x86)), b"1\n")
        bad_br_x86 = bytearray(br_x86)
        bad_br_x86[br_x86_toff + 3] = 50
        self.assertEqual(run(_wire(br_x86_cid, x86_tab, bytes(bad_br_x86))), b"0\n")

        br_arm, br_arm_cid, _ = edv_t._pack_real_branch(self.tdp, "arm64")
        self.assertEqual(run(_wire(br_arm_cid, arm_tab, br_arm)), b"1\n")

        # 2d. Gap #2: REAL `ode_audit.pack_verified`-compiled ARITHMETIC + BRANCHING `.o`
        #     (`let y = x + 5; if y >= 200 { return 99 } return 42`) on BOTH ISAs -> b"1\n",
        #     tampered `add +5 -> +120` -> b"0\n"!
        ba_x86, ba_x86_cid, ba_x86_toff = edv_t._pack_real_branch_arith(self.tdp, "x86_64")
        self.assertEqual(run(_wire(ba_x86_cid, x86_tab, ba_x86)), b"1\n")
        bad_ba_x86 = bytearray(ba_x86)
        bad_ba_x86[ba_x86_toff + 6] = 120
        self.assertEqual(run(_wire(ba_x86_cid, x86_tab, bytes(bad_ba_x86))), b"0\n")

        ba_arm, ba_arm_cid, ba_arm_toff = edv_t._pack_real_branch_arith(self.tdp, "arm64")
        self.assertEqual(run(_wire(ba_arm_cid, arm_tab, ba_arm)), b"1\n")
        bad_ba_arm = bytearray(ba_arm)
        bad_ba_arm[ba_arm_toff + 2] ^= 0x02
        self.assertEqual(run(_wire(ba_arm_cid, arm_tab, bytes(bad_ba_arm))), b"0\n")

        # 2e. Gap #3: REAL `ode_audit.pack_verified`-compiled 2-PARAM `add` + BRANCHING `.o`
        #     (`let z = x + y; if z >= 200 { return 99 } return 42`) on BOTH ISAs -> b"1\n",
        #     tampered `cmp 200 -> 100 / 72` -> b"0\n"!
        b2_x86, b2_x86_cid, b2_x86_toff = edv_t._pack_real_branch_add2(self.tdp, "x86_64")
        self.assertEqual(run(_wire(b2_x86_cid, x86_tab, b2_x86)), b"1\n")
        bad_b2_x86 = bytearray(b2_x86)
        bad_b2_x86[b2_x86_toff + 9] = 100
        self.assertEqual(run(_wire(b2_x86_cid, x86_tab, bytes(bad_b2_x86))), b"0\n")

        b2_arm, b2_arm_cid, b2_arm_toff = edv_t._pack_real_branch_add2(self.tdp, "arm64")
        self.assertEqual(run(_wire(b2_arm_cid, arm_tab, b2_arm)), b"1\n")
        bad_b2_arm = bytearray(b2_arm)
        bad_b2_arm[b2_arm_toff + 6] ^= 0x02
        self.assertEqual(run(_wire(b2_arm_cid, arm_tab, bytes(bad_b2_arm))), b"0\n")

        # 2f. Gap #4: REAL `ode_audit.pack_verified`-compiled FOR-LOOP `.o` (`count_loop`,
        #     `ensures result == n`) on BOTH ISAs -> b"1\n", tampered loop step -> b"0\n"!
        lp_x86, lp_x86_cid, lp_x86_toff = edv_t._pack_real_count_loop(self.tdp, "x86_64")
        self.assertEqual(run(_wire(lp_x86_cid, x86_tab, lp_x86)), b"1\n")
        bad_lp_x86 = bytearray(lp_x86)
        bad_lp_x86[lp_x86_toff + 22] = 2
        self.assertEqual(run(_wire(lp_x86_cid, x86_tab, bytes(bad_lp_x86))), b"0\n")

        lp_arm, lp_arm_cid, lp_arm_toff = edv_t._pack_real_count_loop(self.tdp, "arm64")
        self.assertEqual(run(_wire(lp_arm_cid, arm_tab, lp_arm)), b"1\n")
        bad_lp_arm = bytearray(lp_arm)
        bad_lp_arm[lp_arm_toff + 17] = 0x09
        self.assertEqual(run(_wire(lp_arm_cid, arm_tab, bytes(bad_lp_arm))), b"0\n")

        # 3. Wrong Carol `want` CID -> b"0\n"!
        wrong_cid = ("a" if real_x86_cid[0] != "a" else "b") + real_x86_cid[1:]
        self.assertEqual(run(_wire(wrong_cid, x86_tab, real_x86)), b"0\n")
        self.assertEqual(run(b"too short"), b"0\n")


if __name__ == "__main__":
    unittest.main()
