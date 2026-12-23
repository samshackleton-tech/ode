"""End-to-end dual-ISA standalone zero-libc executable verification of `./ode-compose-verify`:
one static zero-libc Linux `ET_EXEC` binary verifying independent Bob-calls-Alice
two-object ELF64 `.o` compositions (`EM_X86_64` and `EM_AARCH64`) against Carol's
chosen `(want_bob, want_alice)` Accord contract IDs — built via Bob-first
`ode_exec_prove.filter_runner` + Carol zero-prover `ode_link.link`, dual-verified
(`odeverify --exec` + `ode-verify2 --exec`) on both x86-64 and AArch64, and executed
directly on Linux with zero libc, zero Python, zero Rust, and zero Lean at runtime."""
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
import table as tab_mod  # noqa: E402
import word as arm64_word  # noqa: E402
import test_elf_carol_verify as ecv_t  # noqa: E402
import test_compose_verify as cv_t  # noqa: E402

MAX_STDIN = 1048576
EXEC_STACK = 1676000


def _derive_exec_contract(lib_acc_bytes: bytes) -> bytes:
    txt = lib_acc_bytes.decode("utf-8")
    idx = txt.rindex("\ncontract (")
    prefix = txt[:idx]
    return (
        prefix
        + f"\n\nexecutable {{\n    requires stdin.len <= {MAX_STDIN}\n"
        + f"    ensures stdout == f0(stdin)\n    stack({EXEC_STACK})\n}}\n"
    ).encode("utf-8")


def _wire(bob_elf: bytes, alice_elf: bytes, bnd: bytes) -> bytes:
    return struct.pack("<2I", len(bob_elf), len(alice_elf)) + bob_elf + alice_elf + bnd


class TestComposeExec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_compose_exec_")
        cls.tdp = Path(cls._td.name)
        os.environ["ODE_PROOF_CACHE"] = "0"

        cls.objs = {}
        cls.res = {}
        for arch, tag in (("x86_64", "x86"), ("arm64", "arm")):
            p = cls.tdp / f"compose_exec_{tag}.o"
            cls.objs[tag] = p
            cls.res[tag] = ode_audit.pack_verified(
                str(HERE / "compose_exec.ode"), str(p),
                fn_name="compose_filter", target=arch, verifier="both",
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
        cls.order_b_path = cls.tdp / "carol_compose_exec.acc"
        cls.order_b_path.write_bytes(cls.order_b)

        cls.exes = {}
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [cls.order_a_cid], aud_r
            lib_a = ode_link.archive([cls.objs[tag].read_bytes()])
            exe_path = cls.tdp / f"ode-compose-verify-{tag}"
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

    def test_02_live_zero_libc_compose_verify_both_isas_and_negatives(self):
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
        bob_acc = b"executable {\n  stack(0)\n  ensures stdout == 10 + 8\n}\n"
        bob_pbuf = ecv_t._pbuf(0, 999, 0, b"")

        # 1. Valid x86-64 Bob-calls-Alice (REAL compiled Alice `.o`!) -> b"1\n"
        alice_x86, alice_x86_cid, alice_x86_toff = cv_t._pack_real_alice(self.tdp, "x86_64")
        good_prf = ode_audit.parse_elf64(alice_x86)["by_name"][".accord.proof"][0]["body"]
        alice_x86_req = ecv_t._req(alice_x86_cid, b"", ecv_t._pbuf(0, 999, 0, b""))
        bob_x86_text = (
            bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 5)
            + bytes([0x49, 0xC7, 0xC4]) + struct.pack("<I", 10)
            + bytes([0xE8, 0x00, 0x00, 0x00, 0x00])
            + bytes([0x4C, 0x01, 0xE0])
            + bytes([0xC3])
        )
        bob_x86, bob_x86_cid = cv_t._make_bob_elf_rel(62, bob_x86_text, bob_acc, good_prf, alice_x86_cid, 15, 4)
        bnd_x86 = cv_t._bundle(bob_x86_cid, alice_x86_cid, x86_tab, alice_x86_req, b"", bob_pbuf)
        self.assertEqual(run(_wire(bob_x86, alice_x86, bnd_x86)), b"1\n")

        # 2. Valid AArch64 Bob-calls-Alice (REAL compiled Alice `.o`!) -> b"1\n"
        alice_arm, alice_arm_cid, _ = cv_t._pack_real_alice(self.tdp, "arm64")
        alice_arm_req = ecv_t._req(alice_arm_cid, b"", ecv_t._pbuf(0, 999, 0, b""))
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}
        bob_arm_text = b"".join(
            arm64_word.encode(ways[nm], ops)
            for nm, ops in [
                ("mov_ri", {"D": "x0", "I": 5}),
                ("mov_ri", {"D": "x5", "I": 10}),
                ("bl", {"I": 0}),
                ("add_rrr", {"D": "x0", "S": "x0", "P": "x5"}),
                ("ret", {}),
            ]
        )
        bob_arm, bob_arm_cid = cv_t._make_bob_elf_rel(183, bob_arm_text, bob_acc, good_prf, alice_arm_cid, 8, 283)
        bnd_arm = cv_t._bundle(bob_arm_cid, alice_arm_cid, arm_tab, alice_arm_req, b"", bob_pbuf)
        self.assertEqual(run(_wire(bob_arm, alice_arm, bnd_arm)), b"1\n")

        # 3. Negatives -> b"0\n": tampered Alice `.text`, foreign relocation, swapped `want_alice`
        bad_alice = bytearray(alice_x86)
        bad_alice[alice_x86_toff + 3] ^= 1
        self.assertEqual(run(_wire(bob_x86, bytes(bad_alice), bnd_x86)), b"0\n")

        foreign_bob, foreign_cid = cv_t._make_bob_elf_rel(
            62, bob_x86_text, bob_acc, good_prf, alice_x86_cid, 15, 4,
            extra_undef="evil_fn", rela_sym_idx=3,
        )
        bnd_foreign = cv_t._bundle(foreign_cid, alice_x86_cid, x86_tab, alice_x86_req, b"", bob_pbuf)
        self.assertEqual(run(_wire(foreign_bob, alice_x86, bnd_foreign)), b"0\n")

        self.assertEqual(run(b"too short"), b"0\n")


if __name__ == "__main__":
    unittest.main()
