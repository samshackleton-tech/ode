"""End-to-end dual-ISA standalone zero-libc executable verification of `./ode-cfg-verify`:
one static zero-libc Linux `ET_EXEC` binary verifying BOTH real x86-64 (`arch=62`,
raw `core/x86.tab`) and real AArch64 (`arch=183`, raw `arm64/arm64.tab`) machine
code across branches, backward loops, well-founded measure decreases, live 254-bit
Farkas dead-branch refutations, mid-instruction jump rejection, and constant-time
noninterference, built via Bob-first `ode_exec_prove.filter_runner` + Carol
zero-prover `ode_link.link`, dual-verified (`odeverify --exec` + `ode-verify2 --exec`)
on both x86-64 and AArch64, and executed directly on Linux x86-64 with zero libc,
zero Python, zero Rust, and zero Lean at runtime."""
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
import test_row  # noqa: E402

MAX_STDIN = 1048576
EXEC_STACK = 1290000


def _derive_exec_contract(lib_acc_bytes: bytes) -> bytes:
    txt = lib_acc_bytes.decode("utf-8")
    idx = txt.rindex("\ncontract (")
    prefix = txt[:idx]
    return (
        prefix
        + f"\n\nexecutable {{\n    requires stdin.len <= {MAX_STDIN}\n"
        + f"    ensures stdout == f0(stdin)\n    stack({EXEC_STACK})\n}}\n"
    ).encode("utf-8")


def _pbuf(clean_mask: int, loop_pc: int, dec_reg: int, pops: bytes, farkas: bytes = b"") -> bytes:
    return struct.pack("<4I", clean_mask, loop_pc, dec_reg, len(pops)) + pops + farkas


def _wire(arch: int, tab: bytes, code: bytes, pbuf: bytes) -> bytes:
    return struct.pack("<4I", arch, len(tab), len(code), len(pbuf)) + tab + code + pbuf


class TestCfgBothExec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_cfgboth_exec_")
        cls.tdp = Path(cls._td.name)
        os.environ["ODE_PROOF_CACHE"] = "0"

        cls.objs = {}
        cls.res = {}
        for arch, tag in (("x86_64", "x86"), ("arm64", "arm")):
            p = cls.tdp / f"cfgboth_{tag}.o"
            cls.objs[tag] = p
            cls.res[tag] = ode_audit.pack_verified(
                str(HERE / "cfg_both_exec.ode"), str(p),
                fn_name="cfg_both_filter", target=arch, verifier="both",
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
        cls.order_b_path = cls.tdp / "carol_cfg_verify.acc"
        cls.order_b_path.write_bytes(cls.order_b)

        cls.exes = {}
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [cls.order_a_cid], aud_r
            lib_a = ode_link.archive([cls.objs[tag].read_bytes()])
            exe_path = cls.tdp / f"ode-cfg-verify-{tag}"
            _, link_res = ode_link.link(
                lib_a, runner_a, cls.needs, cls.order_b, str(exe_path), verifier="both",
            )
            assert link_res["verdict"] == "shown", link_res
            cls.exes[tag] = exe_path

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_01_dual_isa_exec_audit_and_mutation_refusal(self):
        cids = {}
        for tag in ("x86", "arm"):
            aud = ode_exec.audit_executable(
                str(self.exes[tag]), expect_ocl_path=str(self.order_b_path), verifier="both",
            )
            self.assertEqual(aud["verdict"], "shown", aud)
            self.assertEqual(aud["coverage"]["code_bytes"], aud["coverage"]["text_bytes"])
            self.assertTrue(aud["verifiers"]["odeverify"]["ok"])
            self.assertTrue(aud["verifiers"]["verify2"]["ok"])
            cids[tag] = aud["contract_b32"]

            raw = bytearray(self.exes[tag].read_bytes())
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

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() == "x86_64", "native x86-64 Linux only")
    def test_02_native_zero_libc_exec_verifies_real_x86_and_arm64_cfgs(self):
        exe = str(self.exes["x86"])
        x86_tab = (ROOT / "core" / "x86.tab").read_bytes()
        a64_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}

        elf = ode_audit.parse_elf64(self.objs["x86"].read_bytes())
        prf_txt = elf["by_name"][".accord.proof"][0]["body"].decode("utf-8")
        good_farkas, n_grp = test_row._pack_stream_batches(test_row._extract_proof_groups(prf_txt)[:1])[0]
        self.assertGreater(n_grp, 0)

        def run(blob: bytes) -> bytes:
            p = subprocess.run([exe], input=blob, capture_output=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            return p.stdout

        # Real x86-64 sound Farkas dead branch (`cmp rax, rax; jne +8`) + reachable foreign-Farkas refusal + trace leak
        x86_self_dead = (
            bytes([0x48, 0x39, 0xC0, 0x75, 0x08, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 1)
            + bytes([0xC3, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 2) + bytes([0xC3])
        )
        x86_diamond = (
            bytes([0x48, 0x39, 0xC8, 0x74, 0x08, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 1)
            + bytes([0xC3, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 2) + bytes([0xC3])
        )
        self.assertEqual(run(_wire(62, x86_tab, x86_self_dead, _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), b"1\n")
        self.assertEqual(run(_wire(62, x86_tab, x86_self_dead, _pbuf(0b1, 999, 0, bytes([0, 1]), b""))), b"0\n")
        self.assertEqual(run(_wire(62, x86_tab, x86_diamond, _pbuf(0b11, 999, 0, bytes([1, 0]), good_farkas))), b"0\n")
        self.assertEqual(run(_wire(62, x86_tab, x86_diamond, _pbuf(0, 999, 0, bytes([1, 1])))), b"0\n")

        # Real AArch64 decreasing loop + non-decreasing loop refusal
        def asm(seq):
            return b"".join(arm64_word.encode(ways[mn], ops) for mn, ops in seq)

        a64_good_loop = asm([
            ("mov_ri", {"D": "x2", "I": 10}),
            ("mov_ri", {"D": "x3", "I": 1}),
            ("nop", {}),
            ("sub_rrr", {"D": "x2", "S": "x2", "P": "x3"}),
            ("b", {"I": -8}),
        ])
        a64_bad_loop = asm([
            ("mov_ri", {"D": "x2", "I": 10}),
            ("nop", {}),
            ("b", {"I": -4}),
        ])
        self.assertEqual(run(_wire(183, a64_tab, a64_good_loop, _pbuf(0, 2, 2, b""))), b"1\n")
        self.assertEqual(run(_wire(183, a64_tab, a64_bad_loop, _pbuf(0, 1, 2, b""))), b"0\n")


if __name__ == "__main__":
    unittest.main()
