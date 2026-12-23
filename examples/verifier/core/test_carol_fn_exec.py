"""End-to-end dual-ISA standalone zero-libc executable verification of `./ode-verify-carol`:
one static zero-libc Linux `ET_EXEC` binary that parses Carol's raw `.acc` text,
evaluates her `ensures stdout == E` postcondition (`acc_eval_bridge` + `seval_core`),
parses raw `core/x86.tab` or `arm64/arm64.tab`, decodes Alice's real x86-64 or AArch64
machine code, verifies all reachable CFG paths + live 254-bit Farkas dead-branch proofs
+ loop decreases + constant-time noninterference + exact postcondition equality, built
via Bob-first `ode_exec_prove.filter_runner` + Carol zero-prover `ode_link.link`,
dual-verified (`odeverify --exec` + `ode-verify2 --exec`) on both x86-64 and AArch64,
and executed directly on Linux x86-64 with zero libc, zero Python, zero Rust, and zero
Lean at runtime."""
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
EXEC_STACK = 1640000


def _derive_exec_contract(lib_acc_bytes: bytes) -> bytes:
    txt = lib_acc_bytes.decode("utf-8")
    idx = txt.rindex("\ncontract (")
    prefix = txt[:idx]
    return (
        prefix
        + f"\n\nexecutable {{\n    requires stdin.len <= {MAX_STDIN}\n"
        + f"    ensures stdout == f0(stdin)\n    stack({EXEC_STACK})\n}}\n"
    ).encode("utf-8")


def _env_entry(name: str, kind: int, lo: int, hi: int = 0) -> bytes:
    nb = name.encode("ascii")
    return bytes([len(nb)]) + nb.ljust(15, b"\x00") + struct.pack("<4I", kind, lo & 0xFFFFFFFF, hi & 0xFFFFFFFF, 0)


def _pbuf(clean_mask: int, loop_pc: int, dec_reg: int, pops: bytes, farkas: bytes = b"") -> bytes:
    return struct.pack("<4I", clean_mask, loop_pc, dec_reg, len(pops)) + pops + farkas


def _wire(carol_acc: str, tab_b: bytes, arch: int, env: bytes, code: bytes, pbuf: bytes) -> bytes:
    ab = carol_acc.encode("utf-8")
    bun = struct.pack("<4I", arch, len(env), len(code), len(pbuf)) + env + code + pbuf
    return struct.pack("<2I", len(ab), len(tab_b)) + ab + tab_b + bun


class TestCarolFnExec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_carolfn_exec_")
        cls.tdp = Path(cls._td.name)
        os.environ["ODE_PROOF_CACHE"] = "0"

        cls.objs = {}
        cls.res = {}
        for arch, tag in (("x86_64", "x86"), ("arm64", "arm")):
            p = cls.tdp / f"carolfn_{tag}.o"
            cls.objs[tag] = p
            cls.res[tag] = ode_audit.pack_verified(
                str(HERE / "carol_fn_exec.ode"), str(p),
                fn_name="carol_fn_filter", target=arch, verifier="both",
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
        cls.order_b_path = cls.tdp / "carol_fn_verify_exec.acc"
        cls.order_b_path.write_bytes(cls.order_b)

        cls.exes = {}
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [cls.order_a_cid], aud_r
            lib_a = ode_link.archive([cls.objs[tag].read_bytes()])
            exe_path = cls.tdp / f"ode-verify-carol-{tag}"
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
    def test_02_native_zero_libc_exec_verifies_carol_acc_on_both_isas(self):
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

        # x86-64: Carol `.acc` `(10 + 32) + (50 - 8) == 84` + Farkas dead branch -> `"1\n"` vs mismatch/leak -> `"0\n"`
        carol_84 = "executable {\n  stack(4096)\n  ensures stdout == (10 + 32) + (50 - 8)\n}\n"
        carol_126 = "executable {\n  stack(4096)\n  ensures stdout == (10 + 32) + 84\n}\n"
        x86_code = (
            bytes([0x48, 0x39, 0xC0, 0x75, 0x08, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 84)
            + bytes([0xC3, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 99) + bytes([0xC3])
        )
        x86_reach = bytes([0x48, 0x39, 0xC8, 0x74, 0x08]) + x86_code[5:]
        self.assertEqual(run(_wire(carol_84, x86_tab, 62, b"", x86_code, _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), b"1\n")
        self.assertEqual(run(_wire(carol_126, x86_tab, 62, b"", x86_code, _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), b"0\n")
        self.assertEqual(run(_wire(carol_84, x86_tab, 62, b"", x86_code, _pbuf(0b1, 999, 0, bytes([0, 1]), b""))), b"0\n")
        self.assertEqual(run(_wire(carol_84, x86_tab, 62, b"", x86_reach, _pbuf(0b11, 999, 0, bytes([0, 1]), good_farkas))), b"0\n")
        self.assertEqual(run(_wire(carol_84, x86_tab, 62, b"", x86_code, _pbuf(0, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), b"0\n")

        # AArch64: Carol `.acc` `(buf with [2: 77, 5: 84])[5]` + real AArch64 ALU -> `"1\n"` vs off-by-one -> `"0\n"`
        def asm_a64(seq):
            return b"".join(arm64_word.encode(ways[mn], ops) for mn, ops in seq)

        carol_with = "executable {\n  stack(4096)\n  ensures stdout == (buf with [2: 77, 5: 84])[5]\n}\n"
        env_buf = _env_entry("buf", 2, 0)
        a64_ok = asm_a64([("mov_ri", {"D": "x0", "I": 40}), ("mov_ri", {"D": "x1", "I": 44}), ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}), ("ret", {})])
        a64_bad = asm_a64([("mov_ri", {"D": "x0", "I": 40}), ("mov_ri", {"D": "x1", "I": 43}), ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}), ("ret", {})])
        self.assertEqual(run(_wire(carol_with, a64_tab, 183, env_buf, a64_ok, _pbuf(0, 999, 0, b""))), b"1\n")
        self.assertEqual(run(_wire(carol_with, a64_tab, 183, env_buf, a64_bad, _pbuf(0, 999, 0, b""))), b"0\n")


if __name__ == "__main__":
    unittest.main()
