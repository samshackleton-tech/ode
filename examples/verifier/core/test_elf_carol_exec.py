"""End-to-end dual-ISA standalone zero-libc executable verification of `./ode-elf-verify`:
one static zero-libc Linux `ET_EXEC` binary running all 5 pure-Ode verification layers
(`elf_gate` + BLAKE3 `acc_cid_gate` + live 254-bit Farkas `proof_row_gate` +
`acc_eval_bridge` + `carol_fn_verify`) over BOTH x86-64 (`EM_X86_64`) and AArch64
(`EM_AARCH64`) compiled ELF64 `.o` files, built via Bob-first `ode_exec_prove.filter_runner`
+ Carol zero-prover `ode_link.link`, dual-verified (`odeverify --exec` + `ode-verify2 --exec`)
on both x86-64 and AArch64, and executed directly on Linux x86-64 with zero libc, zero
Python, zero Rust, and zero Lean at runtime."""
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
import test_elf_carol_verify as ecv_t  # noqa: E402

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


def _wire(tab_b: bytes, elf_b: bytes, req_b: bytes) -> bytes:
    return struct.pack("<2I", len(tab_b), len(elf_b)) + tab_b + elf_b + req_b


class TestElfCarolExec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_elfcarol_exec_")
        cls.tdp = Path(cls._td.name)
        os.environ["ODE_PROOF_CACHE"] = "0"

        cls.objs = {}
        cls.res = {}
        for arch, tag in (("x86_64", "x86"), ("arm64", "arm")):
            p = cls.tdp / f"elfcarol_{tag}.o"
            cls.objs[tag] = p
            cls.res[tag] = ode_audit.pack_verified(
                str(HERE / "elf_carol_exec.ode"), str(p),
                fn_name="elf_carol_filter", target=arch, verifier="both",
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
        cls.order_b_path = cls.tdp / "carol_elf_verify_exec.acc"
        cls.order_b_path.write_bytes(cls.order_b)

        cls.exes = {}
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [cls.order_a_cid], aud_r
            lib_a = ode_link.archive([cls.objs[tag].read_bytes()])
            exe_path = cls.tdp / f"ode-elf-verify-{tag}"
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
    def test_02_native_zero_libc_exec_verifies_5_layers_on_both_isas(self):
        exe = str(self.exes["x86"])
        x86_tab = (ROOT / "core" / "x86.tab").read_bytes()
        a64_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}

        small_obj = self.tdp / "small.o"
        r_sm = ode_audit.pack_verified(
            str(HERE / "arm64_tab_decode.ode"), str(small_obj),
            fn_name="arm64_decode_word", target="x86_64", verifier="both",
        )
        self.assertEqual(r_sm["verdict"], "shown")
        real_prf = ode_audit.parse_elf64(small_obj.read_bytes())["by_name"][".accord.proof"][0]["body"]
        good_farkas, n_grp = test_row._pack_stream_batches(
            test_row._extract_proof_groups(real_prf.decode("utf-8"))[:1]
        )[0]
        self.assertGreater(n_grp, 0)

        def run(blob: bytes) -> bytes:
            p = subprocess.run([exe], input=blob, capture_output=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            return p.stdout

        # x86-64 ELF64 `.o` -> `"1\n"` vs trace leak / foreign Farkas on reachable branch -> `"0\n"`
        acc_84 = b"executable {\n  stack(4096)\n  ensures stdout == (10 + 32) + (50 - 8)\n}\n"
        x86_text = (
            bytes([0x48, 0x39, 0xC0, 0x75, 0x08, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 84)
            + bytes([0xC3, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 99) + bytes([0xC3])
        )
        elf_x86, cid_84 = ecv_t._make_elf_rel(62, x86_text, acc_84, real_prf)
        elf_reach, _ = ecv_t._make_elf_rel(62, bytes([0x48, 0x39, 0xC8, 0x74, 0x08]) + x86_text[5:], acc_84, real_prf)
        req_ok = ecv_t._req(cid_84, b"", ecv_t._pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))
        req_leak = ecv_t._req(cid_84, b"", ecv_t._pbuf(0, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))
        req_fake = ecv_t._req(cid_84, b"", ecv_t._pbuf(0b11, 999, 0, bytes([0, 1]), good_farkas))
        self.assertEqual(run(_wire(x86_tab, elf_x86, req_ok)), b"1\n")
        self.assertEqual(run(_wire(x86_tab, elf_x86, req_leak)), b"0\n")
        self.assertEqual(run(_wire(x86_tab, elf_reach, req_fake)), b"0\n")

        # AArch64 ELF64 `.o` -> `"1\n"` vs off-by-one return-value mismatch -> `"0\n"`
        def asm_a64(seq):
            return b"".join(arm64_word.encode(ways[mn], ops) for mn, ops in seq)

        acc_with = b"executable {\n  stack(4096)\n  ensures stdout == (buf with [2: 77, 5: 84])[5]\n}\n"
        env_buf = ecv_t._env_entry("buf", 2, 0)
        a64_ok = asm_a64([("mov_ri", {"D": "x0", "I": 40}), ("mov_ri", {"D": "x1", "I": 44}), ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}), ("ret", {})])
        a64_bad = asm_a64([("mov_ri", {"D": "x0", "I": 40}), ("mov_ri", {"D": "x1", "I": 43}), ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}), ("ret", {})])
        elf_a64_ok, cid_w = ecv_t._make_elf_rel(183, a64_ok, acc_with, real_prf)
        elf_a64_bad, _ = ecv_t._make_elf_rel(183, a64_bad, acc_with, real_prf)
        req_w = ecv_t._req(cid_w, env_buf, ecv_t._pbuf(0, 999, 0, b""))
        self.assertEqual(run(_wire(a64_tab, elf_a64_ok, req_w)), b"1\n")
        self.assertEqual(run(_wire(a64_tab, elf_a64_bad, req_w)), b"0\n")

        # GENUINE `ode_audit.pack_verified`-compiled ELF64 `.o` files (BOTH x86-64 & AArch64!)
        # verified directly by standalone zero-libc `./ode-elf-verify` (`"1\n"` -> `"0\n"` on 1-byte `.text` flip)!
        for arch, tab_b, imm_delta in (
            ("x86_64", x86_tab, (3, -1)),
            ("arm64", a64_tab, (0, -0x20)),
        ):
            raw_o, cid_o, t_off = ecv_t._pack_real_demo(self.tdp, arch)
            req_o = ecv_t._req(cid_o, b"", ecv_t._pbuf(0, 999, 0, b""))
            self.assertEqual(run(_wire(tab_b, raw_o, req_o)), b"1\n", f"real {arch} .o failed")
            mut_o = bytearray(raw_o)
            mut_o[t_off + imm_delta[0]] = (mut_o[t_off + imm_delta[0]] + imm_delta[1]) & 0xFF
            self.assertEqual(run(_wire(tab_b, bytes(mut_o), req_o)), b"0\n", f"real {arch} flip not refused")


if __name__ == "__main__":
    unittest.main()
