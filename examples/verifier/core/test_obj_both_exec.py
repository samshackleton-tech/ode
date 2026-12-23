"""End-to-end dual-ISA standalone zero-libc executable verification of `./ode-obj-gate`:
one static zero-libc Linux `ET_EXEC` binary verifying BOTH x86-64 (`e_machine == 62`)
and AArch64 (`e_machine == 183`) compiled ELF64 `.o` files across all 4 layers
(ELF64 + BLAKE3-256 contract-ID binding + `.accord` syntax + live 254-bit Farkas `q`
proofs + full `.text` decode), built via Bob-first `ode_exec_prove.filter_runner` +
Carol zero-prover `ode_link.link`, dual-verified (`odeverify --exec` +
`ode-verify2 --exec`) on both x86-64 and AArch64, and executed directly on Linux
x86-64 with zero libc, zero Python, zero Rust, and zero Lean at runtime."""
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
for d in ("lang", "proof-core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import ode_exec  # noqa: E402
import ode_exec_prove  # noqa: E402
import ode_link  # noqa: E402

MAX_STDIN = 1048576
EXEC_STACK = 1610000


def _derive_exec_contract(lib_acc_bytes: bytes) -> bytes:
    txt = lib_acc_bytes.decode("utf-8")
    idx = txt.rindex("\ncontract (")
    prefix = txt[:idx]
    return (
        prefix
        + f"\n\nexecutable {{\n    requires stdin.len <= {MAX_STDIN}\n"
        + f"    ensures stdout == f0(stdin)\n    stack({EXEC_STACK})\n}}\n"
    ).encode("utf-8")


class TestObjBothExec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_bothobj_exec_")
        cls.tdp = Path(cls._td.name)
        os.environ["ODE_PROOF_CACHE"] = "0"

        cls.objs = {}
        cls.res = {}
        for arch, tag in (("x86_64", "x86"), ("arm64", "arm")):
            p = cls.tdp / f"bothobj_{tag}.o"
            cls.objs[tag] = p
            cls.res[tag] = ode_audit.pack_verified(
                str(HERE / "obj_both_exec.ode"), str(p),
                fn_name="obj_both_filter", target=arch, verifier="both",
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
        cls.order_b_path = cls.tdp / "carol_obj_gate.acc"
        cls.order_b_path.write_bytes(cls.order_b)

        cls.exes = {}
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [cls.order_a_cid], aud_r
            lib_a = ode_link.archive([cls.objs[tag].read_bytes()])
            exe_path = cls.tdp / f"ode-obj-gate-{tag}"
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
    def test_02_native_zero_libc_exec_verifies_both_x86_and_arm64_objects(self):
        exe = str(self.exes["x86"])
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        tab_hdr = struct.pack("<I", len(raw_tab)) + raw_tab
        dec_x86, dec_a64 = self.tdp / "dec_x86.o", self.tdp / "dec_a64.o"
        rx = ode_audit.pack_verified(
            str(HERE / "arm64_tab_decode.ode"), str(dec_x86),
            fn_name="arm64_decode_word", target="x86_64", verifier="both",
        )
        ra = ode_audit.pack_verified(
            str(HERE / "arm64_tab_decode.ode"), str(dec_a64),
            fn_name="arm64_decode_word", target="arm64", verifier="both",
        )
        self.assertEqual(rx["verdict"], "shown")
        self.assertEqual(ra["verdict"], "shown")
        self.assertEqual(rx["contract_b32"], ra["contract_b32"])
        cid_bytes = rx["contract_b32"].encode("ascii")

        def run(want_b: bytes, obj_b: bytes):
            p = subprocess.run([exe], input=want_b + tab_hdr + obj_b, capture_output=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            return p.stdout

        # 1. Real x86-64 .o passes all 4 layers + BLAKE3 CID + live Farkas proofs -> "1\n"!
        self.assertEqual(run(cid_bytes, dec_x86.read_bytes()), b"1\n")
        # 2. Real AArch64 .o passes all 4 layers + BLAKE3 CID + live Farkas proofs -> "1\n"!
        self.assertEqual(run(cid_bytes, dec_a64.read_bytes()), b"1\n")
        # 3. Unknown e_machine (RISC-V = 243) rejected -> "0\n"!
        bad_m = bytearray(dec_x86.read_bytes())
        bad_m[18] = 243
        bad_m[19] = 0
        self.assertEqual(run(cid_bytes, bytes(bad_m)), b"0\n")


if __name__ == "__main__":
    unittest.main()
