"""End-to-end dual-ISA standalone zero-libc executable verification of `./ode-arm64-gate`
(`2 >> 1` twin of `test_x86_obj_exec.py`, reading raw `arm64/arm64.tab` from stdin):
wraps `arm64_obj_gate` (ELF64 + BLAKE3-256 contract-ID binding + `.accord` syntax +
live 254-bit Farkas `q` proofs + live `arm64.tab` `.text` decode) into a static
zero-libc Linux `ET_EXEC` binary via Bob-first `ode_exec_prove.filter_runner` +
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
EXEC_STACK = 1608000


def _derive_exec_contract(lib_acc_bytes: bytes) -> bytes:
    txt = lib_acc_bytes.decode("utf-8")
    idx = txt.rindex("\ncontract (")
    prefix = txt[:idx]
    return (
        prefix
        + f"\n\nexecutable {{\n    requires stdin.len <= {MAX_STDIN}\n"
        + f"    ensures stdout == f0(stdin)\n    stack({EXEC_STACK})\n}}\n"
    ).encode("utf-8")


class TestArm64ObjExec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_a64obj_exec_")
        cls.tdp = Path(cls._td.name)
        os.environ["ODE_PROOF_CACHE"] = "0"

        cls.objs = {}
        cls.res = {}
        for arch, tag in (("x86_64", "x86"), ("arm64", "arm")):
            p = cls.tdp / f"a64obj_{tag}.o"
            cls.objs[tag] = p
            cls.res[tag] = ode_audit.pack_verified(
                str(HERE / "arm64_obj_exec.ode"), str(p),
                fn_name="arm64_obj_filter", target=arch, verifier="both",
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
        cls.order_b_path = cls.tdp / "carol_arm64_obj_gate.acc"
        cls.order_b_path.write_bytes(cls.order_b)

        cls.exes = {}
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [cls.order_a_cid], aud_r
            lib_a = ode_link.archive([cls.objs[tag].read_bytes()])
            exe_path = cls.tdp / f"ode-arm64-gate-{tag}"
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
    def test_02_native_zero_libc_exec_verifies_real_arm64_object_and_all_4_layer_negatives(self):
        exe = str(self.exes["x86"])
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        dec_obj = self.tdp / "dec_a64.o"
        r_dec = ode_audit.pack_verified(
            str(HERE / "arm64_tab_decode.ode"), str(dec_obj),
            fn_name="arm64_decode_word", target="arm64", verifier="both",
        )
        self.assertEqual(r_dec["verdict"], "shown")
        cid_bytes = r_dec["contract_b32"].encode("ascii")
        dec_bytes = dec_obj.read_bytes()
        elf = ode_audit.parse_elf64(dec_bytes)
        tab_hdr = struct.pack("<I", len(raw_tab)) + raw_tab

        def run(want_b: bytes, obj_b: bytes):
            p = subprocess.run([exe], input=want_b + tab_hdr + obj_b, capture_output=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            return p.stdout

        # 1. Real AArch64 .o passes all 4 layers (ELF64 + BLAKE3 CID + .accord + Farkas q + live arm64.tab .text) -> "1\n"!
        self.assertEqual(run(cid_bytes, dec_bytes), b"1\n")

        # 2. Layer 1 negative: wrong contract ID -> "0\n"
        wrong_cid = (b"a" if cid_bytes[0:1] != b"a" else b"b") + cid_bytes[1:]
        self.assertEqual(run(wrong_cid, dec_bytes), b"0\n")

        # 3. Layer 2 cryptographic negative: forged syntactically valid `.accord` -> "0\n"!
        a_sec = elf["by_name"][".accord"][0]
        a_off, a_sz = a_sec["offset"], a_sec["size"]
        acc_txt = dec_bytes[a_off:a_off + a_sz].decode("utf-8")
        stk_pos = acc_txt.rindex("stack(") + 6
        forged_acc = bytearray(dec_bytes)
        forged_acc[a_off + stk_pos] = ord("9") if forged_acc[a_off + stk_pos] != ord("9") else ord("8")
        self.assertEqual(run(cid_bytes, bytes(forged_acc)), b"0\n")

        # 4. Layer 3 semantic negative: tampered `q ` Farkas multiplier -> "0\n"!
        p_sec = elf["by_name"][".accord.proof"][0]
        p_off, p_sz = p_sec["offset"], p_sec["size"]
        prf_txt = dec_bytes[p_off:p_off + p_sz].decode("utf-8")
        q_pos = prf_txt.index("\nq ") + 1
        bar_pos = prf_txt.index(" | ", q_pos) + 3
        bad_q = bytearray(dec_bytes)
        bad_q[p_off + bar_pos] = ord("9") if bad_q[p_off + bar_pos] != ord("9") else ord("8")
        self.assertEqual(run(cid_bytes, bytes(bad_q)), b"0\n")

        # 5. Layer 4 negative: invalid AArch64 word `0x00000000` in `.text` -> "0\n"!
        t_sec = elf["by_name"][".text"][0]
        bad_txt = bytearray(dec_bytes)
        bad_txt[t_sec["offset"] + 16:t_sec["offset"] + 20] = b"\x00\x00\x00\x00"
        self.assertEqual(run(cid_bytes, bytes(bad_txt)), b"0\n")


if __name__ == "__main__":
    unittest.main()
