"""End-to-end dual-ISA standalone zero-libc executable verification of `ode-proof-gate`:
wraps `proof_row_gate` (`bundle_gate` + `row` 254-bit Farkas verifier) into a
standalone static Linux `ET_EXEC` binary via Bob-first `ode_exec_prove.filter_runner`
+ Carol zero-prover `ode_link.link`, dual-verified (`odeverify --exec` +
`ode-verify2 --exec`) on both x86-64 and AArch64, and executed natively on Linux
x86-64 with zero libc, zero Python, zero Rust, and zero Lean at runtime."""
import os
import platform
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
EXEC_STACK = 1200128


def _derive_exec_contract(lib_acc_bytes: bytes) -> bytes:
    """Replace the library `contract (...) { ... }` tail with Carol's `executable { ... }` block."""
    txt = lib_acc_bytes.decode("utf-8")
    idx = txt.rindex("\ncontract (")
    prefix = txt[:idx]
    return (
        prefix
        + f"\n\nexecutable {{\n    requires stdin.len <= {MAX_STDIN}\n"
        + f"    ensures stdout == f0(stdin)\n    stack({EXEC_STACK})\n}}\n"
    ).encode("utf-8")


def _extract_proof_sec_from_exec(exe_path: Path) -> bytes:
    raw = exe_path.read_bytes()
    elf = ode_exec.parse_elf64_exec(raw)
    raw_pf = ode_audit.embedded_proof(elf)
    _, _, prf = ode_audit.split_proof_bundle(raw_pf)
    return prf


class TestProofRowExec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_prg_exec_")
        cls.tdp = Path(cls._td.name)
        os.environ["ODE_PROOF_CACHE"] = "0"

        # 1. Alice builds the pure-Ode library on BOTH x86-64 and AArch64.
        cls.objs = {}
        cls.res = {}
        for arch, tag in (("x86_64", "x86"), ("arm64", "arm")):
            p = cls.tdp / f"prg_{tag}.o"
            cls.objs[tag] = p
            cls.res[tag] = ode_audit.pack_verified(
                str(HERE / "proof_row_exec.ode"), str(p),
                fn_name="proof_row_filter", target=arch, verifier="both",
            )
            assert cls.res[tag]["verdict"] == "shown", cls.res[tag]
        assert cls.res["x86"]["contract_b32"] == cls.res["arm"]["contract_b32"]
        cls.order_a_cid = cls.res["x86"]["contract_b32"]

        # Extract canonical Order A (.acc) and derive Carol's executable Order B (.acc).
        elf_x86 = ode_audit.parse_elf64(cls.objs["x86"].read_bytes())
        order_a_bytes = elf_x86["by_name"][".accord"][0]["body"]
        orders_dir = cls.tdp / "orders"
        orders_dir.mkdir()
        (orders_dir / f"{cls.order_a_cid}.acc").write_bytes(order_a_bytes)
        cls.needs = ode_link.orders(orders_dir)
        cls.order_b = _derive_exec_contract(order_a_bytes)
        cls.order_b_path = cls.tdp / "carol_proof_gate.acc"
        cls.order_b_path.write_bytes(cls.order_b)

        # 2. Bob builds the zero-libc `_start` runner FIRST using ONLY Order A + Order B.
        cls.runners = {}
        cls.exes = {}
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [cls.order_a_cid], aud_r
            cls.runners[tag] = runner_a

            # 3. Carol links with zero compiler and zero prover into static zero-libc ET_EXEC!
            lib_a = ode_link.archive([cls.objs[tag].read_bytes()])
            exe_path = cls.tdp / f"ode-proof-gate-{tag}"
            _, link_res = ode_link.link(
                lib_a, runner_a, cls.needs, cls.order_b, str(exe_path), verifier="both",
            )
            assert link_res["verdict"] == "shown", link_res
            cls.exes[tag] = exe_path

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_00_match_spec_fns_disambiguates_identical_shapes_structurally(self):
        lib = (
            "spec fn a(x: nat) -> nat { x + 1 }\n"
            "spec fn b(x: nat) -> nat { x + 1 }\n"
            "spec fn top(x: nat) -> nat { a(x) + b(x) * 2 }\n"
            "contract (x: u64) -> u64 { ensures result == top(x) stack(0) }\n"
        )
        carol = (
            "spec fn f1(x: nat) -> nat { x + 1 }\n"
            "spec fn f2(x: nat) -> nat { x + 1 }\n"
            "spec fn f0(x: nat) -> nat { f2(x) + f1(x) * 2 }\n"
            "executable { requires stdin.len <= 16 ensures stdout == [0 for k in 0..1] stack(64) }\n"
        )
        rename, priv = ode_exec.match_spec_fns_to_carol(lib, carol, "lib0")
        self.assertEqual(rename, {"a": "f2", "b": "f1", "top": "f0"})
        self.assertEqual(priv, [])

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

            # 1-byte mutation in `.text` must be refused by both verifiers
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
    def test_02_native_zero_libc_exec_verifies_real_proof_bundle_and_negatives(self):
        exe = str(self.exes["x86"])
        # Pack a real compiled .o (`x86_tab_decode.o`) and feed its literal raw `.accord.proof` to `./ode-proof-gate`!
        dec_obj = self.tdp / "dec_x86.o"
        r_dec = ode_audit.pack_verified(
            str(HERE / "x86_tab_decode.ode"), str(dec_obj),
            fn_name="x86_decode_from_tab", target="x86_64", verifier="both",
        )
        self.assertEqual(r_dec["verdict"], "shown")
        sec_out = subprocess.check_output(["readelf", "-S", "-W", str(dec_obj)], text=True)
        raw_prf = None
        for ln in sec_out.splitlines():
            if " .accord.proof " in ln:
                p = ln.split()
                i = p.index(".accord.proof")
                off, sz = int(p[i + 3], 16), int(p[i + 4], 16)
                raw_prf = dec_obj.read_bytes()[off:off + sz]
        self.assertIsNotNone(raw_prf)

        # 1. Valid raw `.accord.proof` -> standalone zero-libc binary prints "1\n" and exits 0!
        p_ok = subprocess.run([exe], input=raw_prf, capture_output=True)
        self.assertEqual(p_ok.returncode, 0, p_ok.stderr)
        self.assertEqual(p_ok.stdout, b"1\n")

        # 2. Tampered `q` Farkas multiplier inside valid bundle -> prints "0\n" and exits 0!
        txt = raw_prf.decode("utf-8")
        q_pos = txt.index("\nq ") + 1
        bar_pos = txt.index(" | ", q_pos) + 3
        bad_q = bytearray(raw_prf)
        bad_q[bar_pos] = ord("9") if bad_q[bar_pos] != ord("9") else ord("8")
        p_badq = subprocess.run([exe], input=bytes(bad_q), capture_output=True)
        self.assertEqual(p_badq.returncode, 0)
        self.assertEqual(p_badq.stdout, b"0\n")

        # 3. Corrupted bundle header -> prints "0\n" and exits 0!
        p_hdr = subprocess.run([exe], input=b"XXXX" + raw_prf[4:], capture_output=True)
        self.assertEqual(p_hdr.returncode, 0)
        self.assertEqual(p_hdr.stdout, b"0\n")

        # 4. Oversized stdin (1,048,577 B > 1 MiB) -> fail-stop exit 1!
        p_ovf = subprocess.run([exe], input=b"a" * (MAX_STDIN + 1), capture_output=True)
        self.assertEqual(p_ovf.returncode, 1)


if __name__ == "__main__":
    unittest.main()
