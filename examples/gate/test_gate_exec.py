#!/usr/bin/env python3
"""End-to-end verification of the standalone zero-libc `gate-check` Linux ELF64 executable.

Exercises:
1. Bob-first independent runner build (`bob_copy_want.ode` + `bob_short.ode` + `bob_gate_runner.py`)
   using ONLY Carol's three library orders (`elf_gate`, `b3_hdr`, `b32_verdict`) and Carol's
   executable contract (`carol_gate_check.acc`) — zero access to Alice's `.ode` sources or `.o` binaries.
2. Alice's independent library builds (`elf_gate.ode`, `b3_hdr.ode`, `b32_verdict.ode`) against Carol's
   three library orders — zero access to Bob's runner or `carol_gate_check.acc`.
3. Carol's zero-compiler, zero-prover link (`ode_link.link`) on BOTH `x86-64` and `arm64` under
   `ODE_PROOF_CACHE=0` and `--verifier both` (`odeverify --exec` + `ode-verify2 --exec`), confirming
   identical cross-ISA contract IDs (`needs=none`, 65 functions, 100% `.text` byte coverage).
4. Composition and binary negative controls (wrong architecture, missing order, mutated `.text` byte).
5. Independent Lean 4 executable soundness receipt (`exec_receive.py --controls`, all 85 controls
   refused per ISA = 170 total, standard axioms `[propext, Classical.choice, Quot.sound]` only)
   on BOTH `x86-64` and `arm64`.
6. On Linux x86-64: live zero-libc execution of standalone `./gate-check-x86` on short inputs,
   all 10 freshly packed cross-ISA `.o` objects (including self-gating 869 KiB `b3_hdr_arm.o`)
   and their 10 wrong-CID controls, a chunked 13-byte short-read pipe, oversized stdin (> 1 MiB),
   and all 39 adversarial ELF64 / BLAKE3 / base-32 mutations from `shadow.build_adversarial_controls`.
"""
from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import threading
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", HERE):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import bob_gate_runner
import exec_receive
import ode_audit
import ode_exec
import ode_link
import shadow

ELF_GATE_CID = "jykkniea2e6hlo7gtllnb4tw3h2aw4ve2h6kkys6pdnhb4lqrm5q"
B3_HDR_CID = "vmjeadegal6dtgr54r7syvy5h6i2322vn37ymqdrtmkwjlbmhyoa"
B32_VERDICT_CID = "kwuaiz4fc7toygwfmtegzvr5ke6lteiwncsk4cs7o5evczxn7p7q"
BOB_COPY_CID = "elsqeu5mvlzv25dgdaudij7ktzlfebgkebqxuhagahlrbgbx64fa"
BOB_SHORT_CID = "3zu77msrznq5hzu33b6cqhkqvlvbc7ezhojy4lztz6j4yxcxg57a"
ORDER_B_CID = "ubcfijnhuvcfma7rs44bjyj6bgoi6yf4ioewgmxtafy4bjmyswpq"

ORDERS_DIR = HERE / "orders"
CAROL_OCL = HERE / "carol_gate_check.acc"


def _pack_one(src_name, out_path, pack_tgt, expected_cid):
    res = ode_audit.pack_verified(
        str(HERE / src_name), str(out_path),
        target=pack_tgt, c_abi=True, verifier="both",
    )
    assert res["verdict"] == "shown", (src_name, pack_tgt, res)
    assert res["contract_b32"] == expected_cid, (src_name, pack_tgt, res["contract_b32"], expected_cid)
    return out_path, res


def _flip_first_char(cid):
    return ("b" if cid[0] != "b" else "c") + cid[1:]


class GateExecTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory(prefix="gate_exec_test_")
        cls.tmp = Path(cls._tmp.name)
        os.environ["ODE_PROOF_CACHE"] = "0"
        all_orders = ode_link.orders(ORDERS_DIR)
        cls.needs = {f"accord_{cid}": all_orders[f"accord_{cid}"] for cid in bob_gate_runner.REQUIRED_CIDS}
        cls.order_b = CAROL_OCL.read_bytes()
        cls.runners = {}
        cls.libraries = {}
        cls.exes = {}
        cls.objs = {}

        # Pack all 10 independent objects (Bob helpers + Alice libraries across x86-64 & arm64)
        # in parallel, cold (`ODE_PROOF_CACHE=0`, `--verifier both`).
        specs = []
        for pack_tgt, tag in (("x86_64", "x86"), ("arm64", "arm")):
            specs.extend([
                (f"b3_hdr_{tag}", "b3_hdr.ode", cls.tmp / f"b3_hdr_{tag}.o", pack_tgt, B3_HDR_CID),
                (f"elf_gate_{tag}", "elf_gate.ode", cls.tmp / f"elf_gate_{tag}.o", pack_tgt, ELF_GATE_CID),
                (f"b32_verdict_{tag}", "b32_verdict.ode", cls.tmp / f"b32_verdict_{tag}.o", pack_tgt, B32_VERDICT_CID),
                (f"bob_copy_{tag}", "bob_copy_want.ode", cls.tmp / f"bob_copy_{tag}.o", pack_tgt, BOB_COPY_CID),
                (f"bob_short_{tag}", "bob_short.ode", cls.tmp / f"bob_short_{tag}.o", pack_tgt, BOB_SHORT_CID),
            ])
        with ProcessPoolExecutor(max_workers=4) as pool:
            futs = {
                key: (cid, pool.submit(_pack_one, src, out_p, tgt, cid))
                for key, src, out_p, tgt, cid in specs
            }
            for key, (cid, fut) in futs.items():
                out_p, res = fut.result()
                cls.objs[key] = (out_p, cid, res)

        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            # 1. Bob goes FIRST (only Carol's 3 orders, carol_gate_check.acc, and Bob's 2 helpers).
            runner_a = bob_gate_runner.build_runner(
                exec_tgt, ORDERS_DIR, CAROL_OCL,
                cls.objs[f"bob_copy_{tag}"][0].read_bytes(),
                cls.objs[f"bob_short_{tag}"][0].read_bytes(),
            )
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], (tag, aud_r)
            assert set(aud_r["requires"]) == set(bob_gate_runner.REQUIRED_CIDS), (tag, aud_r["requires"])
            cls.runners[tag] = runner_a

            # 2. Alice delivers her 3 verified libraries independently.
            lib_a = ode_link.archive([
                cls.objs[f"elf_gate_{tag}"][0].read_bytes(),
                cls.objs[f"b3_hdr_{tag}"][0].read_bytes(),
                cls.objs[f"b32_verdict_{tag}"][0].read_bytes(),
            ])
            aud_l = ode_link.audit(lib_a, cls.needs, verifier="both")
            assert aud_l["verdict"] == "shown" and not aud_l["errors"], (tag, aud_l)
            cls.libraries[tag] = lib_a

            # 3. Carol links with zero compiler and zero prover.
            exe_path = cls.tmp / f"gate-check-{tag}"
            _, res = ode_link.link(lib_a, runner_a, cls.needs, cls.order_b, str(exe_path), verifier="both")
            assert res["verdict"] == "shown", (tag, res)
            assert res["contract_b32"] == ORDER_B_CID, (tag, res)
            cls.exes[tag] = exe_path

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def test_cross_isa_standalone_audit_and_composition_controls(self):
        for tag in ("x86", "arm"):
            with self.subTest(arch=tag):
                aud = ode_exec.audit_executable(
                    str(self.exes[tag]), expect_ocl_path=str(CAROL_OCL), verifier="both",
                )
                self.assertEqual(aud["verdict"], "shown", aud)
                self.assertEqual(aud["contract_b32"], ORDER_B_CID)
                self.assertEqual(aud["coverage"]["functions"], 65)
                self.assertEqual(aud["coverage"]["code_bytes"], aud["coverage"]["text_bytes"])
                self.assertTrue(aud["verifiers"]["odeverify"]["ok"])
                self.assertTrue(aud["verifiers"]["verify2"]["ok"])

        # Negative control 1: cross-ISA link mismatch (x86 library + arm runner) must be refused.
        with self.assertRaises(Exception):
            ode_link.link(
                self.libraries["x86"], self.runners["arm"], self.needs, self.order_b,
                str(self.tmp / "bad_arch_link"), verifier="both",
            )

        # Negative control 2: missing required order in library archive must be refused.
        partial_lib = ode_link.archive([
            self.objs["elf_gate_x86"][0].read_bytes(),
            self.objs["b32_verdict_x86"][0].read_bytes(),
        ])
        with self.assertRaises(Exception):
            ode_link.link(
                partial_lib, self.runners["x86"], self.needs, self.order_b,
                str(self.tmp / "missing_order_link"), verifier="both",
            )

        # Negative control 3: mutating one `.text` byte in each linked executable must be refused by both verifiers.
        for tag in ("x86", "arm"):
            with self.subTest(mutated_text=tag):
                raw = bytearray(self.exes[tag].read_bytes())
                elf = ode_exec.parse_elf64_exec(bytes(raw))
                text_sec = elf["by_name"][".text"][0]
                pos = text_sec["offset"] + 8
                raw[pos] ^= 0xFF
                mut_path = self.tmp / f"gate-check-{tag}-mut"
                mut_path.write_bytes(bytes(raw))
                aud = ode_exec.audit_executable(
                    str(mut_path), expect_ocl_path=str(CAROL_OCL), verifier="both",
                )
                self.assertNotEqual(aud["verdict"], "shown")
                self.assertFalse(any(v.get("ok") for v in aud["verifiers"].values()))

    def test_lean_executable_receipt_and_all_170_controls(self):
        for tag in ("x86", "arm"):
            with self.subTest(arch=tag):
                rec = exec_receive.receive_executable(
                    self.exes[tag], carol_ocl=CAROL_OCL, controls=True, verifier="both",
                )
                self.assertEqual(rec["contract_b32"], ORDER_B_CID)
                self.assertEqual(rec["controls_refused"], 85)
                self.assertEqual(rec["coverage"]["functions"], 65)

    @unittest.skipUnless(
        platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64"),
        "native static Linux x86-64 execution runs on Linux x86-64 hosts",
    )
    def test_live_native_zero_libc_gate_check(self):
        exe = str(self.exes["x86"])
        os.chmod(exe, 0o755)

        def run_bin(payload):
            r = subprocess.run([exe], input=payload, capture_output=True)
            self.assertEqual(r.returncode, 0, f"exit={r.returncode} stderr={r.stderr!r}")
            self.assertEqual(r.stderr, b"")
            return r.stdout

        # 1. Short inputs (< 52 bytes) -> "0\n"
        for short in (b"", b"a", b"a" * 51):
            self.assertEqual(run_bin(short), b"0\n", len(short))

        # 2. All 10 freshly packed real cross-ISA objects -> "1\n" on exact CID, "0\n" on flipped CID
        for key, (obj_p, cid, _) in sorted(self.objs.items()):
            raw = obj_p.read_bytes()
            self.assertLessEqual(52 + len(raw), 1048576, f"{key} exceeds 1 MiB test limit")
            self.assertEqual(run_bin(cid.encode("ascii") + raw), b"1\n", f"accepted {key}")
            self.assertEqual(run_bin(_flip_first_char(cid).encode("ascii") + raw), b"0\n", f"wrong CID {key}")

        # 3. Chunked 13-byte short-read pipe on 397 KiB elf_gate_x86.o -> "1\n"
        eg_raw = self.objs["elf_gate_x86"][0].read_bytes()
        payload = ELF_GATE_CID.encode("ascii") + eg_raw
        proc = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        def feed():
            for i in range(0, len(payload), 13):
                proc.stdin.write(payload[i:i + 13])
                proc.stdin.flush()
            proc.stdin.close()
        t = threading.Thread(target=feed)
        t.start()
        out = proc.stdout.read()
        err = proc.stderr.read()
        proc.stdout.close()
        proc.stderr.close()
        proc.wait()
        t.join()
        self.assertEqual(proc.returncode, 0)
        self.assertEqual(err, b"")
        self.assertEqual(out, b"1\n")

        # 4. Exact 1 MiB (1048576 B) -> clean "0\n"; oversized stdin (1048577 B) -> fail-stop exit 1
        self.assertEqual(run_bin(b"a" * 1048576), b"0\n")
        r_big = subprocess.run([exe], input=b"a" * 1048577, capture_output=True)
        self.assertEqual(r_big.returncode, 1)
        self.assertEqual(r_big.stdout, b"")

        # 5. All 39 adversarial ELF64 / BLAKE3 / base-32 mutations -> "0\n"
        controls = shadow.build_adversarial_controls(eg_raw, ELF_GATE_CID)
        self.assertGreaterEqual(len(controls), 39)
        for name, mutated_elf, want in controls:
            with self.subTest(control=name):
                self.assertEqual(run_bin(want.encode("ascii") + mutated_elf), b"0\n", f"accepted {name}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
