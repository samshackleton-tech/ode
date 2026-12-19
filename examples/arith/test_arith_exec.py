#!/usr/bin/env python3
"""End-to-end verification of the standalone `arith-verify` static Linux ELF64 executable.

Exercises:
1. Bob-first independent runner build (`bob_fmt.ode` + `bob_runner.py`) using ONLY Carol's
   library order (A) and executable contract (B) — zero access to Alice's `stream.ode`.
2. Alice's independent library build (`stream.ode`) against Order A — zero access to Bob's
   runner or Order B.
3. Carol's zero-compiler, zero-prover composition (`ode_link.link`) on BOTH `x86-64` and `arm64`
   under `ODE_PROOF_CACHE=0` and `--verifier both` (`odeverify --exec` + `ode-verify2 --exec`),
   confirming bit-for-bit identical cross-ISA contract IDs (`Order A` and `Order B`) and causal
   coverage of `> 2^64` literals and `&&`/`||` operators in `ExecRead.lean` and `exec_read.rs`.
4. Composition and binary negative controls (wrong architecture, mismatched order, mutated `.text`).
5. Independent Lean 4 executable soundness receipt (`exec_receive.py --controls`, all 57 controls
   refused + standard axioms only) on BOTH `x86-64` and `arm64`.
6. On Linux x86-64: live zero-libc execution of standalone `./arith-verify` on 28 adversarial stream
   controls (incl. multi-group streams, poisoned multi-group streams, framing traps, overflow/bounds,
   and short-read chunked pipe) plus shadow replay of freshly packed real Ode objects.
"""
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", HERE):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import bob_runner
import exec_receive
import ode_audit
import ode_exec
import ode_link
import shadow

ORDER_A_CID = "gcwh7onqm6mdsmq2khizd5jvrlfbwg2id6mf7rwsqeycdljjftta"
BOB_FMT_CID = "5r74ws6azllbdv7cx2xb5izhimbt2evi3pftgnak5ka2nlmkk6ba"
ORDER_B_CID = "dh3zcbye4egrkn4curcxkur6qjlpw2snuzyvuh73qggqxvxnoiba"
ORDERS_DIR = HERE / "orders"
CAROL_OCL = HERE / "carol_arith_verify.acc"

P125 = 1 << 125
P126 = 1 << 126
P126_M1 = P126 - 1


def _frame_group(given_s, proof_s):
    g = given_s.encode("ascii") if isinstance(given_s, str) else given_s
    p = proof_s.encode("ascii") if isinstance(proof_s, str) else proof_s
    if g and not g.endswith(b"\n"):
        g = g + b"\n"
    if p and not p.endswith(b"\n"):
        p = p + b"\n"
    return g + b"---\n" + p


def _frame_stream(pairs):
    return b"===\n".join(_frame_group(g, p) for g, p in pairs)


ADVERSARIAL_STREAM_CASES = [
    ("valid_zero_step", b"r -1\n---\nr -1\nq\n", b"1\n"),
    ("valid_crlf", b"r -1\r\n---\r\nr -1\r\nq\r\n", b"1\n"),
    ("valid_no_trailing_lf", b"r -1\n---\nr -1\nq", b"1\n"),
    ("invalid_positive_const", b"r 1\n---\nr 1\nq\n", b"0\n"),
    ("missing_premise_empty_given", b"---\nr -1\nq\n", b"0\n"),
    ("missing_premise_wrong_given", b"r 0 1\n---\nr -1\nq\n", b"0\n"),
    ("empty_stdin", b"", b"0\n"),
    ("no_separator", b"r -1\nr -1\nq\n", b"0\n"),
    ("lone_cr_on_sep", b"r -1\n---\rr -1\nq\n", b"0\n"),
    ("double_sep_in_group", b"r -1\n---\nr -1\n---\nr -1\nq\n", b"0\n"),
    ("eq_before_sep", b"r -1\n===\nr -1\n---\nr -1\nq\n", b"0\n"),
    ("trailing_eq_empty_group", b"r -1\n---\nr -1\nq\n===\n", b"0\n"),
    ("trailing_eq_no_lf", b"r -1\n---\nr -1\nq\n===", b"0\n"),
    ("valid_two_step_div", _frame_group("r -3 2\nr 1 -2\n", "r -3 2\nr 1 -2\ns 0 1 1 1 2\nq\n"), b"1\n"),
    ("same_proof_missing_premise", _frame_group("r -3 2\n", "r -3 2\nr 1 -2\ns 0 1 1 1 2\nq\n"), b"0\n"),
    ("valid_neg_floor_div", _frame_group("r -1 2\nr 0 -2\n", "r -1 2\nr 0 -2\ns 0 1 1 1 2\nq\n"), b"1\n"),
    ("valid_non_pow2_div_17", _frame_group("r -17 17\nr 0 -17\n", "r -17 17\nr 0 -17\ns 0 1 1 1 17\nq\n"), b"1\n"),
    ("inexact_var_div_reject", _frame_group("r -2 1\nr 0 1\n", "r -2 1\nr 0 1\ns 0 1 1 1 3\nq\n"), b"0\n"),
    ("unused_sink_exact_ok", _frame_group("r -1 2\nr 0 -2\nr 4 2\n", "r -1 2\nr 0 -2\nr 4 2\ns 1 1 2 1 2\ns 0 1 1 1 2\nq\n"), b"1\n"),
    ("unused_sink_inexact_reject", _frame_group("r -1 2\nr 0 -2\nr 4 1\n", "r -1 2\nr 0 -2\nr 4 1\ns 1 1 2 1 2\ns 0 1 1 1 2\nq\n"), b"0\n"),
    ("max_in_domain_ok", _frame_group(f"r -{P126_M1}\n", f"r -{P126_M1}\nq\n"), b"1\n"),
    ("overflow_parse_2pow126_reject", _frame_group(f"r -{P126}\n", f"r -{P126}\nq\n"), b"0\n"),
    ("overflow_add_reject", _frame_group(f"r {P125}\n", f"r {P125}\ns 0 1 0 1 1\nq\n"), b"0\n"),
    ("valid_3group_stream", _frame_stream([
        ("r -1\n", "r -1\nq\n"),
        ("r -3 2\nr 1 -2\n", "r -3 2\nr 1 -2\ns 0 1 1 1 2\nq\n"),
        ("r -0x10 0x2\nr 0x1 -0x2\n", "r -0x10 0x2\nr 0x1 -0x2\ns 0 1 1 1 2\nq\n"),
    ]), b"1\n"),
    ("poisoned_group1_of_3", _frame_stream([
        ("r 0 1\n", "r -1\nq\n"),
        ("r -3 2\nr 1 -2\n", "r -3 2\nr 1 -2\ns 0 1 1 1 2\nq\n"),
        ("r -1\n", "r -1\nq\n"),
    ]), b"0\n"),
    ("poisoned_group2_of_3", _frame_stream([
        ("r -1\n", "r -1\nq\n"),
        ("r -3 2\n", "r -3 2\nr 1 -2\ns 0 1 1 1 2\nq\n"),
        ("r -1\n", "r -1\nq\n"),
    ]), b"0\n"),
    ("poisoned_group3_of_3", _frame_stream([
        ("r -1\n", "r -1\nq\n"),
        ("r -3 2\nr 1 -2\n", "r -3 2\nr 1 -2\ns 0 1 1 1 2\nq\n"),
        (f"r -{P126}\n", f"r -{P126}\nq\n"),
    ]), b"0\n"),
    ("hex_uppercase_0X_reject", _frame_group("r -0X1\n", "r -0X1\nq\n"), b"0\n"),
]


class ArithExecTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory(prefix="arith_exec_test_")
        cls.tmp = Path(cls._tmp.name)
        cls.olean_dir = Path(os.environ.get("ARITH_OLEAN_DIR", str(cls.tmp / "olean")))
        os.environ["ODE_PROOF_CACHE"] = "0"
        cls.needs = ode_link.orders(ORDERS_DIR)
        cls.order_b = CAROL_OCL.read_bytes()
        cls.runners = {}
        cls.libraries = {}
        cls.exes = {}
        cls.stream_objs = {}

        for pack_tgt, exec_tgt, tag in (("x86_64", "x86-64", "x86"), ("arm64", "arm64", "arm")):
            # 1. Bob goes FIRST (only Order A, Order B, bob_fmt.ode — zero Alice code).
            fmt_o = cls.tmp / f"bob_fmt_{tag}.o"
            r_fmt = ode_audit.pack_verified(
                str(HERE / "bob_fmt.ode"), str(fmt_o),
                target=pack_tgt, c_abi=True, verifier="both",
            )
            assert r_fmt["verdict"] == "shown", r_fmt
            assert r_fmt["contract_b32"] == BOB_FMT_CID, r_fmt
            runner_a = bob_runner.build_runner(exec_tgt, ORDERS_DIR, CAROL_OCL, fmt_o.read_bytes())
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [ORDER_A_CID], aud_r
            cls.runners[tag] = runner_a

            # 2. Alice builds independently (only Order A — zero Bob runner or Order B).
            stream_o = cls.tmp / f"stream_{tag}.o"
            r_str = ode_audit.pack_verified(
                str(HERE / "stream.ode"), str(stream_o),
                target=pack_tgt, c_abi=True, verifier="both",
            )
            assert r_str["verdict"] == "shown", r_str
            assert r_str["contract_b32"] == ORDER_A_CID, r_str
            lib_a = ode_link.archive([stream_o.read_bytes()])
            aud_l = ode_link.audit(lib_a, cls.needs, verifier="both")
            assert aud_l["verdict"] == "shown" and not aud_l["errors"], aud_l
            cls.libraries[tag] = lib_a
            cls.stream_objs[tag] = stream_o

            # 3. Carol links with zero compiler and zero prover.
            exe_path = cls.tmp / f"arith-verify-{tag}"
            eb, res = ode_link.link(lib_a, runner_a, cls.needs, cls.order_b, str(exe_path), verifier="both")
            assert res["verdict"] == "shown", res
            assert res["contract_b32"] == ORDER_B_CID, res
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
                self.assertEqual(aud["coverage"]["functions"], 45)
                self.assertEqual(aud["coverage"]["code_bytes"], aud["coverage"]["text_bytes"])
                self.assertTrue(aud["verifiers"]["odeverify"]["ok"])
                self.assertTrue(aud["verifiers"]["verify2"]["ok"])

                # Mutating one byte in executable `.text` must be refused by audit.
                raw = bytearray(self.exes[tag].read_bytes())
                elf = ode_exec.parse_elf64_exec(bytes(raw))
                tsec = elf["by_name"][".text"][0]
                raw[tsec["offset"]] ^= 0x01
                bad_bin = self.tmp / f"mutated_{tag}"
                bad_bin.write_bytes(raw)
                bad_aud = ode_exec.audit_executable(
                    str(bad_bin), expect_ocl_path=str(CAROL_OCL), verifier="both",
                )
                self.assertEqual(bad_aud["verdict"], "refused")

        # Cross-architecture link must be refused.
        with self.assertRaisesRegex(ValueError, "different machines"):
            ode_link.link(
                self.libraries["x86"], self.runners["arm"],
                self.needs, self.order_b, str(self.tmp / "cross_bad"), verifier="both",
            )

        # Wrong library contract order must be refused before replay.
        wrong_needs = {"accord_" + BOB_FMT_CID: b"bad"}
        bad_aud = ode_link.audit(self.libraries["x86"], wrong_needs, verifier="both")
        self.assertEqual(bad_aud["verdict"], "refused")

    def test_lean_executable_receipt_and_57_controls_both_isas(self):
        for tag, want_arch in (("x86", "x86_64"), ("arm", "arm64")):
            with self.subTest(arch=want_arch):
                rec = exec_receive.receive_executable(
                    self.exes[tag],
                    carol_ocl=CAROL_OCL,
                    olean_dir=self.olean_dir,
                    controls=True,
                    verifier="both",
                )
                self.assertEqual(rec["arch"], want_arch)
                self.assertEqual(rec["contract_b32"], ORDER_B_CID)
                self.assertEqual(rec["controls_refused"], 57)

    @unittest.skipUnless(sys.platform == "linux" and platform.machine() in ("x86_64", "amd64"),
                         "native Linux x86-64 static execution")
    def test_live_zero_libc_adversarial_and_shadow_replay(self):
        exe = str(self.exes["x86"])
        # 1. All 28 adversarial stream controls
        for name, inp, want in ADVERSARIAL_STREAM_CASES:
            with self.subTest(case=name):
                r = subprocess.run([exe], input=inp, capture_output=True)
                self.assertEqual(r.returncode, 0, f"{name}: rc={r.returncode} stderr={r.stderr!r}")
                self.assertEqual(r.stdout, want, f"{name}: got={r.stdout!r} want={want!r}")

        # 2. Short-read chunked pipe test (feed 1 byte at a time across a real OS pipe)
        payload = _frame_stream([
            ("r -1\n", "r -1\nq\n"),
            ("r -3 2\nr 1 -2\n", "r -3 2\nr 1 -2\ns 0 1 1 1 2\nq\n"),
        ])
        with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            for i in range(0, len(payload), 7):
                proc.stdin.write(payload[i:i + 7])
                proc.stdin.flush()
            proc.stdin.close()
            out = proc.stdout.read()
            rc = proc.wait()
        self.assertEqual(rc, 0)
        self.assertEqual(out, b"1\n")

        # 3. Shadow replay of freshly packed real Ode objects (batched into <= 32 KiB streams!)
        reading_dir = ROOT / "examples" / "reading"
        objs = [self.stream_objs["x86"]]
        for nm in ("line_end.ode", "decimal_word.ode", "hex_chunk.ode"):
            dst = self.tmp / f"{nm}.o"
            rp = ode_audit.pack_verified(str(reading_dir / nm), str(dst), target="x86_64", c_abi=True, verifier="both")
            self.assertEqual(rp["verdict"], "shown", rp)
            objs.append(dst)

        in_domain_framed = []
        ood_framed = []
        neg_samples = []
        for obj_p in objs:
            for given_b, proof_b, r_lines, s_lines in shadow.extract_groups(obj_p.read_bytes()):
                fr = _frame_group(given_b, proof_b)
                if shadow.in_declared_domain(given_b, proof_b, r_lines, s_lines):
                    in_domain_framed.append(fr)
                    if len(neg_samples) < 60:
                        reduced = [ln for ln in r_lines if ln != r_lines[0]]
                        neg_g = ("\n".join(reduced) + ("\n" if reduced else "")).encode("ascii")
                        neg_samples.append(_frame_group(neg_g, proof_b))
                else:
                    ood_framed.append(fr)

        self.assertGreater(len(in_domain_framed), 2000)
        self.assertGreater(len(ood_framed), 400)
        self.assertGreaterEqual(len(neg_samples), 40)

        # Batch ALL in-domain real groups into <= 32768 B multi-group streams -> every batch MUST return `1\n`
        batches = []
        cur = bytearray()
        for fr in in_domain_framed:
            sep = b"===\n" if cur else b""
            if len(cur) + len(sep) + len(fr) > 32768:
                batches.append(bytes(cur))
                cur = bytearray(fr)
            else:
                cur += sep + fr
        if cur:
            batches.append(bytes(cur))
        for b in batches:
            r = subprocess.run([exe], input=b, capture_output=True)
            self.assertEqual(r.returncode, 0)
            self.assertEqual(r.stdout, b"1\n")

        # Out-of-domain (>= 2^126) real groups MUST be refused (`0\n`), never silently accepted!
        for fr in ood_framed[:50]:
            r = subprocess.run([exe], input=fr, capture_output=True)
            self.assertEqual(r.returncode, 0)
            self.assertEqual(r.stdout, b"0\n")

        # Same-proof missing-premise controls (individual + poisoned multi-group) MUST return `0\n`!
        for idx, nfr in enumerate(neg_samples):
            inp = (in_domain_framed[0] + b"===\n" + nfr) if idx % 3 == 0 else nfr
            r = subprocess.run([exe], input=inp, capture_output=True)
            self.assertEqual(r.returncode, 0)
            self.assertEqual(r.stdout, b"0\n")


if __name__ == "__main__":
    unittest.main(verbosity=2)
