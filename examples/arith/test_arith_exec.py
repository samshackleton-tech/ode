#!/usr/bin/env python3
"""The program `arith-verify`, from parts that are made apart.

Bob makes his part (`bob_fmt.ode`, `bob_runner.py`) from Carol's two contracts alone, before there is a function that keeps order A. Alice's (`stream.ode`)
is made from order A. Carol puts them together with no compiler and no prover, on both processors, and Lean says what the contract of the program means
(`ArithExec.lean`). On x86-64 Linux the program then runs: on 28 streams made to mislead it, on input in small pieces, and on the arithmetic of real proofs.
"""
from dataclasses import replace
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "examples", HERE):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import bob_runner
import ode_audit
import ode_link
import receipt
import shadow
from delivered import File

ORDER_A_CID = "p4pmfn4ghn4arfkzdy5d477mu6ydpz72ru463to4pxgcrcui5cza"
BOB_FMT_CID = "3engftohxh7zfn5s2nupiwq2pylspt72z3ekv3ridrtya67dstaq"
ORDER_B_CID = "mhrvnwqhl7lmuuwaohlftsx2da66q6w5jnjacxmmvq7spgkwv4ta"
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
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        cls.tmp = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="arith_exec_test_")))
        cls.runners, cls.stream_objs, cls.exes = {}, {}, {}
        for tag, arch, target in (("x86", "x86_64", "x86-64"), ("arm", "arm64", "arm64")):
            # Bob, from the two contracts and his own formatter.
            fmt = cls.pack("bob_fmt.ode", tag, arch, BOB_FMT_CID)
            runner = bob_runner.build_runner(target, fmt.read_bytes()).bytes()
            res = ode_audit.audit(runner, ORDER_B_CID, requires=bob_runner.NEEDS.values(), verifier="both")
            assert (res["verdict"], res.get("requires")) == (None, [ORDER_A_CID]), res
            cls.runners[tag] = runner
            # Alice, from order A.
            cls.stream_objs[tag] = cls.pack("stream.ode", tag, arch, ORDER_A_CID)
            # Carol.
            cls.exes[tag] = cls.tmp / f"arith-verify-{tag}"
            res = ode_link.join([runner, cls.stream_objs[tag].read_bytes()], cls.exes[tag])
            assert (res["verdict"], res["contract_b32"], res["code"]["functions"]) == ("shown", ORDER_B_CID, 45), res

    @classmethod
    def pack(cls, source, tag, arch, cid):
        out = cls.tmp / f"{Path(source).stem}_{tag}.o"
        res = ode_audit.pack_verified(str(HERE / source), str(out), target=arch, c_abi=True, verifier="both")
        assert (res["verdict"], res["contract_b32"]) == ("shown", cid), res
        return out

    def test_what_does_not_go_together(self):
        with self.assertRaisesRegex(ValueError, "different machines"):
            ode_link.join([self.runners["arm"], self.stream_objs["x86"].read_bytes()], self.tmp / "cross_bad")
        with self.assertRaisesRegex(ValueError, "no file keeps the contract " + ORDER_A_CID):
            ode_link.join([self.runners["x86"]], self.tmp / "cross_bad")
        for tag, exe in self.exes.items():                                  # one byte of its code is another
            file = File.of(exe.read_bytes())
            first = file.functions[0]
            other = replace(file, functions=(replace(first, code=bytes([first.code[0] ^ 1]) + first.code[1:]), *file.functions[1:]))
            self.assertEqual({v["ok"] for v in ode_audit.ask(other.bytes(), ORDER_B_CID, verifier="both").values()}, {False}, tag)

    def test_what_the_contract_means(self):
        source = HERE / "ArithExec.lean"
        receipt.receive(source, ORDER_B_CID, *self.exes.values())
        for tag, exe in self.exes.items():
            with self.subTest(tag): self.assertEqual(receipt.controls(source, exe.read_bytes()), 51 + 3)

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

        self.assertGreater(len(in_domain_framed), 1500)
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
