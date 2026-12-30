"""The program `arith256-verify`, which says whether some rows refute others, in numbers of 254 bits and in the form in which Ode's proofs have them.

    python3 examples/verifier/arith256/test_arith256_exec.py

Build both verifiers and `Receipt` first. Bob makes his part of the program, `_start`, from Carol's two contracts alone; Alice's function (`arith256.ode`) is
made from her order; Carol puts them together with no compiler and no prover, on both processors, and Lean says what the contract of the program
means (`Arith256Exec.lean`). On x86-64 Linux the program then runs: on 32 inputs made to mislead it, on input in small pieces and at the limit, and on every
step of arithmetic in its own proofs. A line `q` there says that a row follows from the rows it names; whether those follow from the machine code is
not asked here.
"""
from concurrent.futures import ProcessPoolExecutor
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
sys.path[:0] = [str(HERE.parents[2] / "lang"), str(HERE.parents[1])]

import ode_audit
import ode_exec_prove
import ode_link
import receipt
from delivered import File

ORDER_A_CID = "bzt5kwq3r3e6oagbqa6tpac4ghmqgg22qhmf4mjn4bdv7qhjg4qa"
ORDER_B_CID = "fylejcjttkt3mcprokdiayil67cgpiqqyis4ihw22yh4gmf2ngxq"
CAROL_ACC = HERE / "carol_arith256_verify.acc"
MAX_STDIN = 1048576
MACHINES = {"x86_64": "x86-64", "arm64": "arm64"}

P253 = 1 << 253
P254 = 1 << 254
P254_M1 = P254 - 1


def pack(arch, out):
    res = ode_audit.pack_verified(str(HERE / "arith256.ode"), str(out), target=arch, verifier="both")
    assert (res["verdict"], res["contract_b32"]) == ("shown", ORDER_A_CID), res
    return out.read_bytes()


def _extract_accord_proof_sections(exe_path):
    """Extract Report-269 `(d_lines, [(g_lines, q_line), ...])` sections from an ELF's `.accord.proof`."""
    proof_bytes = File.of(Path(exe_path).read_bytes()).proof
    sections = []
    cur_d = []
    cur_groups = []
    for raw_ln in proof_bytes.decode("utf-8").splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        if ln.startswith("for "):
            if cur_groups:
                sections.append((cur_d, cur_groups))
            cur_d = []
            cur_groups = []
        elif ln.startswith("d "):
            cur_d.append(ln)
        elif ln.startswith(("q ", "qdead ")):                   # (`qdead`: the same, of a branch that is never taken)
            ids = list(dict.fromkeys(int(t) for t in ln.split("|")[0].split()[1:]))
            g_lines = [f"g {cur_d[k][2:]}" for k in ids]
            cur_groups.append((g_lines, "q " + ln.split(" ", 1)[1]))
    if cur_groups:
        sections.append((cur_d, cur_groups))
    return sections


def _batch_sections(sections, limit=MAX_STDIN):
    """Pack `(d_lines, groups)` sections into `<= limit`-byte Report-269 streams separated by `---`."""
    batches = []
    cur = bytearray()
    cur_count = 0
    for d_lines, groups in sections:
        hdr = "".join(f"{d}\n" for d in d_lines).encode("ascii")
        i = 0
        while i < len(groups):
            sep = b"---\n" if cur else b""
            g0, q0 = groups[i]
            first_grp = ("".join(f"{g}\n" for g in g0) + f"{q0}\n").encode("ascii")
            if cur and len(cur) + len(sep) + len(hdr) + len(first_grp) > limit:
                batches.append((bytes(cur), cur_count))
                cur = bytearray()
                cur_count = 0
                sep = b""
            cur.extend(sep)
            cur.extend(hdr)
            while i < len(groups):
                gi, qi = groups[i]
                grp_b = ("".join(f"{g}\n" for g in gi) + f"{qi}\n").encode("ascii")
                if len(cur) + len(grp_b) > limit:
                    break
                cur.extend(grp_b)
                cur_count += 1
                i += 1
            if i < len(groups):
                batches.append((bytes(cur), cur_count))
                cur = bytearray()
                cur_count = 0
    if cur:
        batches.append((bytes(cur), cur_count))
    return batches


# 32 adversarial 254-bit sparse Report-269 stream cases
C130 = (1 << 130) + 12345
C200 = (1 << 200) + 777
BIG_D = (1 << 129) + 17
ADVERSARIAL_CASES = [
    ("valid_zero_step", b"d -1\ng -1\nq 0\n", b"\x01"),
    ("valid_crlf", b"d -1\r\ng -1\r\nq 0\r\n", b"\x01"),
    ("valid_no_trailing_lf", b"d -1\ng -1\nq 0", b"\x01"),
    ("valid_blank_lines", b"\n  \nd -1\n\ng -1\n  \nq 0\n\n", b"\x01"),
    ("reject_empty", b"", b"\x00"),
    ("reject_only_dict", b"d -1\ng -1\n", b"\x00"),
    ("reject_positive_const", b"d 1\ng 1\nq 0\n", b"\x00"),
    ("reject_zero_const", b"d 0\ng 0\nq 0\n", b"\x00"),
    ("reject_nonzero_var", b"d -1 0:1\ng -1 0:1\nq 0\n", b"\x00"),
    ("reject_missing_premise", b"d -1\nq 0\n", b"\x00"),
    ("reject_wrong_premise", b"d -1\ng 0 0:1\nq 0\n", b"\x00"),
    ("reject_non_ascii_byte", b"d -1\ng -1\nq 0\n\x80\n", b"\x00"),
    ("reject_tab_byte", b"d\t-1\ng -1\nq 0\n", b"\x00"),
    ("reject_out_of_order_cols", b"d -1 2:1 1:1\ng -1 2:1 1:1\nq 0\n", b"\x00"),
    ("reject_duplicate_cols", b"d -1 1:1 1:-1\ng -1 1:1 1:-1\nq 0\n", b"\x00"),
    ("reject_zero_pair_val", b"d -1 1:0\ng -1 1:0\nq 0\n", b"\x00"),
    ("valid_implicit_chain", b"d -3 0:2\nd 1 0:-2\ng -3 0:2\ng 1 0:-2\nq 0 1\n", b"\x01"),
    ("valid_explicit_div2", b"d -3 0:2\nd 1 0:-2\ng -3 0:2\ng 1 0:-2\nq 0 1 | 0 1 1 1 2\n", b"\x01"),
    ("valid_neg_floor_div", b"d -1 0:2\nd 0 0:-2\ng -1 0:2\ng 0 0:-2\nq 0 1 | 0 1 1 1 2\n", b"\x01"),
    ("reject_inexact_var_div", b"d -2 0:1\nd 0 0:1\ng -2 0:1\ng 0 0:1\nq 0 1 | 0 1 1 1 3\n", b"\x00"),
    ("valid_dead_sink_exact", b"d -1 0:2\nd 0 0:-2\nd 4 0:2\ng -1 0:2\ng 0 0:-2\ng 4 0:2\nq 0 1 2 | 1 1 2 1 2 0 1 1 1 2\n", b"\x01"),
    ("reject_dead_sink_inexact", b"d -1 0:2\nd 0 0:-2\nd 4 0:1\ng -1 0:2\ng 0 0:-2\ng 4 0:1\nq 0 1 2 | 1 1 2 1 2 0 1 1 1 2\n", b"\x00"),
    ("valid_max_254bit_neg", f"d -{P254_M1}\ng -{P254_M1}\nq 0\n".encode("ascii"), b"\x01"),
    ("reject_254bit_overflow_parse", f"d -{P254}\ng -{P254}\nq 0\n".encode("ascii"), b"\x00"),
    ("reject_254bit_add_overflow", f"d {P253}\ng {P253}\nq 0 | 0 1 0 1 1\n".encode("ascii"), b"\x00"),
    ("valid_hex_lower_upper_254bit", f"d -0x{C200:x} 5:0X{C130:X}\nd 0x1 5:-0x{C130:x}\ng -0x{C200:x} 5:0X{C130:X}\ng 0x1 5:-0x{C130:x}\nq 0 1 | 0 1 1 1 1\n".encode("ascii"), b"\x01"),
    ("valid_254bit_mul_and_big_div", f"d -{BIG_D} 3:{BIG_D}\nd 0 3:-{BIG_D}\ng -{BIG_D} 3:{BIG_D}\ng 0 3:-{BIG_D}\nq 0 1 | 0 7 1 7 {BIG_D}\n".encode("ascii"), b"\x01"),
    ("valid_254bit_mul_130x120", f"d -1 9:{1 << 120}\nd 0 9:-{1 << 120}\ng -1 9:{1 << 120}\ng 0 9:-{1 << 120}\nq 0 1 | 0 {C130} 1 {C130} {C130}\n".encode("ascii"), b"\x01"),
    ("valid_multi_section_sep_reset", b"d -1\ng -1\nq 0\n---\nd -2 0:1\nd 1 0:-1\ng -2 0:1\ng 1 0:-1\nq 0 1\n", b"\x01"),
    ("reject_stale_dict_after_sep", b"d -1\ng -1\nq 0\n---\ng -1\nq 0\n", b"\x00"),
    ("valid_multi_group_shared_dict", b"d -1\nd -3 0:2\nd 1 0:-2\ng -1\nq 0\ng -3 0:2\ng 1 0:-2\nq 1 2 | 0 1 1 1 2\n", b"\x01"),
    ("reject_poisoned_second_group", b"d -1\nd 1\ng -1\nq 0\ng 1\nq 1\n", b"\x00"),
]


class Arith256ExecTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        cls.tmp = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="arith256_exec_test_")))
        needs, order = ode_link.orders(HERE / "orders"), CAROL_ACC.read_bytes()
        cls.runners = {arch: ode_exec_prove.filter_runner(target, needs, order).bytes() for arch, target in MACHINES.items()}
        for arch, runner in cls.runners.items():
            res = ode_audit.audit(runner, ORDER_B_CID, requires=needs.values(), verifier="both")
            assert (res["verdict"], res.get("requires")) == ("conditional", [ORDER_A_CID]), res
        with ProcessPoolExecutor(2) as pool:
            cls.objects = dict(zip(MACHINES, pool.map(pack, MACHINES, [cls.tmp / f"{arch}.o" for arch in MACHINES])))
        cls.exes = {arch: cls.tmp / f"arith256-verify-{arch}" for arch in MACHINES}
        for arch, exe in cls.exes.items():
            res = ode_link.join([cls.runners[arch], cls.objects[arch]], exe)
            assert (res["verdict"], res["contract_b32"], res["code"]["functions"]) == ("shown", ORDER_B_CID, 70), res

    def test_what_does_not_go_together(self):
        with self.assertRaisesRegex(ValueError, "different machines"):
            ode_link.join([self.runners["arm64"], self.objects["x86_64"]], self.tmp / "bad")
        for arch, exe in self.exes.items():                                 # one byte of its code is another
            file = File.of(exe.read_bytes())
            first = file.functions[0]
            other = replace(file, functions=(replace(first, code=bytes([first.code[0] ^ 1]) + first.code[1:]), *file.functions[1:]))
            self.assertEqual({v["ok"] for v in ode_audit.ask(other.bytes(), ORDER_B_CID, verifier="both").values()}, {False}, arch)

    def test_what_the_contract_means(self):
        receipt.receive(HERE / "Arith256Exec.lean", ORDER_B_CID, *self.exes.values())
        self.assertEqual(receipt.controls(HERE / "Arith256Exec.lean", self.exes["x86_64"].read_bytes()), 64 + 3)

    @unittest.skipUnless(
        sys.platform == "linux" and platform.machine() in ("x86_64", "amd64"),
        "native Linux x86-64 static execution",
    )
    def test_live_zero_libc_adversarial_bounds_and_own_arithmetic(self):
        exe = str(self.exes["x86_64"])

        # 1. All 32 adversarial stream controls
        for name, inp, want in ADVERSARIAL_CASES:
            with self.subTest(case=name):
                r = subprocess.run([exe], input=inp, capture_output=True)
                self.assertEqual(r.returncode, 0, f"{name}: rc={r.returncode} stderr={r.stderr!r}")
                self.assertEqual(r.stdout, want, f"{name}: got={r.stdout!r} want={want!r}")

        # 2. Short-read chunked OS pipe (11 bytes per write)
        pipe_payload = b"d -3 0:2\nd 1 0:-2\ng -3 0:2\ng 1 0:-2\nq 0 1 | 0 1 1 1 2\n---\nd -1\ng -1\nq 0\n"
        with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            for i in range(0, len(pipe_payload), 11):
                proc.stdin.write(pipe_payload[i:i + 11])
                proc.stdin.flush()
            proc.stdin.close()
            out = proc.stdout.read()
            rc = proc.wait()
        self.assertEqual(rc, 0)
        self.assertEqual(out, b"\x01")

        # 3. Exact max stdin (1,048,576 B) -> accept; oversized (1,048,577 B) -> fail-stop exit 1
        base = b"d -1\ng -1\nq 0\n"
        exact_max = base + b" " * (MAX_STDIN - len(base))
        self.assertEqual(len(exact_max), MAX_STDIN)
        r_max = subprocess.run([exe], input=exact_max, capture_output=True)
        self.assertEqual(r_max.returncode, 0)
        self.assertEqual(r_max.stdout, b"\x01")

        over_max = exact_max + b" "
        self.assertEqual(len(over_max), MAX_STDIN + 1)
        r_over = subprocess.run([exe], input=over_max, capture_output=True)
        self.assertEqual(r_over.returncode, 1)
        self.assertEqual(r_over.stdout, b"")

        # 4. Every arithmetic step in the program's own proof, for both x86-64 and arm64
        for tag in MACHINES:
            with self.subTest(own_proof_arch=tag):
                sections = _extract_accord_proof_sections(self.exes[tag])
                total_groups = sum(len(grps) for _, grps in sections)
                proof = File.of(Path(self.exes[tag]).read_bytes()).proof.decode().split("\n")
                self.assertEqual(total_groups, sum(line.startswith("q") for line in proof), "a step that is not asked about")
                self.assertGreater(total_groups, 0)
                batches = _batch_sections(sections, limit=MAX_STDIN)
                verified = 0
                for b_idx, (payload, cnt) in enumerate(batches):
                    self.assertLessEqual(len(payload), MAX_STDIN)
                    r = subprocess.run([exe], input=payload, capture_output=True)
                    self.assertEqual(r.returncode, 0, f"{tag} batch {b_idx} rc={r.returncode}")
                    self.assertEqual(r.stdout, b"\x01", f"{tag} batch {b_idx} ({cnt} groups) refused")
                    verified += cnt
                self.assertEqual(verified, total_groups)

                # 50 missing-premise negative controls sampled across real proof groups
                neg_checked = 0
                for d_lines, grps in sections:
                    for g_lines, q_line in grps:
                        if len(g_lines) >= 2 and neg_checked < 50:
                            # Drop a referenced premise from `g_lines`
                            ids = [int(t) for t in q_line.split("|")[0].split()[1:]]
                            ref_rows = {d_lines[i][2:] for i in ids if i < len(d_lines)}
                            dropped = False
                            kept_g = []
                            for gl in g_lines:
                                if not dropped and gl[2:] in ref_rows:
                                    dropped = True
                                else:
                                    kept_g.append(gl)
                            if dropped:
                                bad_stream = ("".join(f"{d}\n" for d in d_lines)
                                              + "".join(f"{g}\n" for g in kept_g)
                                              + f"{q_line}\n").encode("ascii")
                                if len(bad_stream) <= MAX_STDIN:
                                    rb = subprocess.run([exe], input=bad_stream, capture_output=True)
                                    self.assertEqual(rb.returncode, 0)
                                    self.assertEqual(rb.stdout, b"\x00", f"{tag} control {neg_checked} accepted!")
                                    neg_checked += 1
                    if neg_checked >= 50:
                        break
                self.assertEqual(neg_checked, 50)


if __name__ == "__main__":
    unittest.main()
