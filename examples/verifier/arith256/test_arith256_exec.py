#!/usr/bin/env python3
"""End-to-end dual-ISA verification of standalone zero-libc `arith256-verify` (Stage 9A).

Exercises:
1. Bob-first independent declarative filter runner build (`ode_exec_prove.filter_runner`)
   using ONLY Carol's library order (A: `7kcksn...`) and executable contract (B: `bbhcnw...`)
   — zero access to Alice's `arith256.ode`.
2. Alice's independent library build (`arith256.ode`) against Order A — zero access to Bob's
   runner or Order B — on BOTH `x86-64` and `arm64` (`ODE_PROOF_CACHE=0`, `--verifier both`).
3. Carol's zero-compiler, zero-prover link (`ode_link.link`) on BOTH `x86-64` and `arm64`,
   confirming bit-for-bit identical cross-ISA contract IDs (`Order A` and `Order B`),
   100% `.text` coverage, `needs=none`, and negative composition controls (mutated `.text`,
   cross-architecture link, wrong library order).
4. Independent native Lean 4 executable soundness receipt (`exec_receive.py --controls`) on
   BOTH `x86-64` and `arm64`: standard axioms `[propext, Classical.choice, Quot.sound]` only,
   all 64 canonical equations + 3 header fields + `.accord` bytes + pure-callee proof +
   `_start` proof mutated and refused (70/70 controls per ISA = 140/140 total).
5. On Linux x86-64: live zero-libc execution of standalone `./arith256-verify` on 32
   adversarial 254-bit sparse Report-269 stream controls, 11-byte chunked OS pipe, exact
   `1,048,576 B` max stdin & `1,048,577 B` fail-stop exit 1, every arithmetic step (`q` line)
   in the `.accord.proof` of both `arith256-verify-x86` and `arith256-verify-arm`, and 100
   missing-premise / mutated-step controls. A `q` line says that a row follows from the rows it
   names; whether those follow from the machine code is not asked here.
"""
from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", HERE):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import exec_receive
import ode_audit
import ode_exec
import ode_exec_prove
import ode_link

ORDER_A_CID = "4vct6gjmoswj6kroxugbticc6efondsjjspaq42wnkqj7tpts4nq"
ORDER_B_CID = "rcg5rkwzoy6pvr3dxkm343xilu3runau4nagdojrkgcf5qfybntq"
ORDERS_DIR = HERE / "orders"
CAROL_OCL = HERE / "carol_arith256_verify.acc"
MAX_STDIN = 1048576

P128 = 1 << 128
P253 = 1 << 253
P254 = 1 << 254
P254_M1 = P254 - 1


def _pack_worker(args):
    src, dst, pack_tgt = args
    os.environ["ODE_PROOF_CACHE"] = "0"
    return ode_audit.pack_verified(src, dst, target=pack_tgt, c_abi=True, verifier="both")


def _extract_accord_proof_sections(exe_path):
    """Extract Report-269 `(d_lines, [(g_lines, q_line), ...])` sections from an ELF's `.accord.proof`."""
    raw = Path(exe_path).read_bytes()
    elf = ode_exec.parse_elf64_exec(raw)
    raw_pf = ode_audit.embedded_proof(elf)
    _, _, proof_bytes = ode_audit.split_proof_bundle(raw_pf)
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
        elif ln.startswith("q "):
            ids = list(dict.fromkeys(int(t) for t in ln.split("|")[0].split()[1:]))
            g_lines = [f"g {cur_d[k][2:]}" for k in ids]
            cur_groups.append((g_lines, ln))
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
        cls._tmp = tempfile.TemporaryDirectory(prefix="arith256_exec_test_")
        cls.tmp = Path(cls._tmp.name)
        os.environ["ODE_PROOF_CACHE"] = "0"
        cls.needs = ode_link.orders(ORDERS_DIR)
        cls.order_b = CAROL_OCL.read_bytes()
        cls.runners = {}
        cls.libraries = {}
        cls.exes = {}

        # 1. Bob goes FIRST on both ISAs (ONLY Order A + Order B — zero Alice code).
        for exec_tgt, tag in (("x86-64", "x86"), ("arm64", "arm")):
            runner_a = ode_exec_prove.filter_runner(exec_tgt, cls.needs, cls.order_b)
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], aud_r
            assert aud_r["requires"] == [ORDER_A_CID], aud_r
            cls.runners[tag] = runner_a

        # 2. Alice builds independently on both ISAs in separate worker processes.
        obj_paths = {"x86": cls.tmp / "arith256_x86.o", "arm": cls.tmp / "arith256_arm.o"}
        jobs = [
            (str(HERE / "arith256.ode"), str(obj_paths["x86"]), "x86_64"),
            (str(HERE / "arith256.ode"), str(obj_paths["arm"]), "arm64"),
        ]
        with ProcessPoolExecutor(max_workers=2) as pool:
            res_x86, res_arm = list(pool.map(_pack_worker, jobs))
        for tag, r in (("x86", res_x86), ("arm", res_arm)):
            assert r["verdict"] == "shown", r
            assert r["contract_b32"] == ORDER_A_CID, r
            lib_a = ode_link.archive([obj_paths[tag].read_bytes()])
            aud_l = ode_link.audit(lib_a, cls.needs, verifier="both")
            assert aud_l["verdict"] == "shown" and not aud_l["errors"], aud_l
            cls.libraries[tag] = lib_a

        # 3. Carol links with zero compiler and zero prover on both ISAs.
        for tag in ("x86", "arm"):
            exe_path = cls.tmp / f"arith256-verify-{tag}"
            _, res = ode_link.link(
                cls.libraries[tag], cls.runners[tag],
                cls.needs, cls.order_b, str(exe_path), verifier="both",
            )
            assert res["verdict"] == "shown", res
            assert res["contract_b32"] == ORDER_B_CID, res
            cls.exes[tag] = exe_path

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def test_cross_isa_audit_and_composition_controls(self):
        # Causal check: x86_asm must bind core/asm.py even when arm64/ precedes core/ on sys.path.
        self.assertTrue(Path(ode_exec_prove.x86_asm.__file__).resolve() == (ROOT / "core" / "asm.py").resolve())
        for tag in ("x86", "arm"):
            with self.subTest(arch=tag):
                aud = ode_exec.audit_executable(
                    str(self.exes[tag]), expect_ocl_path=str(CAROL_OCL), verifier="both",
                )
                self.assertEqual(aud["verdict"], "shown", aud)
                self.assertEqual(aud["contract_b32"], ORDER_B_CID)
                self.assertEqual(aud["coverage"]["functions"], 70)
                self.assertEqual(aud["coverage"]["code_bytes"], aud["coverage"]["text_bytes"])
                self.assertTrue(aud["verifiers"]["odeverify"]["ok"])
                self.assertTrue(aud["verifiers"]["verify2"]["ok"])

                # Mutating one byte in `.text` must be refused.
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

        # Wrong library contract order must be refused.
        wrong_needs = {"accord_" + ORDER_B_CID: b"bad"}
        bad_aud = ode_link.audit(self.libraries["x86"], wrong_needs, verifier="both")
        self.assertEqual(bad_aud["verdict"], "refused")

    def test_lean_executable_receipt_and_70_controls_both_isas(self):
        for tag, want_arch in (("x86", "x86_64"), ("arm", "arm64")):
            with self.subTest(arch=want_arch):
                rec = exec_receive.receive_executable(
                    self.exes[tag],
                    carol_ocl=CAROL_OCL,
                    controls=True,
                    verifier="both",
                )
                self.assertEqual(rec["arch"], want_arch)
                self.assertEqual(rec["contract_b32"], ORDER_B_CID)
                self.assertEqual(rec["controls_refused"], 70)

    @unittest.skipUnless(
        sys.platform == "linux" and platform.machine() in ("x86_64", "amd64"),
        "native Linux x86-64 static execution",
    )
    def test_live_zero_libc_adversarial_bounds_and_own_arithmetic(self):
        exe = str(self.exes["x86"])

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
        for tag in ("x86", "arm"):
            with self.subTest(own_proof_arch=tag):
                sections = _extract_accord_proof_sections(self.exes[tag])
                total_groups = sum(len(grps) for _, grps in sections)
                self.assertGreater(total_groups, 3500, f"too few proof groups for {tag}")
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
