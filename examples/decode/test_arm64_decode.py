#!/usr/bin/env python3
"""Cold dual-ISA test suite for proof-carrying AArch64 decoder & standalone `arm64-decode-check`.

Runs with `ODE_PROOF_CACHE=0` and `--verifier both` across BOTH `x86_64` and `arm64`:
1. Cold pack of `arm64_decode.ode` (`xnm6bewo...`) & `arm64_text_gate.ode` (`iaocpbx7...`),
   Bob-first conditional audit (`requires=1`), Carol link (`jghzchug...`), and `.text` tamper controls.
2. Independent Lean 4 recipient receipt (`decode_receive.py --controls`) anchored directly to
   live `arm64/arm64.tab` — verifying 106/106 negative controls refused (53 per ISA).
3. Live native Linux x86-64 execution:
   - `ctypes` equivalence of `arm64_decode_word` vs `arm64/word.py` on all 77 canonical rows,
     all 2,464 1-bit flips, 20,000 deterministic random words, and every instruction of
     `arm64-decode-check-arm`.
   - Live zero-libc `arm64-decode-check-x86` self-decoding, 13-byte chunked pipe,
     `sha2`/`sha3` policy matrix (`'0'..'3'`), 20+ adversarial ELF64 & AArch64 `.text`
     mutations (including reg-31, bad `lsl_ri`, forward/backward OOB `b`/`b.cc`/`cbz`),
     exact max stdin, and oversized stdin fail-stop exit 1.
"""
from concurrent.futures import ProcessPoolExecutor
import ctypes
import os
from pathlib import Path
import platform
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

os.environ["ODE_PROOF_CACHE"] = "0"

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "kcheck", ROOT / "arm64", ROOT / "core", ROOT / "advice", HERE):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import bob_decode_runner
import decode_receive
import ode_audit
import ode_canon
import ode_exec
import ode_link
import table as isa_table
import word as arm64_word

WORD_CID = decode_receive.WORD_CID
GATE_CID = "iaocpbx7wdvgo3mctibskuvrqth3bkrfoir4evsod57zokwfsjua"
EXEC_CID = decode_receive.EXEC_CID
MAX_STDIN = 1769472


def _pack_one(src_path, out_path, target):
    os.environ["ODE_PROOF_CACHE"] = "0"
    res = ode_audit.pack_verified(
        str(src_path), str(out_path), target=target, c_abi=True, verifier="both",
    )
    return res


def _build_min_arm64_et_rel(words, *, e_machine=183, e_type=1, extra_exec=False,
                            dup_text=False, drop_text=False, bad_text_sz=None):
    """Build a minimal synthetic AArch64 ELF64 ET_REL object containing 32-bit `words` in `.text`."""
    text_bytes = b"".join(struct.pack("<I", w) for w in words)
    if bad_text_sz is not None:
        text_bytes = text_bytes[:bad_text_sz] if bad_text_sz <= len(text_bytes) else text_bytes + b"\x00" * (bad_text_sz - len(text_bytes))

    # Build .shstrtab
    shstr = bytearray(b"\x00")
    def add_name(s):
        off = len(shstr)
        shstr.extend(s.encode("ascii") + b"\x00")
        return off

    n_shstr = add_name(".shstrtab")
    n_text = add_name(".text")
    n_extra = add_name(".text.extra") if extra_exec else 0

    # Layout: 64-byte ehdr | .text | optional .text.extra | .shstrtab | pad to 8 | shdrs
    off_text = 64
    body = bytearray(text_bytes)
    off_extra = off_text + len(body)
    if extra_exec:
        body.extend(struct.pack("<I", 0xD65F03C0))  # ret
    off_shstr = off_text + len(body)
    body.extend(shstr)
    while (64 + len(body)) % 8 != 0:
        body.append(0)
    shoff = 64 + len(body)

    # Section headers: [0] NULL, [1] .shstrtab, [2] .text (unless drop_text), optional extra / dup
    shdrs = []
    # 0: NULL
    shdrs.append(struct.pack("<IIQQQQIIQQ", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
    # 1: .shstrtab (SHT_STRTAB = 3)
    shdrs.append(struct.pack("<IIQQQQIIQQ", n_shstr, 3, 0, 0, off_shstr, len(shstr), 0, 0, 1, 0))
    if not drop_text:
        # .text (SHT_PROGBITS = 1, SHF_ALLOC | SHF_EXECINSTR = 6)
        shdrs.append(struct.pack("<IIQQQQIIQQ", n_text, 1, 6, 0, off_text, len(text_bytes), 0, 0, 4, 0))
    if dup_text:
        shdrs.append(struct.pack("<IIQQQQIIQQ", n_text, 1, 6, 0, off_text, len(text_bytes), 0, 0, 4, 0))
    if extra_exec:
        shdrs.append(struct.pack("<IIQQQQIIQQ", n_extra, 1, 6, 0, off_extra, 4, 0, 0, 4, 0))

    e_ident = b"\x7fELF\x02\x01\x01" + b"\x00" * 9
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        e_ident, e_type, e_machine, 1,
        0, 0, shoff, 0,
        64, 0, 0, 64, len(shdrs), 1,
    )
    return ehdr + bytes(body) + b"".join(shdrs)


def _run_exec(bin_path, data, *, chunk_size=None):
    if chunk_size is None:
        r = subprocess.run([str(bin_path)], input=data, capture_output=True)
        return r.returncode, r.stdout, r.stderr
    with subprocess.Popen(
        [str(bin_path)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    ) as p:
        assert p.stdin is not None
        try:
            for i in range(0, len(data), chunk_size):
                p.stdin.write(data[i:i + chunk_size])
                p.stdin.flush()
        except BrokenPipeError:
            pass
        finally:
            try:
                p.stdin.close()
            except OSError:
                pass
        out = p.stdout.read() if p.stdout else b""
        err = p.stderr.read() if p.stderr else b""
        rc = p.wait()
        return rc, out, err


class TestArm64Decode(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.TemporaryDirectory(prefix="test_arm64_decode_")
        cls.tmp = Path(cls.td.name)

        # Pack arm64_decode.ode and arm64_text_gate.ode for BOTH x86_64 and arm64 in parallel processes
        # (cold ODE_PROOF_CACHE=0, --verifier both).
        jobs = [
            ("word_x86", HERE / "arm64_decode.ode", cls.tmp / "arm64_decode_x86.o", "x86_64"),
            ("word_arm", HERE / "arm64_decode.ode", cls.tmp / "arm64_decode_arm.o", "arm64"),
            ("gate_x86", HERE / "arm64_text_gate.ode", cls.tmp / "arm64_text_gate_x86.o", "x86_64"),
            ("gate_arm", HERE / "arm64_text_gate.ode", cls.tmp / "arm64_text_gate_arm.o", "arm64"),
        ]
        cls.pack_res = {}
        cls.paths = {}
        with ProcessPoolExecutor(max_workers=4) as ex:
            futs = {tag: (out_p, ex.submit(_pack_one, src_p, out_p, tgt)) for tag, src_p, out_p, tgt in jobs}
            for tag, (out_p, fut) in futs.items():
                cls.pack_res[tag] = fut.result()
                cls.paths[tag] = out_p

        # Bob-first conditional build + Carol link on BOTH x86-64 and arm64.
        all_orders = ode_link.orders(HERE / "orders")
        cls.needs = {ode_canon.accord_symbol(GATE_CID): all_orders[ode_canon.accord_symbol(GATE_CID)]}
        cls.order_b = decode_receive.CAROL_EXEC_OCL.read_bytes()
        cls.runners = {}
        cls.libraries = {}
        cls.bob_aud = {}
        cls.exec_paths = {}
        cls.link_res = {}
        for exec_tgt, arch, gate_tag in (("x86-64", "x86_64", "gate_x86"), ("arm64", "arm64", "gate_arm")):
            runner_a = bob_decode_runner.build_runner(exec_tgt, HERE / "orders", decode_receive.CAROL_EXEC_OCL)
            cls.runners[arch] = runner_a
            cls.bob_aud[arch] = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            lib_a = ode_link.archive([cls.paths[gate_tag].read_bytes()])
            cls.libraries[arch] = lib_a
            exec_p = cls.tmp / f"arm64-decode-check-{arch}"
            _, cls.link_res[arch] = ode_link.link(
                lib_a, runner_a, cls.needs, cls.order_b, str(exec_p), verifier="both",
            )
            cls.exec_paths[arch] = exec_p

    @classmethod
    def tearDownClass(cls):
        cls.td.cleanup()

    def test_01_cold_pack_bob_first_and_carol_link_both_isas(self):
        word_ocl = decode_receive.WORD_OCL.read_bytes()
        gate_ocl = (HERE / "orders" / f"{GATE_CID}.acc").read_bytes()
        carol_ocl = decode_receive.CAROL_EXEC_OCL.read_bytes()

        # Verify both libraries on both ISAs: shown, 100% .text, needs=[], exact pinned .accord.
        for tag, want_cid, want_ocl in (
            ("word_x86", WORD_CID, word_ocl),
            ("word_arm", WORD_CID, word_ocl),
            ("gate_x86", GATE_CID, gate_ocl),
            ("gate_arm", GATE_CID, gate_ocl),
        ):
            r = self.pack_res[tag]
            self.assertEqual(r["verdict"], "shown", f"{tag}: {r}")
            self.assertEqual(r["contract_b32"], want_cid)
            elf = ode_audit.parse_elf64(self.paths[tag].read_bytes())
            self.assertEqual(elf["by_name"][".accord"][0]["body"], want_ocl)
            aud = ode_audit.audit_binary(str(self.paths[tag]), expect_contract=want_cid, verifier="both")
            self.assertEqual(aud["verdict"], "shown")
            self.assertEqual(aud.get("needs", []), [])
            cov = aud["coverage"]
            self.assertEqual(cov["code_bytes"], cov["text_bytes"])

        # Verify Bob-first conditional audit (requires=1, zero Alice code) & Carol linked binaries.
        for arch in ("x86_64", "arm64"):
            ba = self.bob_aud[arch]
            self.assertIsNone(ba["verdict"], f"bob {arch}: {ba}")
            self.assertEqual(ba["errors"], [])
            self.assertEqual(set(ba["requires"]), {GATE_CID})
            lr = self.link_res[arch]
            self.assertEqual(lr["verdict"], "shown", f"link {arch}: {lr}")
            self.assertEqual(lr["contract_b32"], EXEC_CID)
            ea = ode_exec.audit_executable(
                str(self.exec_paths[arch]),
                expect_ocl_path=str(decode_receive.CAROL_EXEC_OCL),
                verifier="both",
            )
            self.assertEqual(ea["verdict"], "shown", f"exec audit {arch}: {ea}")
            self.assertEqual(ea.get("needs", []), [])
            self.assertEqual(ea["coverage"]["code_bytes"], ea["coverage"]["text_bytes"])
            elf = ode_exec.parse_elf64_exec(self.exec_paths[arch].read_bytes())
            self.assertEqual(elf["by_name"][".accord"][0]["body"], carol_ocl)

            # Negative control: linking wrong Alice object (`arm64_decode.o` instead of `arm64_text_gate.o`) refused.
            wrong_tag = "word_x86" if arch == "x86_64" else "word_arm"
            wrong_lib = ode_link.archive([self.paths[wrong_tag].read_bytes()])
            with self.assertRaises(Exception):
                ode_link.link(
                    wrong_lib, self.runners[arch], self.needs, self.order_b,
                    str(self.tmp / f"bad_link_{arch}"), verifier="both",
                )

            # Negative control: mutating 1 byte of .text in the linked executable refused by BOTH verifiers.
            raw = bytearray(self.exec_paths[arch].read_bytes())
            tsec = elf["by_name"][".text"][0]
            raw[tsec["offset"] + 8] ^= 0x01
            bad_bin = self.tmp / f"tampered_{arch}"
            bad_bin.write_bytes(bytes(raw))
            for v in ("odeverify", "verify2"):
                bad_aud = ode_exec.audit_executable(
                    str(bad_bin), expect_ocl_path=str(decode_receive.CAROL_EXEC_OCL), verifier=v
                )
                self.assertNotEqual(bad_aud["verdict"], "shown", f"{arch}/{v} accepted tampered .text!")

        # Negative control: cross-ISA link mismatch (x86 library + arm64 runner) refused.
        with self.assertRaises(Exception):
            ode_link.link(
                self.libraries["x86_64"], self.runners["arm64"], self.needs, self.order_b,
                str(self.tmp / "bad_cross_arch"), verifier="both",
            )

    def test_02_lean_receipt_and_106_controls_both_isas(self):
        for arch, wtag in (("x86_64", "word_x86"), ("arm64", "word_arm")):
            res = decode_receive.run_receipt(
                self.paths[wtag], self.exec_paths[arch], controls=True, rebuild=False
            )
            self.assertEqual(res["arch"], arch)
            self.assertEqual(res["controls_total"], 53)
            self.assertEqual(res["controls_refused"], 53)

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64"),
                         "Live native x86-64 Linux execution check")
    def test_03_live_native_word_decoder_and_exec(self):
        # A. Live ctypes check of arm64_decode_word vs arm64/word.py
        so_path = self.tmp / "libarm64_decode.so"
        subprocess.run(
            ["cc", "-shared", "-o", str(so_path), str(self.paths["word_x86"])],
            check=True,
        )
        lib = ctypes.CDLL(str(so_path))
        fn = getattr(lib, decode_receive.WORD_SYM)
        fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64]
        fn.restype = None

        out_buf = (ctypes.c_uint8 * 32)()
        def call_word(w):
            fn(ctypes.byref(out_buf), ctypes.c_uint64(w))
            return struct.unpack("<8I", bytes(out_buf))

        rows = isa_table.read(str(ROOT / "arm64" / "arm64.tab"))
        ways = arm64_word.ways(rows)
        row_info = {w.row.name: (idx + 1, w.need) for idx, w in enumerate(ways)}
        # Collect canonical example words for all 77 rows + all 32 1-bit flips + 20,000 random words
        test_words = set()
        for way in ways:
            w0 = way.value
            test_words.add(w0)
            for b in range(32):
                test_words.add(w0 ^ (1 << b))
        rng = random.Random(20261218)
        for _ in range(20000):
            test_words.add(rng.getrandbits(32))

        # Also add EVERY 4-byte instruction word of our real arm64-decode-check-arm executable!
        arm_elf = ode_exec.parse_elf64_exec(self.exec_paths["arm64"].read_bytes())
        arm_text = arm_elf["by_name"][".text"][0]["body"]
        self.assertEqual(len(arm_text) % 4, 0)
        for off in range(0, len(arm_text), 4):
            test_words.add(struct.unpack_from("<I", arm_text, off)[0])

        matched_rows = set()
        for w in test_words:
            op, needs, flags, nops, o0, o1, o2, o3 = call_word(w)
            ref = arm64_word.decode(ways, struct.pack("<I", w))
            if ref is None:
                self.assertEqual(op, 0, f"decoder accepted invalid word {w:#010x} as opcode {op}")
            else:
                ref_row, _ = ref
                want_id, ref_need = row_info[ref_row.name]
                self.assertEqual(op, want_id, f"opcode mismatch on {w:#010x} ({ref_row.name})")
                matched_rows.add(op)
                want_need = 1 if ref_need == "sha2" else (2 if ref_need == "sha3" else 0)
                self.assertEqual(needs, want_need, f"needs mismatch on {w:#010x}")
        self.assertGreaterEqual(len(matched_rows), 75, f"expected broad row coverage, got {len(matched_rows)}")

        # B. Live zero-libc arm64-decode-check-x86 execution
        bin_x86 = self.exec_paths["x86_64"]

        # Self-decoding real AArch64 binaries (ET_EXEC and ET_REL) under all policies '0'..'3'
        for real_p in (self.exec_paths["arm64"], self.paths["word_arm"], self.paths["gate_arm"]):
            raw = real_p.read_bytes()
            for pol in (b"0", b"1", b"2", b"3"):
                rc, out, err = _run_exec(bin_x86, pol + raw)
                self.assertEqual((rc, out, err), (0, b"1\n", b""), f"failed on {real_p.name} pol={pol}")

        # 13-byte chunked pipe on arm64-decode-check-arm
        rc, out, err = _run_exec(bin_x86, b"0" + self.exec_paths["arm64"].read_bytes(), chunk_size=13)
        self.assertEqual((rc, out, err), (0, b"1\n", b""))

        # Live sha2 / sha3 policy matrix on synthetic AArch64 ET_REL objects
        w_ret = 0xD65F03C0
        w_sha256h = 0x5E004000   # sha256h q0, q0, v0.4s (needs=sha2)
        w_xar2d = 0xCE800000     # xar v0.2d, v0.2d, v0.2d, #0 (needs=sha3)
        elf_sha2 = _build_min_arm64_et_rel([w_sha256h, w_ret])
        elf_sha3 = _build_min_arm64_et_rel([w_xar2d, w_ret])
        elf_both = _build_min_arm64_et_rel([w_sha256h, w_xar2d, w_ret])
        for elf_b, exp in (
            (elf_sha2, {b"0": b"0\n", b"1": b"1\n", b"2": b"0\n", b"3": b"1\n"}),
            (elf_sha3, {b"0": b"0\n", b"1": b"0\n", b"2": b"1\n", b"3": b"1\n"}),
            (elf_both, {b"0": b"0\n", b"1": b"0\n", b"2": b"0\n", b"3": b"1\n"}),
        ):
            for pol, want in exp.items():
                rc, out, err = _run_exec(bin_x86, pol + elf_b)
                self.assertEqual((rc, out, err), (0, want, b""), f"policy {pol} failed")

        # All 7 in-bounds pc=I branch forms from arm64/arm64.tab (b, b.eq, b.ne, b.hs, b.lo, b.hi, b.ls)
        for w_br in (
            0x14000001,  # b +4
            0x54000020,  # b.eq +4
            0x54000021,  # b.ne +4
            0x54000022,  # b.hs +4
            0x54000023,  # b.lo +4
            0x54000028,  # b.hi +4
            0x54000029,  # b.ls +4
        ):
            rc, out, err = _run_exec(bin_x86, b"0" + _build_min_arm64_et_rel([w_br, w_ret]))
            self.assertEqual((rc, out, err), (0, b"1\n", b""), f"in-bounds branch {w_br:#x} rejected")

        # Adversarial negative controls (every single one must exit 0 with stdout "0\n")
        bad_cases = [
            ("empty", b""),
            ("only_policy", b"0"),
            ("short_64", b"0" + b"\x7fELF" + b"\x00" * 60),
            ("bad_policy_4", b"4" + self.exec_paths["arm64"].read_bytes()),
            ("bad_policy_slash", b"/" + self.exec_paths["arm64"].read_bytes()),
            ("x86_exec", b"0" + self.exec_paths["x86_64"].read_bytes()),
            ("x86_rel", b"0" + self.paths["word_x86"].read_bytes()),
            ("wrong_etype_dyn", b"0" + _build_min_arm64_et_rel([w_ret], e_type=3)),
            ("missing_text", b"0" + _build_min_arm64_et_rel([w_ret], drop_text=True)),
            ("dup_text", b"0" + _build_min_arm64_et_rel([w_ret], dup_text=True)),
            ("extra_exec_sec", b"0" + _build_min_arm64_et_rel([w_ret], extra_exec=True)),
            ("text_not_mul4", b"0" + _build_min_arm64_et_rel([w_ret], bad_text_sz=3)),
            ("zero_word", b"0" + _build_min_arm64_et_rel([0x00000000, w_ret])),
            ("all_ones_word", b"0" + _build_min_arm64_et_rel([0xFFFFFFFF, w_ret])),
            ("cbz_outside_tab", b"0" + _build_min_arm64_et_rel([0xB4000020, w_ret])),
            ("mov_x31_x0", b"0" + _build_min_arm64_et_rel([0xAA0003FF, w_ret])),
            ("bad_lsl_ri", b"0" + _build_min_arm64_et_rel([0xD3411400, w_ret])),
            ("oob_b_fwd", b"0" + _build_min_arm64_et_rel([0x14000002, w_ret])),
            ("oob_b_back", b"0" + _build_min_arm64_et_rel([0x17FFFFFF, w_ret])),
            ("oob_beq_fwd", b"0" + _build_min_arm64_et_rel([0x54000040, w_ret])),
            ("oob_bne_back", b"0" + _build_min_arm64_et_rel([0x54FFFFE1, w_ret])),
            ("oob_bhi_fwd", b"0" + _build_min_arm64_et_rel([0x54000048, w_ret])),
            ("oob_bls_back", b"0" + _build_min_arm64_et_rel([0x54FFFFE9, w_ret])),
        ]
        for name, payload in bad_cases:
            rc, out, err = _run_exec(bin_x86, payload)
            self.assertEqual((rc, out, err), (0, b"0\n", b""), f"control {name} not refused: rc={rc} out={out!r}")

        # Exact max stdin (1,769,472 B -> exit 0, "0\n") and oversized fail-stop (1,769,473 B -> exit 1, b"")
        rc, out, err = _run_exec(bin_x86, b"0" + b"\x00" * (MAX_STDIN - 1))
        self.assertEqual((rc, out, err), (0, b"0\n", b""))
        rc, out, err = _run_exec(bin_x86, b"0" + b"\x00" * MAX_STDIN)
        self.assertEqual((rc, out, err), (1, b"", b""))


if __name__ == "__main__":
    unittest.main(verbosity=2)
