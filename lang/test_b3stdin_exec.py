#!/usr/bin/env python3
"""End-to-end tests and all 9 adversarial controls for proof-carrying static Linux ELF64 executables."""
import json
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest.mock import patch
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in ("lang", "proof-core", "core", "arm64", "kcheck"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_canon
import ode_exec
import ode_exec_prove
import ode_link
from elf_fixture import changed
x86_asm = ode_exec_prove.x86_asm

ALICE_B3 = str(ROOT / "examples" / "b3stdin" / "alice_blake3.ode")
ALICE_B3_ALT = str(ROOT / "examples" / "b3stdin" / "alice_blake3_alt.ode")
ALICE_STREAM = str(ROOT / "examples" / "b3stdin" / "alice_blake3_stream.ode")
ALICE_STREAM_ALT = str(ROOT / "examples" / "b3stdin" / "alice_blake3_stream_alt.ode")
BOB_HEX = str(ROOT / "examples" / "b3stdin" / "bob_hex.ode")
CAROL_X86 = ROOT / "examples" / "b3stdin" / "carol_b3stdin_x86_64.acc"
CAROL_ARM = ROOT / "examples" / "b3stdin" / "carol_b3stdin_arm64.acc"
CAROL_STREAM_X86 = ROOT / "examples" / "b3stdin" / "carol_b3stdin_stream_x86_64.acc"
CAROL_STREAM_ARM = ROOT / "examples" / "b3stdin" / "carol_b3stdin_stream_arm64.acc"
VECTORS = ROOT / "reference" / "blake3-servil" / "test_vectors" / "test_vectors.json"
STD_STORES = [str(ROOT / "std")]
ODE_CLI = str(ROOT / 'ode')
ORDERS = ROOT/'examples'/'b3stdin'/'orders'


def _exec_argv(target, bin_path):
    """Return argv to execute a static Linux ELF64 `bin_path` on this host, or `None` if unavailable."""
    if platform.system() != "Linux":
        return None
    mach = platform.machine()
    if target == "x86-64":
        return [bin_path] if mach in ("x86_64", "AMD64") else None
    if target == "arm64":
        if mach in ("aarch64", "arm64"):
            return [bin_path]
        qa = shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static")
        return [qa, bin_path] if qa else None
    return None


def _build_adversarial_x86(lib_objs, start_lines, start_proof, carol_ocl_bytes, tmp_dir, tag="adv"):
    """Emit a static x86-64 ELF64 carrying a crafted `_start` without running link-time self-audit."""
    start_o = x86_asm.build_elf("_start", "_start", start_lines, [], [])
    carol_text = carol_ocl_bytes.decode("utf-8")
    merged_text = bytearray()
    merged_rodata = bytearray()
    defined_funcs = {}
    topo_order = []
    reloc_recs = []
    pure_spec_chunks = []
    pure_proof_chunks = []

    for idx, (alias, o_bytes) in enumerate(lib_objs):
        elf = ode_audit.parse_elf64(o_bytes)
        lib_ocl_text = elf["by_name"][".accord"][0]["body"].decode("utf-8")
        p_order, helper_spec, raw_proof = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
        combined_lib = (helper_spec + "\n\n" if helper_spec.strip() else "") + lib_ocl_text
        def_map, priv_defs = ode_audit.match_definitions(combined_lib, carol_text, f"lib{idx}")
        tsec = elf["by_name"][".text"][0]
        t_idx = tsec["idx"]
        exp_sym = [s for s in elf["symbols"] if s["shndx"] == t_idx and s["bind"] == ode_audit.STB_GLOBAL and s["name"]][0]["name"]
        loc_syms = [s for s in elf["symbols"] if s["shndx"] == t_idx and s["bind"] == ode_audit.STB_LOCAL and s["name"] and s["type"] in (0, ode_audit.STT_FUNC)]
        sym_map = {exp_sym: alias}
        for ls in loc_syms:
            sym_map[ls["name"]] = f"lib{idx}_{ls['name']}"
        pad_len = (-len(merged_text)) % 16
        merged_text += b"\x90" * pad_len
        text_base = len(merged_text)
        merged_text += tsec["body"]
        ro_secs = elf["by_name"].get(".rodata", [])
        ro_idx = ro_secs[0]["idx"] if ro_secs else -1
        ro_base = 0
        if ro_secs:
            ro_pad = (-len(merged_rodata)) % 64
            merged_rodata += bytes(ro_pad)
            ro_base = len(merged_rodata)
            merged_rodata += ro_secs[0]["body"]
        syms = elf["symbols"]
        for sym in syms:
            if sym["shndx"] == t_idx and sym["name"] in sym_map:
                defined_funcs[sym_map[sym["name"]]] = (text_base + sym["value"], sym["size"], False)
        for s in elf["sections"]:
            if s["type"] == ode_audit.SHT_RELA and s["info"] == t_idx:
                for pos in range(0, len(s["body"]), 24):
                    r_off, r_info, r_addend = struct.unpack_from("<QQq", s["body"], pos)
                    r_type = r_info & 0xFFFFFFFF
                    rsym = syms[r_info >> 32]
                    if r_type == ode_audit.R_X86_64_PC32 and ro_idx >= 0 and rsym["shndx"] == ro_idx:
                        reloc_recs.append(("rodata", text_base + r_off, r_type, ro_base + rsym["value"] + r_addend))
                    else:
                        reloc_recs.append(("call", text_base + r_off, r_type, sym_map[rsym["name"]], r_addend))
        lib_order = p_order if p_order is not None else [exp_sym]
        for fn in lib_order:
            topo_order.append(sym_map[fn])
        lib_blocks, full_def_map = ode_exec._build_lib_ode2_chunks(
            lib_ocl_text, helper_spec, exp_sym, sym_map, def_map, priv_defs, idx
        )
        pure_spec_chunks.extend(lib_blocks)
        pure_proof_chunks.append(ode_exec._rewrite_proof_sections(raw_proof.decode("utf-8"), sym_map, full_def_map))

    s_elf = ode_audit.parse_elf64(start_o)
    stsec = s_elf["by_name"][".text"][0]
    st_idx = stsec["idx"]
    merged_text += b"\x90" * ((-len(merged_text)) % 16)
    start_text_base = len(merged_text)
    merged_text += stsec["body"]
    s_syms = s_elf["symbols"]
    start_sym = [s for s in s_syms if s["shndx"] == st_idx and s["name"] == "_start"][0]
    start_off = start_text_base + start_sym["value"]
    start_sz = start_sym["size"] or (len(stsec["body"]) - start_sym["value"])
    defined_funcs["_start"] = (start_off, start_sz, True)
    topo_order.append("_start")
    for s in s_elf["sections"]:
        if s["type"] == ode_audit.SHT_RELA and s["info"] == st_idx:
            for pos in range(0, len(s["body"]), 24):
                r_off, r_info, r_addend = struct.unpack_from("<QQq", s["body"], pos)
                r_type = r_info & 0xFFFFFFFF
                rsym = s_syms[r_info >> 32]
                reloc_recs.append(("call", start_text_base + r_off, r_type, rsym["name"], r_addend))

    hdr_and_phdrs = 64 + 3 * 56
    ro_file_off = ode_exec._up(hdr_and_phdrs, 64)
    ro_vaddr = ode_exec.LOAD_BASE + ro_file_off
    ro_seg_size = ode_exec._up(max(ro_file_off + len(merged_rodata), ode_exec.PAGE), ode_exec.PAGE)
    text_vaddr = ode_exec.LOAD_BASE + ro_seg_size
    for rec in reloc_recs:
        if rec[0] == "rodata":
            _, r_off, _, ro_disp = rec
            struct.pack_into("<i", merged_text, r_off, (ro_vaddr + ro_disp) - (text_vaddr + r_off))
        else:
            _, r_off, _, tgt_nm, r_add = rec
            tgt_va = text_vaddr + defined_funcs[tgt_nm][0]
            struct.pack_into("<i", merged_text, r_off, (tgt_va + r_add) - (text_vaddr + r_off))

    helper_spec_bundle = "\n\n".join(pure_spec_chunks).strip()
    all_raw = "\n".join(c.strip() for c in pure_proof_chunks if c.strip()) + "\n" + start_proof.strip() + "\n"
    proof_bundle = ode_audit.format_proof_bundle(topo_order, helper_spec_bundle, all_raw).encode("utf-8")
    sym_entries = [
        {"name": nm, "vaddr": text_vaddr + off, "size": sz, "global": is_g}
        for nm, (off, sz, is_g) in defined_funcs.items()
    ]
    exec_bytes, _, _ = ode_exec._emit_static_elf64(
        ode_audit.EM_X86_64, bytes(merged_text), bytes(merged_rodata),
        sym_entries, text_vaddr + start_off, carol_ocl_bytes, proof_bundle,
    )
    out_p = os.path.join(tmp_dir, f"{tag}.bin")
    with open(out_p, "wb") as f:
        f.write(exec_bytes)
    return out_p


class TestB3StdinExecutables(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_b3exec_suite_")
        cls.td = cls._td.name
        cls.vmode = 'both'
        cls.libs = {}
        cls.bins = {}
        cls.audit_res = {}
        for tgt, arch, carol_path in [
            ("x86-64", "x86_64", CAROL_X86),
            ("arm64", "arm64", CAROL_ARM),
        ]:
            a_o = os.path.join(cls.td, f"alice_{tgt}.o")
            b_o = os.path.join(cls.td, f"bob_hex_{tgt}.o")
            ra = ode_audit.pack_verified(
                ALICE_B3, a_o, fn_name="blake3_one_chunk",
                target=arch, c_abi=True, stores=STD_STORES, verifier=cls.vmode,
            )
            rb = ode_audit.pack_verified(
                BOB_HEX, b_o, fn_name="hex64_nl",
                target=arch, c_abi=True, stores=STD_STORES, verifier=cls.vmode,
            )
            assert ra["verdict"] == "shown", ra
            assert rb["verdict"] == "shown", rb
            with open(a_o, "rb") as f:
                ab = f.read()
            with open(b_o, "rb") as f:
                bb = f.read()
            cb = carol_path.read_bytes()
            cls.libs[tgt] = [("blake3_one_chunk", ab), ("hex64_nl", bb)]
            out_bin = os.path.join(cls.td, f"b3stdin_{tgt}")
            needs = ode_link.orders(ORDERS/'1k'/arch)
            runner = ode_exec_prove.runner(tgt, needs, cb, False, bb)
            eb, res = ode_link.link(ode_link.archive([ab]), runner, needs, cb, out_bin)
            cls.bins[tgt] = (out_bin, eb, carol_path)
            cls.audit_res[tgt] = res

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def _assert_both_refused(self, res, label):
        self.assertEqual(res["verdict"], "refused", f"{label}: unexpectedly accepted: {res}")
        if self.vmode == "both" and res.get("verifiers"):
            self.assertIn("odeverify", res["verifiers"], label)
            self.assertIn("verify2", res["verifiers"], label)
            self.assertFalse(res["verifiers"]["odeverify"]["ok"], f"{label}: Lean accepted")
            self.assertFalse(res["verifiers"]["verify2"]["ok"], f"{label}: Rust accepted")

    def test_01_dual_isa_dual_verifier_and_cli_audit(self):
        """Both x86-64 and AArch64 static executables pass Lean + Rust direct `.acc` verification
        and standard `ode_tool.py audit` CLI."""
        for tgt in ("x86-64", "arm64"):
            out_bin, eb, carol_path = self.bins[tgt]
            res = self.audit_res[tgt]
            self.assertEqual(res["verdict"], "shown", res)
            self.assertEqual(res["coverage"]["functions"], 6)
            self.assertEqual(res["coverage"]["pure_callees"], 5)
            self.assertEqual(res["coverage"]["code_bytes"], res["coverage"]["text_bytes"])
            if self.vmode == "both":
                self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                self.assertTrue(res["verifiers"]["verify2"]["ok"])

            # Verify direct `ode_exec.audit_executable`, CLI `ode_tool.py audit`, and that
            # `ode_audit.audit_binary` remains strictly `ET_REL`-only for library objects.
            r2 = ode_exec.audit_executable(out_bin, expect_ocl_path=str(carol_path), verifier=self.vmode)
            self.assertEqual(r2["verdict"], "shown", r2)
            r_rel = ode_audit.audit_binary(out_bin, verifier=self.vmode)
            self.assertEqual(r_rel["verdict"], "refused")
            self.assertIn("ET_REL", str(r_rel["errors"]))
            proc = subprocess.run(
                [sys.executable, str(ROOT / "lang" / "ode_tool.py"), "audit",
                 out_bin, "--contract", str(carol_path), "--verifier", self.vmode],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("VERDICT:           shown", proc.stdout)
            self.assertIn("100% of .text", proc.stdout)

    def test_entry_and_library_use_the_same_row_rules(self):
        for tgt, (out_bin, _, order) in self.bins.items():
            replay = ode_exec.replay_entry
            with patch.object(ode_exec, 'replay_entry', wraps=replay) as observe:
                self.assertEqual(ode_exec.audit_executable(out_bin, expect_ocl_path=str(order),
                                                           verifier='both')['verdict'], 'shown')
            _, arch, expected, embedded, rows, proof, verifier = observe.call_args.args
            header, entry = proof.split(b'for _start\n')
            # Pick a 2-row unit-sum `q` or explicit `q ... | ...` line to exercise step parsing.
            qlines = [l for l in entry.splitlines() if l.startswith(b'q ') and len(l.split()) == 3]
            self.assertTrue(qlines, entry[:400])
            qline = qlines[0] + b'\n'
            q_expl = qlines[0] + b' | 0 1 1 1 1\n'
            def check(body, ok, reason=''):
                with self.subTest(target=tgt, body=body[:42], ok=ok):
                    response = replay(self.td, arch, expected, embedded, rows,
                                      header+b'for _start\n'+body, verifier)
                    self.assertEqual(set(response), {'odeverify','verify2'})
                    for name, item in response.items():
                        with self.subTest(reader=name):
                            self.assertEqual(item['returncode'], 0 if ok else 1, item['output'][:200])
                            self.assertEqual(item['ok'], ok)
                            self.assertIn(reason, item['output'])
            check(entry.replace(b'\n', b'\r\n'), True)
            check(entry.rstrip(b'\n'), True)
            check(entry.rstrip(b'\n')+b'\r', False, 'ASCII space')
            check(entry.replace(b'\n', b'\r\r\n', 1), False, 'ASCII space')
            check(entry.replace(b'eplace ', b'eplace +', 1), False)
            check(entry.replace(b'-1152', b'-0x480'), True)
            self.assertIn(b'd -8192 0:1\n', entry)
            check(entry.replace(b'd -8192 0:1\n', b'd -0x2000 0:1\n', 1), True)
            check(entry.replace(b'd -8192 0:1\n', b'd -0X2000 0:1\n', 1), False)
            check(entry.replace(b'd -8192 0:1\n', b'd -8192 0:1 1:0\n', 1), False, 'zero')
            check(entry.replace(b'd -8192 0:1\n', b'd -8192 0:1 0:1\n', 1), False, 'increasing')
            check(entry.replace(b'd -8192 0:1\n', b'd -8192 65536:1\n', 1), False)
            check(entry.replace(qline, q_expl, 1), True)
            check(entry.replace(qline, qlines[0]+b' | 00 01 01 01 01\n', 1), True)
            w = str(2**160).encode()
            check(entry.replace(qline, qlines[0]+b' | 0 '+w+b' 1 '+w+b' '+w+b'\n', 1), True)
            base_steps = [b'0', b'1', b'1', b'1', b'1']
            for i, word in enumerate(base_steps):
                for prefix in (b'0x', b'+', b'-', b'0_'):
                    toks = list(base_steps)
                    toks[i] = prefix+word
                    check(entry.replace(qline, qlines[0]+b' | '+b' '.join(toks)+b'\n', 1), False)
            for extra in (b'esplit 0 999999\n', b'efold 0 0 f false false (num 1) | 999999\n',
                          b'q 999999\n', b'qdead 999999\n'):
                check(entry+extra, False, 'row id')
            for extra in (b'r 0\n', b'edead\n', b's 0 1 1 1 1\n', b'q\n', b'qdead\n', b'q 0 |\n'):
                check(entry+extra, False)

    def test_02_live_linux_execution_vectors_trickle_and_io_error(self):
        """On Linux x86-64, execute the verified static binary live on all 17 official BLAKE3
        vectors (0..1024 B), a 1-byte trickled pipe (short reads), and closed stdout (I/O error)."""
        if platform.system() != "Linux" or platform.machine() not in ("x86_64", "AMD64"):
            self.skipTest("live execution requires Linux x86-64")
        out_bin, eb, _ = self.bins["x86-64"]
        elf = ode_exec.parse_elf64_exec(eb)
        self.assertEqual([p["type"] for p in elf["phdrs"]], [ode_exec.PT_LOAD, ode_exec.PT_LOAD, ode_exec.PT_GNU_STACK])
        self.assertEqual(elf["phdrs"][0]["flags"], ode_exec.PF_R)
        self.assertEqual(elf["phdrs"][1]["flags"], ode_exec.PF_R | ode_exec.PF_X)
        self.assertEqual(elf["phdrs"][2]["flags"], ode_exec.PF_R | ode_exec.PF_W)

        with open(VECTORS, encoding="utf-8") as f:
            vectors = [c for c in json.load(f)["cases"] if c["input_len"] <= 1024]
        self.assertEqual(len(vectors), 17)
        for case in vectors:
            n = case["input_len"]
            msg = bytes(i % 251 for i in range(n))
            want = (case["hash"][:64] + "\n").encode("ascii")
            p = subprocess.run([out_bin], input=msg, capture_output=True, check=False)
            self.assertEqual(p.returncode, 0, f"len={n}: rc={p.returncode}")
            self.assertEqual(p.stdout, want, f"len={n}")
            self.assertEqual(p.stderr, b"")

        # Short-read trickle test: write 197 bytes one byte at a time across a live OS pipe.
        case65 = next(c for c in vectors if c["input_len"] == 65)
        msg65 = bytes(i % 251 for i in range(65))
        want65 = (case65["hash"][:64] + "\n").encode("ascii")
        r_fd, w_fd = os.pipe()
        proc = subprocess.Popen([out_bin], stdin=r_fd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        os.close(r_fd)
        def _trickle():
            try:
                for b in msg65:
                    os.write(w_fd, bytes([b]))
                    time.sleep(0.0005)
            finally:
                os.close(w_fd)
        th = threading.Thread(target=_trickle)
        th.start()
        out, err = proc.communicate()
        th.join()
        self.assertEqual(proc.returncode, 0)
        self.assertEqual(out, want65)
        self.assertEqual(err, b"")

        # I/O error exit test: close fd 1 in child so `write(1, ...)` returns -EBADF -> exit(1).
        def _close_stdout():
            os.close(1)
        p_err = subprocess.run(
            [out_bin], input=b"", stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            preexec_fn=_close_stdout, check=False,
        )
        self.assertEqual(p_err.returncode, 1)

    def test_03_refuse_forbidden_syscall_and_wrong_fd(self):
        """Proposal §7 Control 1: forbidden syscall (`openat` 257) and wrong fd (`write(2, ...)`)
        are refused by both Lean and Rust."""
        carol_bytes = CAROL_X86.read_bytes()
        # 1a: openat(257)
        p1 = _build_adversarial_x86(
            self.libs["x86-64"],
            ["sub rsp, 128", "mov rax, 257", "mov rdi, 0", "mov rsi, rsp", "mov rdx, 0", "syscall",
             "mov rax, 231", "mov rdi, 1", "syscall"],
            "for _start\n", carol_bytes, self.td, "adv_openat",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p1, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "openat",
        )
        # 1b: write(2, ...) to stderr
        p2 = _build_adversarial_x86(
            self.libs["x86-64"],
            ["sub rsp, 128", "mov rax, 1", "mov rdi, 2", "mov rsi, rsp", "mov rdx, 1", "syscall",
             "mov rax, 231", "mov rdi, 0", "syscall"],
            "for _start\n", carol_bytes, self.td, "adv_fd2",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p2, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "write_fd2",
        )

    def test_04_refuse_single_read_and_single_write_shortcuts(self):
        """Proposal §7 Control 2: assuming a single `read` or single `write` completes is refused
        by both Lean and Rust."""
        carol_bytes = CAROL_X86.read_bytes()
        # 2a: single `read` without looping for EOF
        p1 = _build_adversarial_x86(
            self.libs["x86-64"],
            ["sub rsp, 1152", "mov rax, 0", "mov rdi, 0", "mov rsi, rsp", "mov rdx, 1025", "syscall",
             "cmp rax, 1025", "ja .Lerr", "lea rdi, [rsp + 1040]", "mov rsi, rsp", "mov rdx, rax",
             "call blake3_one_chunk", "lea rdi, [rsp + 1072]", "lea rsi, [rsp + 1040]", "call hex64_nl",
             "mov rax, 1", "mov rdi, 1", "lea rsi, [rsp + 1072]", "mov rdx, 65", "syscall",
             "mov rax, 231", "mov rdi, 0", "syscall",
             ".Lerr:", "mov rax, 231", "mov rdi, 1", "syscall"],
            "for _start\n", carol_bytes, self.td, "adv_single_read",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p1, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "single_read",
        )
        # 2b: single `write` without short-write loop (valid read loop, then one `write` and `exit_group(0)`)
        p2 = _build_adversarial_x86(
            self.libs["x86-64"],
            ["sub rsp, 1152", "mov rbx, 0",
             ".Lrl:", "mov rax, 0", "mov rdi, 0", "mov rsi, rsp", "add rsi, rbx", "mov rdx, 1025", "sub rdx, rbx", "syscall",
             "cmp rax, 0", "je .Lrd", "cmp rax, 1025", "ja .Le", "add rbx, rax", "jmp .Lrl",
             ".Lrd:", "lea rdi, [rsp + 1040]", "mov rsi, rsp", "mov rdx, rbx", "call blake3_one_chunk",
             "lea rdi, [rsp + 1072]", "lea rsi, [rsp + 1040]", "call hex64_nl",
             "mov rax, 1", "mov rdi, 1", "lea rsi, [rsp + 1072]", "mov rdx, 65", "syscall",
             "cmp rax, 65", "ja .Le",
             "mov rax, 231", "mov rdi, 0", "syscall",
             ".Le:", "mov rax, 231", "mov rdi, 1", "syscall"],
            "for _start\n", carol_bytes, self.td, "adv_single_write",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p2, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "single_write",
        )

    def test_05_refuse_ignored_errno_and_fake_error_exit(self):
        """Proposal §7 Controls 3 & 4: ignoring negative errno to exit 0, and faking nonzero
        exit when no kernel error occurred (`failed == false`), are both refused."""
        carol_bytes = CAROL_X86.read_bytes()
        # 4: unconditionally exit_group(1) without any kernel error
        p_fake = _build_adversarial_x86(
            self.libs["x86-64"],
            ["mov rax, 231", "mov rdi, 1", "syscall"],
            "for _start\n", carol_bytes, self.td, "adv_fake_err",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p_fake, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "fake_exit_1",
        )
        # 3: exit_group(0) right after read(0, ...) error branch
        p_ign = _build_adversarial_x86(
            self.libs["x86-64"],
            ["sub rsp, 128", "mov rax, 0", "mov rdi, 0", "mov rsi, rsp", "mov rdx, 16", "syscall",
             "mov rax, 231", "mov rdi, 0", "syscall"],
            "for _start\n", carol_bytes, self.td, "adv_ignore_errno",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p_ign, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "ignore_errno",
        )

    def test_06_refuse_missing_newline_ret_and_stack_overflow(self):
        """Proposal §7 Controls 5 & 6: writing only 64 bytes (missing newline), `ret` from `_start`,
        and exceeding declared `stack(8192)` are refused by both Lean and Rust."""
        carol_bytes = CAROL_X86.read_bytes()
        # 6a: `ret` in `_start`
        p_ret = _build_adversarial_x86(
            self.libs["x86-64"],
            ["ret"],
            "for _start\n", carol_bytes, self.td, "adv_ret",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p_ret, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "ret_in_start",
        )
        # 6b: stack overflow (`sub rsp, 9000` > `stack(8192)`)
        p_stk = _build_adversarial_x86(
            self.libs["x86-64"],
            ["sub rsp, 9000", "mov rax, 231", "mov rdi, 0", "syscall"],
            "for _start\n", carol_bytes, self.td, "adv_stack_ovf",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p_stk, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "stack_overflow",
        )
        # 5: exit_group(0) after writing only 64 bytes instead of 65 (reuse valid read loop + calls!)
        p_64 = _build_adversarial_x86(
            self.libs["x86-64"],
            ["sub rsp, 1152", "mov rbx, 0",
             ".Lrl:", "mov rax, 0", "mov rdi, 0", "mov rsi, rsp", "add rsi, rbx", "mov rdx, 1025", "sub rdx, rbx", "syscall",
             "cmp rax, 0", "je .Lrd", "cmp rax, 1025", "ja .Le", "add rbx, rax", "jmp .Lrl",
             ".Lrd:", "lea rdi, [rsp + 1040]", "mov rsi, rsp", "mov rdx, rbx", "call blake3_one_chunk",
             "lea rdi, [rsp + 1072]", "lea rsi, [rsp + 1040]", "call hex64_nl", "mov rbx, 0",
             ".Lwl:", "cmp rbx, 64", "je .Lwd", "mov rax, 1", "mov rdi, 1", "lea rsi, [rsp + 1072]", "add rsi, rbx",
             "mov rdx, 64", "sub rdx, rbx", "syscall", "cmp rax, 64", "ja .Le", "add rbx, rax", "jmp .Lwl",
             ".Lwd:", "mov rax, 231", "mov rdi, 0", "syscall",
             ".Le:", "mov rax, 231", "mov rdi, 1", "syscall"],
            "for _start\n", carol_bytes, self.td, "adv_64bytes",
        )
        self._assert_both_refused(
            ode_exec.audit_executable(p_64, expect_ocl_path=str(CAROL_X86), verifier=self.vmode),
            "missing_newline_64bytes",
        )

    def test_07_refuse_mismatched_carol_contract(self):
        """Proposal §7 Control 9: auditing against a modified Carol `.acc` fails closed."""
        out_bin, _, carol_path = self.bins["x86-64"]
        bad_ocl = os.path.join(self.td, "carol_bad.acc")
        with open(bad_ocl, "wb") as f:
            f.write(carol_path.read_bytes().replace(b"stack(8192)", b"stack(4096)"))
        r1 = ode_exec.audit_executable(out_bin, expect_ocl_path=bad_ocl, verifier=self.vmode)
        self.assertEqual(r1["verdict"], "refused")
        self.assertTrue(any("do not match Carol" in e for e in r1["errors"]), r1["errors"])
        # Wrong architecture contract (arm64 `.acc` against x86-64 binary)
        r2 = ode_exec.audit_executable(out_bin, expect_ocl_path=str(CAROL_ARM), verifier=self.vmode)
        self.assertEqual(r2["verdict"], "refused")

    def test_08_refuse_all_malformed_elf_containers_and_code_tamper(self):
        """Proposal §7 Control 8: every Table 3 static ELF64 container violation and 1-byte `.text`
        tampering is refused."""
        _, good_bytes, carol_path = self.bins["x86-64"]
        elf = ode_exec.parse_elf64_exec(good_bytes)
        phoff = struct.unpack_from("<Q", good_bytes, 32)[0]
        shoff = struct.unpack_from("<Q", good_bytes, 40)[0]

        def _check_mut(tag, mutate_fn, expect_verifiers=False):
            buf = bytearray(good_bytes)
            mutate_fn(buf)
            p = os.path.join(self.td, f"mut_{tag}.bin")
            with open(p, "wb") as f:
                f.write(buf)
            res = ode_exec.audit_executable(p, expect_ocl_path=str(carol_path), verifier=self.vmode)
            if expect_verifiers:
                self._assert_both_refused(res, tag)
            else:
                self.assertEqual(res["verdict"], "refused", f"{tag}: unexpectedly accepted: {res}")

        # 8a: PT_INTERP (type=3) on phdr 0
        _check_mut("pt_interp", lambda b: struct.pack_into("<I", b, phoff, 3))
        # 8b: PT_DYNAMIC (type=2) on phdr 0
        _check_mut("pt_dynamic", lambda b: struct.pack_into("<I", b, phoff, 2))
        # 8c: RWX executable PT_LOAD (phdr 1 p_flags = PF_R|PF_W|PF_X = 7)
        _check_mut("rwx_load", lambda b: struct.pack_into("<I", b, phoff + 56 + 4, 7))
        # 8d: Executable PT_GNU_STACK (phdr 2 p_flags = 7)
        _check_mut("exec_stack", lambda b: struct.pack_into("<I", b, phoff + 2 * 56 + 4, 7))
        # 8e: SHT_INIT_ARRAY (type=14) injected on `.accord` shdr (or any section)
        ocl_idx = elf["by_name"][".accord"][0]["idx"]
        _check_mut("init_array", lambda b: struct.pack_into("<I", b, shoff + ocl_idx * 64 + 4, 14))
        # 8f: e_entry shifted off `_start`
        _check_mut("bad_entry", lambda b: struct.pack_into("<Q", b, 24, elf["entry"] + 1))
        # 8g: Non-NOP padding byte (`0xCC` INT3) injected into inter-function `.text` alignment gap
        tsec = elf["by_name"][".text"][0]
        fn_spans = sorted(
            (s["value"] - tsec["addr"], s["value"] - tsec["addr"] + s["size"])
            for s in elf["symbols"]
            if s["shndx"] == tsec["idx"] and s["name"] and s["size"] > 0
        )
        pad_gap_off = next(
            tsec["offset"] + fn_spans[k][1]
            for k in range(len(fn_spans) - 1)
            if fn_spans[k][1] < fn_spans[k + 1][0]
        )
        self.assertEqual(good_bytes[pad_gap_off], 0x90)
        _check_mut("non_nop_pad", lambda b: b.__setitem__(pad_gap_off, 0xCC))
        # 8h: Tamper 1 byte inside verified `_start` (`exit_group(0)` -> `exit_group(1)`) -> BOTH Lean & Rust refuse!
        start_sym = next(s for s in elf["symbols"] if s["name"] == "_start")
        start_file_off = tsec["offset"] + (start_sym["value"] - tsec["addr"])
        start_body = good_bytes[start_file_off:start_file_off + start_sym["size"]]
        # Locate `mov rdi, 0` right before `syscall` in `.Lwrite_done` (`bf 00 00 00 00` or `48 c7 c7 00 00 00 00`).
        needle = b"\x0f\x05"
        # Find second-to-last `syscall` (`write_done`), flip the preceding immediate byte `00` -> `01` (`exit_group(1)`).
        syscalls = []
        pos = 0
        while True:
            k = start_body.find(needle, pos)
            if k < 0:
                break
            syscalls.append(k)
            pos = k + 2
        self.assertGreaterEqual(len(syscalls), 4)
        wd_imm_off = start_file_off + syscalls[-2] - 4
        self.assertEqual(good_bytes[wd_imm_off], 0)
        _check_mut("tamper_exit_code", lambda b: b.__setitem__(wd_imm_off, 1), expect_verifiers=True)

    def test_09_prove_caller_before_alice_and_swap_implementations(self):
        """Bob proves `_start` from canonical `.acc` contracts alone before Alice delivers any `.o`.
        Then two completely different Alice BLAKE3 libraries (`alice_blake3.ode` and
        `alice_blake3_alt.ode`) sharing the exact same 52-char canonical contract ID are linked
        with Bob's exact same `_start` object and proof without re-proving, verified by both Lean
        and Rust against Carol's exact same `.acc` on both x86-64 and AArch64, and executed live
        on Linux x86-64."""
        for tgt, arch, carol_path in [
            ("x86-64", "x86_64", CAROL_X86),
            ("arm64", "arm64", CAROL_ARM),
        ]:
            with self.subTest(target=tgt):
                needs = ode_link.orders(ORDERS/'1k'/arch)
                carol_bytes = carol_path.read_bytes()
                runner = ode_exec_prove.runner(tgt, needs, carol_bytes, False, self.libs[tgt][1][1])
                self.assertIsNone(ode_link.audit(runner, needs, carol_bytes)['verdict'])

                # Phase 2: Alice #2 independently builds and packs a completely different BLAKE3 library.
                a2_o = os.path.join(self.td, f"alice2_{tgt}.o")
                r2 = ode_audit.pack_verified(
                    ALICE_B3_ALT, a2_o, fn_name="blake3_one_chunk_v2",
                    target=arch, c_abi=True, stores=STD_STORES, verifier=self.vmode,
                )
                self.assertEqual(r2["verdict"], "shown", r2)
                self.assertIn(r2['symbol'], needs)
                with open(a2_o, "rb") as f:
                    a2_bytes = f.read()
                a1_bytes = self.libs[tgt][0][1]
                self.assertNotEqual(a1_bytes, a2_bytes)

                # Phase 3: Link the identical runner archive against either delivery.
                bin1 = os.path.join(self.td, f"swap_a1_{tgt}")
                bin2 = os.path.join(self.td, f"swap_a2_{tgt}")
                eb1, res1 = ode_link.link(ode_link.archive([a1_bytes]), runner, needs, carol_bytes, bin1)
                eb2, res2 = ode_link.link(ode_link.archive([a2_bytes]), runner, needs, carol_bytes, bin2)
                self.assertEqual(res1["verdict"], "shown", res1)
                self.assertEqual(res2["verdict"], "shown", res2)
                self.assertNotEqual(eb1, eb2)
                self.assertNotEqual(res1["coverage"]["instructions"], res2["coverage"]["instructions"])
                if self.vmode == "both":
                    self.assertTrue(res2["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res2["verifiers"]["verify2"]["ok"])

                # The program has every function that it calls. Neither they nor the program itself can also be assumed to keep
                # a contract; another function can.
                jobs, replay = [], ode_exec.replay_entry
                with patch.object(ode_exec, "replay_entry", lambda *a, **k: jobs.append(a) or replay(*a, **k)):
                    ode_exec.audit_executable(bin1, str(carol_path), verifier="both")
                (_, target, expected, embedded, rows, proof, _), = jobs
                there = next(r.split()[1] for r in rows if r.startswith("fn "))
                plain = ode_canon.canonicalize("contract (x: u64) -> u64 { ensures result == x stack(0) }")["canonical"]
                with tempfile.TemporaryDirectory() as tmp:
                    for name, ok in (("accord_x", True), (there, False), ("_start", False)):
                        checks = replay(tmp, target, expected, embedded, [f"assume {name}", *rows], proof, "both", assumed={name: (plain, {})})
                        self.assertEqual([r["ok"] for r in checks.values()], [ok, ok], checks)
                    # The contract that the program has inside is the one that is expected.
                    for inside, ok in ((embedded, True), (embedded + b"\n", False)):
                        checks = replay(tmp, target, expected, inside, rows, proof, "both")
                        self.assertEqual([r["ok"] for r in checks.values()], [ok, ok], checks)

                # Phase 4: Execute the swapped Alice #2 binary live on Linux x86-64.
                if tgt == "x86-64" and platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64"):
                    with open(VECTORS, encoding="utf-8") as f:
                        vectors = [c for c in json.load(f)["cases"] if c["input_len"] <= 1024]
                    for case in vectors:
                        n = case["input_len"]
                        msg = bytes(i % 251 for i in range(n))
                        want = (case["hash"][:64] + "\n").encode("ascii")
                        p = subprocess.run([bin2], input=msg, capture_output=True, check=False)
                        self.assertEqual(p.returncode, 0)
                        self.assertEqual(p.stdout, want)
                        self.assertEqual(p.stderr, b"")

    def test_10_streaming_holy_grail_pre_delivery_swap_and_35_vectors(self):
        """Full 16-exabyte streaming BLAKE3 Holy Grail:
        Bob proves streaming `_start` once from `.acc` contracts before any Alice `.o` exists;
        Alice Streaming #1 (`alice_blake3_stream.ode`) and Alice Streaming #2
        (`alice_blake3_stream_alt.ode`) share all 5 exact 52-char canonical contract IDs on both
        x86-64 and AArch64 while compiling to different machine code; Bob links the exact same
        pre-proved `_start` + proof with both Alices (zero re-proving), both pass Lean + Rust
        directly on Carol's raw streaming `.acc` bytes, and on Linux x86-64 both pass all 35/35
        official BLAKE3 test vectors (0 B .. 102,400 B), a 2,049-byte cross-chunk trickled pipe,
        and closed-stdout `-EBADF` clean nonzero exit."""
        fns = list(ode_exec_prove.STREAM_B3_SYMS)
        fns_v2 = [f + "_v2" for f in fns]
        for tgt, arch, carol_path in [
            ("x86-64", "x86_64", CAROL_STREAM_X86),
            ("arm64", "arm64", CAROL_STREAM_ARM),
        ]:
            with self.subTest(target=tgt):
                carol_bytes = carol_path.read_bytes()
                needs = ode_link.orders(ORDERS/'stream'/arch)
                runner = ode_exec_prove.runner(tgt, needs, carol_bytes, True, self.libs[tgt][1][1])
                checked = ode_link.audit(runner, needs, carol_bytes)
                self.assertIsNone(checked['verdict'], checked)
                self.assertEqual(set(checked['requires']), {k.removeprefix('accord_') for k in needs})
                start, formatter = ode_link.members(runner)
                proof = ode_audit.embedded_proof(ode_audit.parse_elf64(start))
                self.assertEqual(formatter, self.libs[tgt][1][1])

                # Pack both implementations only after checking the runner.
                a1_objs, a2_objs = [], []
                for fn, fn2 in zip(fns, fns_v2):
                    p1 = os.path.join(self.td, f"st1_{fn}_{tgt}.o")
                    p2 = os.path.join(self.td, f"st2_{fn}_{tgt}.o")
                    r1 = ode_audit.pack_verified(
                        ALICE_STREAM, p1, fn_name=fn, target=arch, c_abi=True, stores=STD_STORES, verifier=self.vmode,
                    )
                    r2 = ode_audit.pack_verified(
                        ALICE_STREAM_ALT, p2, fn_name=fn2, target=arch, c_abi=True, stores=STD_STORES, verifier=self.vmode,
                    )
                    self.assertEqual(r1["verdict"], "shown", (fn, tgt, r1))
                    self.assertEqual(r2["verdict"], "shown", (fn2, tgt, r2))
                    self.assertEqual(r1["contract_b32"], r2["contract_b32"], (fn, tgt))
                    with open(p1, "rb") as f:
                        o1 = f.read()
                    with open(p2, "rb") as f:
                        o2 = f.read()
                    if fn in ("b3_compute_carried_cv", "b3_store_cv", "b3_finalize"):
                        t1 = ode_audit.parse_elf64(o1)["by_name"][".text"][0]["body"]
                        t2 = ode_audit.parse_elf64(o2)["by_name"][".text"][0]["body"]
                        self.assertNotEqual(t1, t2, (fn, tgt))
                    a1_objs.append(o1)
                    a2_objs.append(o2)

                # Phase 3: Link exact same pre-proved `_start` + `bob_proof` with Alice #1 & Alice #2.
                bin1 = os.path.join(self.td, f"b3stream1_{tgt}")
                bin2 = os.path.join(self.td, f"b3stream2_{tgt}")
                eb1, res1 = ode_link.link(ode_link.archive(a1_objs), runner, needs, carol_bytes, bin1)
                eb2, res2 = ode_link.link(ode_link.archive(reversed(a2_objs)), runner, needs, carol_bytes, bin2)
                for exe in (eb1, eb2):
                    self.assertTrue(ode_audit.embedded_proof(ode_exec.parse_elf64_exec(exe)).endswith(proof))
                self._check_imports(runner, needs, carol_bytes, a1_objs)
                self.assertEqual(res1["verdict"], "shown", res1)
                self.assertEqual(res2["verdict"], "shown", res2)
                self.assertNotEqual(eb1, eb2)
                self.assertNotEqual(res1["coverage"]["instructions"], res2["coverage"]["instructions"])
                if self.vmode == "both":
                    self.assertTrue(res1["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res1["verifiers"]["verify2"]["ok"])
                    self.assertTrue(res2["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res2["verifiers"]["verify2"]["ok"])

                # Phase 4: Execute both streaming binaries LIVE across all 35 vectors
                # (native on Linux x86-64, and native or via `qemu-aarch64` on Linux AArch64).
                run1 = _exec_argv(tgt, bin1)
                run2 = _exec_argv(tgt, bin2)
                if run1 is not None and run2 is not None:
                    with open(VECTORS, encoding="utf-8") as f:
                        vectors = json.load(f)["cases"]
                    self.assertEqual(len(vectors), 35)
                    for label, cmd in (("Alice #1", run1), ("Alice #2", run2)):
                        for case in vectors:
                            n = case["input_len"]
                            msg = bytes(i % 251 for i in range(n))
                            want = (case["hash"][:64] + "\n").encode("ascii")
                            p = subprocess.run(cmd, input=msg, capture_output=True, check=False)
                            self.assertEqual(p.returncode, 0, (tgt, label, n))
                            self.assertEqual(p.stdout, want, (tgt, label, n))
                            self.assertEqual(p.stderr, b"", (tgt, label, n))
                    # Cross-chunk trickled pipe (2,049 bytes in 73-byte writes):
                    v2049 = next(c for c in vectors if c["input_len"] == 2049)
                    msg2 = bytes(i % 251 for i in range(2049))
                    want2 = (v2049["hash"][:64] + "\n").encode("ascii")
                    with subprocess.Popen(
                        run2, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE
                    ) as proc:
                        def _feed():
                            for off in range(0, len(msg2), 73):
                                proc.stdin.write(msg2[off:off + 73])
                                proc.stdin.flush()
                                time.sleep(0.002)
                            proc.stdin.close()
                        th = threading.Thread(target=_feed)
                        th.start()
                        out2 = proc.stdout.read()
                        err2 = proc.stderr.read()
                        proc.wait()
                        th.join()
                    self.assertEqual(proc.returncode, 0)
                    self.assertEqual(out2, want2)
                    self.assertEqual(err2, b"")
                    # Closed stdout (`-EBADF`) -> clean nonzero exit code 1:
                    p_err = subprocess.run(run2, input=b"hello", preexec_fn=lambda: os.close(1), check=False)
                    self.assertEqual(p_err.returncode, 1)

                # Phase 5 (x86-64 streaming adversarial controls):
                # (a) Auditing streaming binary against Carol's 1 KiB contract fails closed;
                # (b) Tampering the `efold` division witness fails in BOTH Lean and Rust;
                # (c) Tampering the `mem8` carry-byte displacement (`4512 -> 4511`) fails in BOTH Lean and Rust.
                if tgt == "x86-64":
                    res_mis = ode_exec.audit_executable(
                        bin1, expect_ocl_path=str(CAROL_X86), verifier=self.vmode
                    )
                    self.assertEqual(res_mis["verdict"], "refused")

                    ef_ln = next(l for l in proof.splitlines() if l.startswith(b"efold ") and b" | " in l)
                    ef_h, _, ef_id = ef_ln.partition(b" | ")
                    other_id = (b"0" * len(ef_id)) if ef_id != b"0" * len(ef_id) else (b"1" * len(ef_id))
                    with open(bin1, "rb") as f:
                        good_b = f.read()
                    elf = ode_exec.parse_elf64_exec(good_b)
                    psec = elf["by_name"][ode_audit.PROOF_SECTION][0]
                    p_ord, h_spec, r_pf = ode_audit.split_proof_bundle(psec["body"])
                    r_pf_bad = r_pf.replace(ef_ln, ef_h + b" | " + other_id, 1)
                    self.assertNotEqual(r_pf_bad, r_pf)
                    bad_bundle = ode_audit.format_proof_bundle(p_ord, h_spec, r_pf_bad.decode("utf-8")).encode("utf-8")
                    self.assertEqual(len(bad_bundle), len(psec["body"]))
                    mut1 = bytearray(good_b)
                    mut1[psec["offset"]:psec["offset"] + len(bad_bundle)] = bad_bundle
                    mp1 = os.path.join(self.td, "stream_bad_efold.bin")
                    with open(mp1, "wb") as f:
                        f.write(mut1)
                    res_ef = ode_exec.audit_executable(mp1, expect_ocl_path=str(CAROL_STREAM_X86), verifier=self.vmode)
                    self._assert_both_refused(res_ef, "streaming_tampered_efold_witness")

                    # Tamper the 4-byte displacement `4512` (0x000011a0) of `movzx eax, byte ptr [rsp + 4512]` -> `4511`!
                    tsec = elf["by_name"][".text"][0]
                    start_sym = next(s for s in elf["symbols"] if s["name"] == "_start")
                    s_off = tsec["offset"] + (start_sym["value"] - tsec["addr"])
                    s_body = good_b[s_off:s_off + start_sym["size"]]
                    disp_bytes = struct.pack("<I", 4512)
                    pos = s_body.find(disp_bytes)
                    self.assertGreaterEqual(pos, 0)
                    mut2 = bytearray(good_b)
                    mut2[s_off + pos:s_off + pos + 4] = struct.pack("<I", 4511)
                    mp2 = os.path.join(self.td, "stream_bad_mem8.bin")
                    with open(mp2, "wb") as f:
                        f.write(mut2)
                    res_m8 = ode_exec.audit_executable(mp2, expect_ocl_path=str(CAROL_STREAM_X86), verifier=self.vmode)
                    self._assert_both_refused(res_m8, "streaming_tampered_mem8_carry_byte")

    def test_same_code_different_valid_contract(self):
        """A new, valid stack promise is a different order even for the same code."""
        p = Path(self.td)
        src = p/'changed.ode'
        text = Path(ALICE_B3).read_text()
        self.assertEqual(text.count('stack(4096)'), 1)
        src.write_text(text.replace('stack(4096)', 'stack(4112)'))
        for target, arch, path in [('arm64', 'arm64', CAROL_ARM), ('x86-64', 'x86_64', CAROL_X86)]:
            needs = ode_link.orders(ORDERS/'1k'/arch)
            order = path.read_bytes()
            original, fmt = (raw for _, raw in self.libs[target])
            runner = ode_exec_prove.runner(target, needs, order, False, fmt)
            new = p/'changed.o'
            result = ode_audit.pack_verified(str(src), str(new), fn_name='blake3_one_chunk', target=arch,
                                             c_abi=True, stores=STD_STORES, verifier='both')
            self.assertEqual(result['verdict'], 'shown')
            before, after = map(ode_audit.parse_elf64, [original, new.read_bytes()])
            self.assertEqual(before['by_name']['.text'][0]['body'], after['by_name']['.text'][0]['body'])
            different = {result['symbol']:after['by_name']['.accord'][0]['body']}
            self.assertNotEqual(needs, different)
            other = ode_link.archive([new.read_bytes()])
            self.assertEqual(ode_link.audit(other, different)['verdict'], 'shown')
            for selection in [needs, different]:
                with self.assertRaises(ValueError):
                    ode_link.link(other, runner, selection, order, p/'bad-program')
                self.assertFalse((p/'bad-program').exists())
            opposite = 'arm64' if target == 'x86-64' else 'x86-64'
            wrong = ode_link.archive([ode_link.members(runner)[0], self.libs[opposite][1][1]])
            self.assertEqual(ode_link.audit(wrong, needs, order)['verdict'], 'refused')

    def _check_imports(self, runner, needs, order, objects):
        """No header proof can stand in for an actual callee or a closed verdict."""
        start, fmt = ode_link.members(runner)
        pf = ode_audit.embedded_proof(ode_audit.parse_elf64(start))
        captured = []
        replay = ode_exec.replay_entry

        def observe(tmp, target, expected, embedded, rows, proof, verifier, *, assumed):
            captured.append((target, expected, embedded, rows, proof, assumed))
            return replay(tmp, target, expected, embedded, rows, proof, verifier, assumed=assumed)

        with patch.object(ode_exec, 'replay_entry', observe):
            receipt = ode_link.audit(runner, needs, order)
        self.assertIsNone(receipt['verdict'])
        (target, expected, embedded, rows, proof, given), = captured
        names = list(given)
        self.assertEqual({name: text.encode() for name, (text, _) in given.items()}, needs)
        self.assertEqual([row.split()[1] for row in rows if row.startswith('assume ')], names)
        self.assertTrue(proof.endswith(pf))
        bad_stack = expected.replace(b'stack(32768)', b'stack(16)')
        self.assertNotEqual(bad_stack, expected)
        # Each contract that is assumed has to be given, and is read from its own text: another text is refused, unless it
        # says the same of what is called. No proof and no instructions of such a function are taken.
        without = {k: v for k, v in given.items() if k != names[0]}
        other = given | {names[0]: (given[names[1]][0], given[names[0]][1])}
        code = ['fn ' + names[0], *(['machine arm64'] if target == 'arm64' else []), next(x for x in rows if x.startswith('i '))]
        at = next(i for i, x in enumerate(rows) if x.startswith('fn '))
        with tempfile.TemporaryDirectory() as tmp:
            fold = next(line for line in proof.splitlines() if line.startswith(b'efold ') and b'|' in line)
            marker, pc, offset, tail = fold.split(b' ', 3)
            for value, ok in [(hex(int(offset)).encode(), True), (b'+0', False)]:
                replacement = b' '.join([marker, pc, value, tail])
                records = proof.replace(fold, replacement, 1)
                checks = replay(tmp, target, expected, embedded, rows, records, 'both', assumed=given)
                for detail in checks.values():
                    self.assertEqual(detail['returncode'], 0 if ok else 1, detail['output'][:150])
            for texts, job, records, contract in [
                ({}, rows, proof, expected),
                (without, rows, proof, expected),
                (other, rows, proof, expected),
                (given, rows, ('for '+names[0]+'\n').encode()+proof, expected),
                (given, rows[:at]+code+rows[at:], proof, expected),
                (given, rows, proof, bad_stack),
            ]:
                checks = replay(tmp, target, contract, contract, job, records, 'both', assumed=texts)
                self.assertEqual({n:r['ok'] for n,r in checks.items()}, {'odeverify':False,'verify2':False}, checks)
                self.assertTrue(all(r['returncode'] == 1 for r in checks.values()), checks)

        efold_line = next(l for l in pf.splitlines() if l.startswith(b'efold ') and b' | ' in l)
        ef_head, _, ef_id_b = efold_line.partition(b' | ')
        other_id = b'0' if ef_id_b != b'0' else b'1'
        bad = changed(start, body=pf.replace(efold_line, ef_head + b' | ' + other_id, 1))
        self.assertNotEqual(start, bad)
        r = ode_link.audit(ode_link.archive([bad, fmt]), needs, order)
        self.assertEqual(set(r['verifiers']), {'odeverify','verify2'})
        self._assert_both_refused(r, 'runner fold')
        # Switch the targets of two actual calls, keeping the same set.
        elf = ode_audit.parse_elf64(start)
        rel, = elf['by_name']['.rela.text']
        a = rel['offset']+8
        b = a+24
        swap = bytearray(start)
        swap[a:a+8], swap[b:b+8] = swap[b:b+8], swap[a:a+8]
        r = ode_link.audit(ode_link.archive([bytes(swap), fmt]), needs, order)
        self.assertEqual(set(r['verifiers']), {'odeverify','verify2'})
        self._assert_both_refused(r, 'two bindings exchanged')
        for data in [runner[:-1], runner+b'x', ode_link.archive([start]),
                     ode_link.archive([changed(start, body=b''), fmt]),
                     ode_link.archive([start, changed(fmt, body=b'')]),
                     ode_link.archive([start, fmt, objects[0]])]:
            self.assertEqual(ode_link.audit(data, needs, order)['verdict'], 'refused')
        self.assertEqual(ode_link.audit(runner, needs, bad_stack)['verdict'], 'refused')
        self.assertEqual(ode_link.audit(runner, dict(list(needs.items())[1:]), order)['verdict'], 'refused')
        for units in (objects[:-1], [*objects, objects[0]], [changed(objects[0], body=b''), *objects[1:]]):
            self.assertEqual(ode_link.audit(ode_link.archive(units), needs)['verdict'], 'refused')

    @staticmethod
    def _install(root, producer, runner):
        import importlib.util
        spec = importlib.util.spec_from_file_location('make_facts', ROOT/'paper/make_facts.py')
        facts = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(facts)
        paths = set(facts.AUDIT_FILES)
        if producer:
            for d in ('lang','core','arm64','kcheck','advice','proof-core'):
                paths.update(str(f.relative_to(ROOT)) for f in (ROOT/d).glob('*.py') if not f.name.startswith('test'))
            paths.add('proof-core/.lake/build/bin/odeprove')
            if runner:
                paths.add('examples/b3stdin/bob_hex.ode')
            else:
                paths.remove('lang/ode_exec_prove.py')
        for path in paths:
            (root/path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT/path, root/path)

    def test_11_cli_build_exec_link_exec_and_audit(self):
        """Standalone shortcut plus source-isolated builds in both delivery orders."""
        out_x86 = os.path.join(self.td, "cli_b3_x86")
        r_b1 = subprocess.run(
            [ODE_CLI, "build-exec", "--preset", "b3stdin-stream", "--target", "x86-64",
             "--verifier", self.vmode, "--out", out_x86],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(r_b1.returncode, 0, r_b1.stdout + r_b1.stderr)
        self.assertIn("VERDICT:           shown", r_b1.stdout)
        self.assertIn("OBLIGATIONS:", r_b1.stdout)

        r_aud = subprocess.run(
            [ODE_CLI, "audit", out_x86, "--contract", str(CAROL_STREAM_X86),
             "--verifier", self.vmode, "--json"],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(r_aud.returncode, 0, r_aud.stdout + r_aud.stderr)
        aj = json.loads(r_aud.stdout)
        self.assertEqual(aj["verdict"], "shown")
        self.assertEqual(aj["obligations"]["stack"], "32768")

        # Each party's CLI has only its own code and orders. Carol's copy
        # cannot generate a proof. The two target builds use opposite orders.
        out_arm_linked = os.path.join(self.td, 'cli_b3_arm64_linked')
        for arch, target, order in [('arm64', 'arm64', CAROL_STREAM_ARM), ('x86_64', 'x86-64', CAROL_STREAM_X86)]:
            root = Path(self.td)/('handoff-'+arch)
            needs = ROOT/'examples'/'b3stdin'/'orders'/'stream'/arch
            alice, bob, carol = (root/name for name in ('alice','bob','carol'))
            for where in (alice, bob, carol):
                self._install(where, where != carol, where == bob)
                shutil.copytree(needs, where/'A')
                if where != alice:
                    shutil.copyfile(order, where/'B.acc')
            shutil.copyfile(ALICE_STREAM_ALT, alice/'own.ode')
            shutil.copytree(ROOT/'std', alice/'std')
            self.assertFalse((alice/'lang/ode_exec_prove.py').exists())
            self.assertFalse((alice/'B.acc').exists())
            self.assertEqual([p.name for p in bob.rglob('*.ode')], ['bob_hex.ode'])
            self.assertFalse(any(carol.rglob('*.ode')))
            self.assertFalse((carol/'proof-core/prove.py').exists())
            self.assertFalse((carol/'proof-core/.lake/build/bin/odeprove').exists())

            def cli(where, *args, fail=False):
                result = subprocess.run([sys.executable, '-I', '-B', 'lang/ode_tool.py', *args],
                                        cwd=where, capture_output=True, text=True,
                                        env=dict(os.environ, ODE_PROOF_CACHE='0'))
                self.assertEqual(result.returncode != 0, fail, result.stdout+result.stderr)
                self.assertNotIn('Traceback', result.stderr)
                return result.stdout

            flags = ['--target', target, '--verifier', 'both', '--json']
            conditional = ['--contract', 'B.acc', '--requires', 'A']
            for role in ((bob, alice) if arch == 'arm64' else (alice, bob)):
                if role == alice:
                    made = cli(alice, 'pack', 'own.ode', '--contract', 'A', '--out', 'lib.a', *flags)
                    self.assertEqual(json.loads(made)['verdict'], 'shown')
                    shutil.copyfile(alice/'lib.a', carol/'lib.a')
                    checked = json.loads(cli(carol, 'audit', 'lib.a', '--contract', 'A', '--json'))
                    self.assertEqual(len(checked['members']), 5)
                    self.assertEqual(checked, json.loads(made))
                else:
                    made = cli(bob, 'build-runner', *conditional, '--out', 'runner.a', *flags)
                    shutil.copyfile(bob/'runner.a', carol/'runner.a')
                    checked = json.loads(cli(carol, 'audit', 'runner.a', *conditional, '--json'))
                    self.assertEqual(json.loads(made), checked)
                    self.assertIsNone(checked['verdict'])
                    self.assertEqual(len(checked['requires']), 5)
                    self.assertEqual(set(checked['verifiers']), {'odeverify','verify2'})
                    self.assertNotIn('VERDICT: shown', cli(carol, 'audit', 'runner.a', *conditional))
                    cli(carol, 'audit', 'runner.a', '--contract', 'B.acc', fail=True)
                    self.assertFalse(any(bob.rglob('*.proof')))

            linked = ['link-exec', '--runner', 'runner.a', '--library', 'lib.a', *conditional,
                      '--verifier', 'both', '--out', 'program']
            cli(carol, *linked, '--start-proof', 'external.proof', fail=True)
            self.assertFalse((carol/'program').exists())
            self.assertIn('VERDICT:           shown', cli(carol, *linked))
            actual = json.loads(cli(carol, 'audit', 'program', '--contract', 'B.acc', '--verifier', 'both', '--json'))
            self.assertEqual(actual['verdict'], 'shown')
            self.assertEqual(actual['target'], target)
            self.assertEqual(actual['coverage']['code_bytes'], actual['coverage']['text_bytes'])
            cli(carol, 'audit', 'program', *conditional, fail=True)
            if arch == 'arm64':
                shutil.copy2(carol/'program', out_arm_linked)
                shortcut = root/'one-command'
                self.assertIn('VERDICT:           shown', cli(ROOT, 'build-exec', '--impl', 'alt',
                    '--target', target, '--verifier', 'both', '--out', shortcut))
                self.assertEqual(shortcut.read_bytes(), (carol/'program').read_bytes())
            else:
                self.assertNotEqual(Path(out_x86).read_bytes(), (carol/'program').read_bytes())

        # Live execution of CLI-built x86-64 and AArch64 executables on a multi-chunk official vector (4096 B).
        with open(VECTORS, encoding="utf-8") as f:
            v4096 = next(c for c in json.load(f)["cases"] if c["input_len"] == 4096)
        msg = bytes(i % 251 for i in range(4096))
        want = (v4096["hash"][:64] + "\n").encode("ascii")
        for tgt, bpath in (("x86-64", out_x86), ("arm64", out_arm_linked)):
            cmd = _exec_argv(tgt, bpath)
            if cmd is not None:
                p = subprocess.run(cmd, input=msg, capture_output=True, check=False)
                self.assertEqual(p.returncode, 0, tgt)
                self.assertEqual(p.stdout, want, tgt)
                self.assertEqual(p.stderr, b"", tgt)

        # Incompatible `--contract` passed to `build-exec` must fail before proving:
        r_bad_c = subprocess.run(
            [ODE_CLI, "build-exec", "--preset", "b3stdin-stream", "--target", "x86-64",
             "--contract", str(CAROL_X86), "--out", os.path.join(self.td, "bad_start")],
            capture_output=True, text=True, check=False,
        )
        self.assertNotEqual(r_bad_c.returncode, 0)
        self.assertIn("incompatible with preset", r_bad_c.stderr)

        # Causal test for `lang/ode2_ocl.py` call-argument width (`u8` arg wraps mod 256, not 2^64):
        import ode2_ocl
        _, fns, _ = ode2_ocl.parse_ocl_file(
            "spec fn id8(y: u8) -> u8 { y }\nspec fn f(x: u8) -> u8 { id8(x +% 1) }\n", src="<test_u8_wrap>",
        )
        self.assertEqual(fns["f"], (["x"], [("expr", ("call", "id8", [("bin", "%", ("bin", "+", ("name", "x"), ("num", 1)), ("num", 256))]))]))

    def test_exec_read_words_seed_and_le_bytes_parity(self):
        """Causal parity test for `ExecRead.lean` and `verify2-rs/src/exec_read.rs` against
        `ode2_ocl.py`:
        1. A `spec fn` with only `[N]u8` parameters that calls built-in `words(...)` and
           returns `[M]u32` must be classified as word-mode (not wrapped in `le_bytes(4, ...)`).
        2. A non-word-mode `spec fn` returning `[N]u64` must be wrapped in `le_bytes(8, ...)`
           identically by both Lean `odeverify --exec` and Rust `ode-verify2 --exec`."""
        import ode_exec_prove as ep
        cases = [
            (
                "words_seed",
                (
                    "spec fn z16() -> [16]u8 {\n"
                    "    [0 for i in 0..16]\n"
                    "}\n\n"
                    "spec fn w0(b: [16]u8) -> [4]u32 {\n"
                    "    [words(b)[i] for i in 0..4]\n"
                    "}\n\n"
                    "fn emit_z16(out dst: [16]u8)\n"
                    "    ensures dst == z16()\n"
                    "{\n"
                    "    dst[0] := 0\n"
                    "    dst[1] := 0\n"
                    "    dst[2] := 0\n"
                    "    dst[3] := 0\n"
                    "    dst[4] := 0\n"
                    "    dst[5] := 0\n"
                    "    dst[6] := 0\n"
                    "    dst[7] := 0\n"
                    "    dst[8] := 0\n"
                    "    dst[9] := 0\n"
                    "    dst[10] := 0\n"
                    "    dst[11] := 0\n"
                    "    dst[12] := 0\n"
                    "    dst[13] := 0\n"
                    "    dst[14] := 0\n"
                    "    dst[15] := 0\n"
                    "}\n\n"
                    "fn emit16(out dst: [4]u32, b: [16]u8)\n"
                    "    ensures dst == w0(b)\n"
                    "{\n"
                    "    let v: u32x4 = b.u32x4(0)\n"
                    "    dst.u32x4(0) := v\n"
                    "}\n"
                ),
                ["emit_z16", "emit16"],
                (
                    "spec fn z16() -> [16]u8 {\n"
                    "    [0 for i in 0..16]\n"
                    "}\n\n"
                    "spec fn w0(b: [16]u8) -> [4]u32 {\n"
                    "    [words(b)[i] for i in 0..4]\n"
                    "}\n\n"
                    "executable {\n"
                    "    requires stdin.len <= 0\n"
                    "    ensures stdout == bytes_of(w0(z16()))\n"
                    "    needs(avx)\n"
                    "    stack(128)\n"
                    "}\n"
                ),
                16,
                "(call bytes_of (call w0 (call z16)))",
                [
                    "lea rdi, [rsp + 16]",
                    "call emit_z16",
                    "lea rdi, [rsp + 0]",
                    "lea rsi, [rsp + 16]",
                    "call emit16",
                ],
            ),
            (
                "le_bytes_u64",
                (
                    "spec fn pack64(x: u64) -> [1]u64 {\n"
                    "    [x for i in 0..1]\n"
                    "}\n\n"
                    "fn emit8(out dst: [8]u8)\n"
                    "    ensures dst == pack64(0x44434241)\n"
                    "{\n"
                    "    dst[0] := 65\n"
                    "    dst[1] := 66\n"
                    "    dst[2] := 67\n"
                    "    dst[3] := 68\n"
                    "    dst[4] := 0\n"
                    "    dst[5] := 0\n"
                    "    dst[6] := 0\n"
                    "    dst[7] := 0\n"
                    "}\n"
                ),
                ["emit8"],
                (
                    "spec fn pack64(x: u64) -> [1]u64 {\n"
                    "    [x for i in 0..1]\n"
                    "}\n\n"
                    "executable {\n"
                    "    requires stdin.len <= 0\n"
                    "    ensures stdout == pack64(0x44434241)\n"
                    "    stack(128)\n"
                    "}\n"
                ),
                8,
                "(call pack64 (num 1145258561))",
                [
                    "lea rdi, [rsp + 0]",
                    "call emit8",
                ],
            ),
        ]
        for label, src_ode, fn_names, carol_ocl_text, nbytes, out_sexpr, call_insns in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(prefix=f"par_{label}_") as ptd:
                    ode_p = os.path.join(ptd, f"{label}.ode")
                    ocl_p = os.path.join(ptd, f"{label}.acc")
                    with open(ode_p, "w", encoding="utf-8") as f:
                        f.write(src_ode)
                    with open(ocl_p, "w", encoding="utf-8") as f:
                        f.write(carol_ocl_text)
                    lib_objs = []
                    for fn_name in fn_names:
                        obj_p = os.path.join(ptd, f"{fn_name}.o")
                        ode_audit.pack_verified(ode_p, obj_p, fn_name=fn_name, target="x86_64", verifier=self.vmode)
                        lib_objs.append((fn_name, Path(obj_p).read_bytes()))
                    start_asm = [
                        "sub rsp, 64",
                        "mov rax, 0",
                        "mov rdi, 0",
                        "mov rsi, rsp",
                        "mov rdx, 1",
                        "syscall",
                        "cmp rax, 0",
                        "je .eof",
                        "jmp .err",
                        ".eof:",
                        *call_insns,
                        "mov rbx, 0",
                        ".wloop:",
                        f"cmp rbx, {nbytes}",
                        "je .wdone",
                        "mov rax, 1",
                        "mov rdi, 1",
                        "lea rsi, [rsp + 0]",
                        "add rsi, rbx",
                        f"mov rdx, {nbytes}",
                        "sub rdx, rbx",
                        "syscall",
                        f"cmp rax, {nbytes}",
                        "ja .err",
                        "add rbx, rax",
                        "jmp .wloop",
                        ".wdone:",
                        "mov rax, 231",
                        "mov rdi, 0",
                        "syscall",
                        ".err:",
                        "mov rax, 231",
                        "mov rdi, 1",
                        "syscall",
                    ]
                    where = {}
                    start_o = x86_asm.build_elf("_start", "_start", start_asm, [], [], where=where)
                    wpc = where[".wloop"]
                    bx_reg = ep._reg_idx(False, "rbx")
                    places = {
                        wpc: {
                            "pc": wpc,
                            "nvars": 3,
                            "sp_off": -64,
                            "failed": False,
                            "stdin_eof": True,
                            "keep": [ep.RSP],
                            "loop_vars": [(bx_reg, 2)],
                            "facts": [ep.r_sub(ep.r_const(nbytes), ep.r_var(2))],
                            "stdin_pos": ep.r_var(1),
                            "stdout_run": (out_sexpr, nbytes, ep.r_var(2)),
                            "spans": [("specBytes", -64, nbytes, out_sexpr)],
                            "decreases": ep.r_sub(ep.r_const(nbytes), ep.r_var(2)),
                        }
                    }
                    pairs = []
                    for fn_name, ob in lib_objs:
                        elf_o = ode_audit.parse_elf64(ob)
                        ocl_o = elf_o["by_name"][".accord"][0]["body"]
                        pairs.append((fn_name, ocl_o))
                    order_b = carol_ocl_text.encode("utf-8")
                    callees = ep.parse_callee_contracts_from_ocl("x86-64", pairs, order_b)
                    defs = ep.parse_defs_from_ocl(order_b, pairs)
                    start_proof = ep.prove_start_elf(
                        start_o, "x86-64", 128, 0, out_sexpr, callees, places, defs=defs,
                    )
                    out_bin = _build_adversarial_x86(
                        lib_objs,
                        start_asm,
                        start_proof,
                        order_b,
                        ptd,
                        label,
                    )
                    res = ode_exec.audit_executable(out_bin, expect_ocl_path=ocl_p, verifier="both")
                    self.assertEqual(res["verdict"], "shown", f"{label}: {res.get('errors')}")
                    self.assertEqual(set(res["verifiers"]), {"odeverify", "verify2"})
                    for vname, vres in res["verifiers"].items():
                        self.assertTrue(vres["ok"], f"{label}/{vname}: {vres['output']}")


if __name__ == "__main__":
    unittest.main()
