#!/usr/bin/env python3
"""End-to-end verification of the standalone zero-libc `exec-gate-check` Linux ELF64 executable.

Exercises:
1. Bob-first independent runner build (`bob_copy_want.ode` + `bob_short.ode` + `bob_exec_gate_runner.py`)
   using ONLY Carol's three library orders (`exec_gate`, `b3_hdr`, `b32_verdict`) and Carol's
   executable contract (`carol_exec_gate_check.acc`) — zero access to Alice's `.ode` sources or `.o` binaries.
2. Alice's independent library builds (`exec_gate.ode`, `b3_hdr.ode`, `b32_verdict.ode`) against Carol's
   three library orders — zero access to Bob's runner or `carol_exec_gate_check.acc`.
3. Carol's zero-compiler, zero-prover link (`ode_link.link`) on BOTH `x86-64` and `arm64` under
   `ODE_PROOF_CACHE=0` and `--verifier both` (`odeverify --exec` + `ode-verify2 --exec`), confirming
   identical cross-ISA contract IDs (`needs=none`, 71 functions, 100% `.text` byte coverage).
4. Composition and binary negative controls (wrong architecture, missing order, mutated `.text` byte).
5. Independent Lean 4 executable soundness receipt (`exec_gate_receive.py --controls`, all 88 controls
   refused per ISA = 176 total, standard axioms `[propext, Classical.choice, Quot.sound]` only)
   on BOTH `x86-64` and `arm64`.
6. On Linux x86-64: live zero-libc execution of standalone `./exec-gate-check-x86`:
   - Self-gating BOTH `exec-gate-check-x86` and `exec-gate-check-arm` (accepts exact CID, refuses wrong CID),
   - Refusing all 10 `ET_REL` `.o` objects, short inputs (< 52 B), exact 1,769,472 B non-ELF, and
     fail-stopping with exit 1 on oversized stdin (1,769,473 B),
   - Chunked 13-byte short-read pipe on self-gated `exec-gate-check-x86`,
   - 46 adversarial ELF64 `ET_EXEC` W^X / program-header / segment-binding / hook / reloc / `SHN_UNDEF` /
     `e_entry == _start` / `.accord` BLAKE3 / base-32 mutations (every one refused with `"0\n"`).
"""
from concurrent.futures import ProcessPoolExecutor
import os
from pathlib import Path
import platform
import struct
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

import bob_exec_gate_runner
import exec_gate_receive
import ode_audit
import ode_exec
import ode_link

EXEC_GATE_CID = "qvmyyqoqvpwh4fp4og6szl2lswkhuigpe2iqr5v2w6iruuvuis2a"
B3_HDR_CID = "lu3rprvj77jrq5rbqbaogkm7dwxt4jzejq362urodivbx6nqyvdq"
B32_VERDICT_CID = "kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq"
BOB_COPY_CID = "elsqeu5mvlzv25dgdaudij7ktzlfebgkebqxuhagahlrbgbx64fa"
BOB_SHORT_CID = "3zu77msrznq5hzu33b6cqhkqvlvbc7ezhojy4lztz6j4yxcxg57a"
ORDER_B_CID = "46t7q722hxxidk34vq3jujsl26inoyhznygyafjit4ahxu56mfpa"

ORDERS_DIR = HERE / "orders"
CAROL_OCL = HERE / "carol_exec_gate_check.acc"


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


def _sec_hdr_off(raw, idx):
    e_shoff = struct.unpack_from("<Q", raw, 40)[0]
    return e_shoff + 64 * idx


def _ph_hdr_off(raw, idx):
    e_phoff = struct.unpack_from("<Q", raw, 32)[0]
    return e_phoff + 56 * idx


def _append_section_hdr(raw, name_bytes, sh_type, sh_flags, sh_addr, body, sh_link=0, sh_info=0, sh_entsize=0):
    """Return a modified ELF64 binary with one extra section appended (relocating shstrtab + shtab)."""
    buf = bytearray(raw)
    e_shoff = struct.unpack_from("<Q", buf, 40)[0]
    e_shnum = struct.unpack_from("<H", buf, 60)[0]
    e_shstrndx = struct.unpack_from("<H", buf, 62)[0]
    sh_table = bytearray(buf[e_shoff:e_shoff + 64 * e_shnum])

    # Extract old .shstrtab and append the new name
    st_off, st_sz = struct.unpack_from("<QQ", sh_table, 64 * e_shstrndx + 24)
    new_shstr = bytearray(buf[st_off:st_off + st_sz])
    name_off = len(new_shstr)
    new_shstr.extend(name_bytes + b"\x00")

    # Append new body, new .shstrtab, then relocated section header table
    while len(buf) % 8 != 0:
        buf.append(0)
    body_off = len(buf)
    buf.extend(body)
    while len(buf) % 8 != 0:
        buf.append(0)
    new_st_off = len(buf)
    buf.extend(new_shstr)
    struct.pack_into("<QQ", sh_table, 64 * e_shstrndx + 24, new_st_off, len(new_shstr))

    new_shdr = struct.pack(
        "<IIQQQQIIQQ",
        name_off, sh_type, sh_flags, sh_addr, body_off, len(body), sh_link, sh_info, 1, sh_entsize,
    )
    sh_table.extend(new_shdr)
    while len(buf) % 8 != 0:
        buf.append(0)
    new_shoff = len(buf)
    buf.extend(sh_table)
    struct.pack_into("<Q", buf, 40, new_shoff)
    struct.pack_into("<H", buf, 60, e_shnum + 1)
    return bytes(buf)


def _append_phdr(raw, p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align=4096):
    """Return a modified ELF64 binary with one extra program header appended (relocating phtab)."""
    buf = bytearray(raw)
    e_phoff = struct.unpack_from("<Q", buf, 32)[0]
    e_phnum = struct.unpack_from("<H", buf, 56)[0]
    ph_table = bytearray(buf[e_phoff:e_phoff + 56 * e_phnum])
    ph_table.extend(struct.pack("<IIQQQQQQ", p_type, p_flags, p_offset, p_vaddr, p_vaddr, p_filesz, p_memsz, p_align))
    while len(buf) % 8 != 0:
        buf.append(0)
    new_phoff = len(buf)
    buf.extend(ph_table)
    struct.pack_into("<Q", buf, 32, new_phoff)
    struct.pack_into("<H", buf, 56, e_phnum + 1)
    return bytes(buf)


def build_exec_adversarial_controls(valid_exe_bytes, want_cid):
    """Build 46 adversarial ELF64 ET_EXEC mutation controls targeting every invariant of `exec_gate`."""
    raw = valid_exe_bytes
    elf = ode_exec.parse_elf64_exec(raw)
    e_shnum = struct.unpack_from("<H", raw, 60)[0]
    text_idx = next(i for i, s in enumerate(elf["sections"]) if s["name"] == ".text")
    ocl_idx = next(i for i, s in enumerate(elf["sections"]) if s["name"] == ".accord")
    proof_idx = next(i for i, s in enumerate(elf["sections"]) if s["name"] == ".accord.proof")
    sym_idx = next(i for i, s in enumerate(elf["sections"]) if s["type"] == 2)
    ex_ph_idx = next(i for i, p in enumerate(elf["phdrs"]) if p["type"] == 1 and p["flags"] == 5)
    gs_ph_idx = next(i for i, p in enumerate(elf["phdrs"]) if p["type"] == 0x6474e551)

    text_sec = elf["sections"][text_idx]
    ocl_sec = elf["sections"][ocl_idx]
    sym_sec = elf["sections"][sym_idx]
    ex_ph = elf["phdrs"][ex_ph_idx]

    # Locate _start symbol index inside .symtab
    str_sec = elf["sections"][sym_sec["link"]]
    str_bytes = raw[str_sec["offset"]:str_sec["offset"] + str_sec["size"]]
    start_sym_k = None
    other_sym_k = None
    nsyms = sym_sec["size"] // 24
    for k in range(1, nsyms):
        so = sym_sec["offset"] + 24 * k
        st_name = struct.unpack_from("<I", raw, so)[0]
        end = str_bytes.index(0, st_name)
        nm = str_bytes[st_name:end]
        if nm == b"_start":
            start_sym_k = k
        elif other_sym_k is None:
            other_sym_k = k
    assert start_sym_k is not None and other_sym_k is not None

    def patch(off, data):
        b = bytearray(raw)
        b[off:off + len(data)] = data
        return bytes(b)

    controls = []
    # --- Header controls ---
    controls.append(("truncated_63B", raw[:63], want_cid))
    controls.append(("bad_magic", patch(0, b"\x7fELX"), want_cid))
    controls.append(("elf32_class", patch(4, b"\x01"), want_cid))
    controls.append(("big_endian", patch(5, b"\x02"), want_cid))
    controls.append(("bad_ident_ver", patch(6, b"\x02"), want_cid))
    controls.append(("et_rel_type", patch(16, struct.pack("<H", 1)), want_cid))
    controls.append(("et_dyn_type", patch(16, struct.pack("<H", 3)), want_cid))
    controls.append(("bad_machine", patch(18, struct.pack("<H", 3)), want_cid))
    controls.append(("bad_ehsize", patch(52, struct.pack("<H", 60)), want_cid))
    controls.append(("bad_phentsize", patch(54, struct.pack("<H", 52)), want_cid))
    controls.append(("bad_shentsize", patch(58, struct.pack("<H", 60)), want_cid))
    controls.append(("phnum_one", patch(56, struct.pack("<H", 1)), want_cid))
    controls.append(("shnum_one", patch(60, struct.pack("<H", 1)), want_cid))
    controls.append(("shstrndx_zero", patch(62, struct.pack("<H", 0)), want_cid))
    controls.append(("non_null_sec0", patch(_sec_hdr_off(raw, 0) + 4, struct.pack("<I", 1)), want_cid))

    # --- W^X & Program Header controls ---
    controls.append(("wx_rwx_pt_load", patch(_ph_hdr_off(raw, ex_ph_idx) + 4, struct.pack("<I", 7)), want_cid))
    controls.append(("writable_rw_pt_load", patch(_ph_hdr_off(raw, ex_ph_idx) + 4, struct.pack("<I", 6)), want_cid))
    controls.append(("exec_gnu_stack", patch(_ph_hdr_off(raw, gs_ph_idx) + 4, struct.pack("<I", 7)), want_cid))
    controls.append(("missing_gnu_stack", patch(_ph_hdr_off(raw, gs_ph_idx), struct.pack("<I", 0)), want_cid))
    controls.append(("pt_interp_added", _append_phdr(raw, 3, 4, 0, 0x400000, 16, 16), want_cid))
    controls.append(("pt_dynamic_added", _append_phdr(raw, 2, 4, 0, 0x400000, 16, 16), want_cid))
    controls.append(("memsz_gt_filesz", patch(_ph_hdr_off(raw, ex_ph_idx) + 40, struct.pack("<Q", ex_ph["memsz"] + 16)), want_cid))
    controls.append(("bad_page_align", patch(_ph_hdr_off(raw, ex_ph_idx) + 16, struct.pack("<Q", ex_ph["vaddr"] + 1)), want_cid))
    controls.append(("vaddr_gt_48bit", patch(_ph_hdr_off(raw, ex_ph_idx) + 16, struct.pack("<Q", (1 << 48) + 4096)), want_cid))
    controls.append(("dup_exec_pt_load", _append_phdr(raw, 1, 5, ex_ph["offset"], ex_ph["vaddr"] + 0x100000, 16, 16), want_cid))
    controls.append(("overlapping_ro_pt_load", _append_phdr(raw, 1, 4, ex_ph["offset"], ex_ph["vaddr"], 16, 16), want_cid))

    # --- .text == exec PT_LOAD binding controls ---
    controls.append(("text_addr_mismatch", patch(_sec_hdr_off(raw, text_idx) + 16, struct.pack("<Q", text_sec["addr"] + 4096)), want_cid))
    controls.append(("text_off_mismatch", patch(_sec_hdr_off(raw, text_idx) + 24, struct.pack("<Q", text_sec["offset"] + 1)), want_cid))
    controls.append(("text_sz_mismatch", patch(_sec_hdr_off(raw, text_idx) + 32, struct.pack("<Q", text_sec["size"] - 1)), want_cid))

    # --- Section, hook & relocation controls ---
    controls.append(("hook_sht_init_array", _append_section_hdr(raw, b".other", 14, 0, 0, b"\x00" * 8), want_cid))
    controls.append(("hook_sht_fini_array", _append_section_hdr(raw, b".other", 15, 0, 0, b"\x00" * 8), want_cid))
    controls.append(("hook_name_init", _append_section_hdr(raw, b".init", 1, 0, 0, b"\x90"), want_cid))
    controls.append(("hook_name_init_array_dot", _append_section_hdr(raw, b".init_array.0", 1, 0, 0, b"\x00" * 8), want_cid))
    controls.append(("hook_name_ctors", _append_section_hdr(raw, b".ctors", 1, 0, 0, b"\x00" * 8), want_cid))
    controls.append(("extra_exec_sec", _append_section_hdr(raw, b".sneaky", 1, 6, 0, b"\x90"), want_cid))
    controls.append(("writable_text_sec", patch(_sec_hdr_off(raw, text_idx) + 8, struct.pack("<Q", 7)), want_cid))
    controls.append(("alloc_ocl_sec", patch(_sec_hdr_off(raw, ocl_idx) + 8, struct.pack("<Q", 2)), want_cid))
    controls.append(("alloc_proof_sec", patch(_sec_hdr_off(raw, proof_idx) + 8, struct.pack("<Q", 2)), want_cid))
    controls.append(("rela_on_text", _append_section_hdr(raw, b".rela.text", 4, 0, 0, b"\x00" * 24, sh_link=sym_idx, sh_info=text_idx, sh_entsize=24), want_cid))
    controls.append(("rel_on_ocl", _append_section_hdr(raw, b".rel.acc", 9, 0, 0, b"\x00" * 16, sh_link=sym_idx, sh_info=ocl_idx, sh_entsize=16), want_cid))
    controls.append(("dup_ocl_sec", _append_section_hdr(raw, b".accord", 1, 0, 0, b"x"), want_cid))

    # --- Symbol table & e_entry == _start controls ---
    controls.append(("non_null_sym0", patch(sym_sec["offset"], struct.pack("<I", 1)), want_cid))
    controls.append(("undef_symbol", patch(sym_sec["offset"] + 24 * other_sym_k + 6, struct.pack("<H", 0)), want_cid))
    controls.append(("e_entry_shifted", patch(24, struct.pack("<Q", struct.unpack_from("<Q", raw, 24)[0] + 1)), want_cid))
    controls.append(("start_zero_size", patch(sym_sec["offset"] + 24 * start_sym_k + 16, struct.pack("<Q", 0)), want_cid))
    # Duplicate _start by pointing another symbol's st_name at _start's st_name
    st_name_start = struct.unpack_from("<I", raw, sym_sec["offset"] + 24 * start_sym_k)[0]
    controls.append(("dup_start_sym", patch(sym_sec["offset"] + 24 * other_sym_k, struct.pack("<I", st_name_start)), want_cid))

    # --- Cryptographic BLAKE3 & CID controls ---
    controls.append(("ocl_body_bitflip", patch(ocl_sec["offset"], bytes([raw[ocl_sec["offset"]] ^ 0x01])), want_cid))
    controls.append(("want_cid_wrong", raw, _flip_first_char(want_cid)))
    controls.append(("want_cid_uppercase", raw, want_cid.upper()))
    return controls


class ExecGateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory(prefix="exec_gate_test_")
        cls.tmp = Path(cls._tmp.name)
        os.environ["ODE_PROOF_CACHE"] = "0"
        all_orders = ode_link.orders(ORDERS_DIR)
        cls.needs = {f"accord_{cid}": all_orders[f"accord_{cid}"] for cid in bob_exec_gate_runner.REQUIRED_CIDS}
        cls.order_b = CAROL_OCL.read_bytes()
        cls.runners = {}
        cls.libraries = {}
        cls.exes = {}
        cls.objs = {}

        specs = []
        for pack_tgt, tag in (("x86_64", "x86"), ("arm64", "arm")):
            specs.extend([
                (f"b3_hdr_{tag}", "b3_hdr.ode", cls.tmp / f"b3_hdr_{tag}.o", pack_tgt, B3_HDR_CID),
                (f"exec_gate_{tag}", "exec_gate.ode", cls.tmp / f"exec_gate_{tag}.o", pack_tgt, EXEC_GATE_CID),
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
            # 1. Bob goes FIRST (only Carol's 3 orders, carol_exec_gate_check.acc, and Bob's 2 helpers).
            runner_a = bob_exec_gate_runner.build_runner(
                exec_tgt, ORDERS_DIR, CAROL_OCL,
                cls.objs[f"bob_copy_{tag}"][0].read_bytes(),
                cls.objs[f"bob_short_{tag}"][0].read_bytes(),
            )
            aud_r = ode_link.audit(runner_a, cls.needs, cls.order_b, verifier="both")
            assert aud_r["verdict"] is None and not aud_r["errors"], (tag, aud_r)
            assert set(aud_r["requires"]) == set(bob_exec_gate_runner.REQUIRED_CIDS), (tag, aud_r["requires"])
            cls.runners[tag] = runner_a

            # 2. Alice delivers her 3 verified libraries independently.
            lib_a = ode_link.archive([
                cls.objs[f"exec_gate_{tag}"][0].read_bytes(),
                cls.objs[f"b3_hdr_{tag}"][0].read_bytes(),
                cls.objs[f"b32_verdict_{tag}"][0].read_bytes(),
            ])
            aud_l = ode_link.audit(lib_a, cls.needs, verifier="both")
            assert aud_l["verdict"] == "shown" and not aud_l["errors"], (tag, aud_l)
            cls.libraries[tag] = lib_a

            # 3. Carol links with zero compiler and zero prover.
            exe_path = cls.tmp / f"exec-gate-check-{tag}"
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
                self.assertEqual(aud["coverage"]["functions"], 71)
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
            self.objs["exec_gate_x86"][0].read_bytes(),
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
                mut_path = self.tmp / f"exec-gate-check-{tag}-mut"
                mut_path.write_bytes(bytes(raw))
                aud = ode_exec.audit_executable(
                    str(mut_path), expect_ocl_path=str(CAROL_OCL), verifier="both",
                )
                self.assertNotEqual(aud["verdict"], "shown")
                self.assertFalse(any(v.get("ok") for v in aud["verifiers"].values()))

    def test_lean_executable_receipt_and_all_176_controls(self):
        for tag in ("x86", "arm"):
            with self.subTest(arch=tag):
                rec = exec_gate_receive.receive_executable(
                    self.exes[tag], carol_ocl=CAROL_OCL, controls=True, verifier="both",
                )
                self.assertEqual(rec["contract_b32"], ORDER_B_CID)
                self.assertEqual(rec["controls_refused"], 88)
                self.assertEqual(rec["coverage"]["functions"], 71)

    @unittest.skipUnless(
        platform.system() == "Linux" and platform.machine() in ("x86_64", "AMD64"),
        "native static Linux x86-64 execution runs on Linux x86-64 hosts",
    )
    def test_live_native_zero_libc_self_gating_and_controls(self):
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

        # 2. SELF-GATING BOTH x86-64 AND arm64 `exec-gate-check` static executables!
        for tag in ("x86", "arm"):
            raw = self.exes[tag].read_bytes()
            self.assertLessEqual(52 + len(raw), 1769472)
            self.assertEqual(run_bin(ORDER_B_CID.encode("ascii") + raw), b"1\n", f"self-gate {tag}")
            self.assertEqual(
                run_bin(_flip_first_char(ORDER_B_CID).encode("ascii") + raw), b"0\n", f"wrong CID {tag}"
            )

        # 3. All 10 freshly packed ET_REL `.o` objects must be REFUSED ("0\n") by the ET_EXEC gate!
        for key, (obj_p, cid, _) in sorted(self.objs.items()):
            raw = obj_p.read_bytes()
            self.assertEqual(run_bin(cid.encode("ascii") + raw), b"0\n", f"refuse ET_REL {key}")

        # 4. Chunked 13-byte short-read pipe on self-gated 1.01 MiB `exec-gate-check-x86` -> "1\n"
        self_raw = self.exes["x86"].read_bytes()
        payload = ORDER_B_CID.encode("ascii") + self_raw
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

        # 5. Exact MAX_STDIN (1769472 B) -> clean "0\n"; oversized (1769473 B) -> fail-stop exit 1
        self.assertEqual(run_bin(b"a" * 1769472), b"0\n")
        r_big = subprocess.run([exe], input=b"a" * 1769473, capture_output=True)
        self.assertEqual(r_big.returncode, 1)
        self.assertEqual(r_big.stdout, b"")

        # 6. All 46 adversarial ELF64 ET_EXEC mutations on BOTH x86-64 and arm64 binaries -> "0\n"
        for tag in ("x86", "arm"):
            controls = build_exec_adversarial_controls(self.exes[tag].read_bytes(), ORDER_B_CID)
            self.assertGreaterEqual(len(controls), 46)
            for name, mutated_elf, want in controls:
                with self.subTest(arch=tag, control=name):
                    self.assertEqual(
                        run_bin(want.encode("ascii") + mutated_elf), b"0\n", f"accepted {tag}:{name}"
                    )


if __name__ == "__main__":
    unittest.main(verbosity=2)
