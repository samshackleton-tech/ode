#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 12 (`examples/verifier/verifier_stage12.ode`).

Verifies the 125-function unified dual-ISA (AArch64 + x86-64) end-to-end raw ELF64 `.o`
verifier in 100% pure portable High-Level Ode (`v_verify_elf64_dual`):
  1. Packs and dual-verifies (`odeverify` + `ode-verify2`) on BOTH x86-64 and AArch64
     with an identical nameless contract ID across architectures and 100% executable
     `.text` coverage (125 functions, 0 hooks, `needs none`).
  2. Executes Stage 12 natively on the host CPU (x86-64 Linux ELF or Apple Silicon
     AArch64 `MAP_JIT`):
       - Real Ode C-ABI programs compiled to verbatim raw ELF64 `.o` on BOTH ISAs;
       - 100%-domain cross-architecture & same-architecture SELF-VERIFICATION of TWELVE
         real functions (263 real machine instructions, 997 B) sliced straight from
         Stage 12's OWN compiled `s12_arm64.o` (4 functions, 103 AArch64 insns) AND
         Stage 12's OWN compiled `s12_x86_64.o` (8 functions, 160 variable-length
         x86-64 insns);
       - 19 adversarial cross-ISA, dispatch, Audit-21/23 hardened AArch64 (`SHF_ALLOC`,
         `SHT_REL`, non-zero upper-32 `r_offset`, 8-byte boundary-overlap reloc), W^X,
         `RFLAGS` clobber, raw-`.text` tamper, and forged-certificate attacks (all 19
         must return 0).
"""
import concurrent.futures
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LANG = os.path.join(ROOT, "lang")
KCHECK = os.path.join(ROOT, "kcheck")
TASKS = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
VER = os.path.join(HERE, "examples", "verifier")

for p in (HERE, LANG, KCHECK):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
from test_verifier_stage10 import (
    _compile_arm64_elf,
    _locate_elf_sym,
    build_stage10_bundle,
)
from test_verifier_stage11 import (
    _compile_x86_elf,
    _decode_x86_stream_to_s8,
    _locate_elf_sym_bytes,
    _r_eq,
    _r_rng,
    build_stage11_bundle,
)

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_MAC_ARM = platform.system() == "Darwin" and ARM_MACHINE

EXPECTED_STAGE12_CONTRACT = "gtbjnoxzc46eukcgclngsuldzhq3dfmsrtqfi2bpr4hklnne3ynq"


def _pack_stage12_arch(args):
    src_path, arch, obj, prf = args
    cache_dir = os.environ.get("ODE_STAGE12_PREBUILT_DIR")
    if cache_dir:
        tag = "x86" if arch == "x86_64" else "arm64"
        co = os.path.join(cache_dir, f"s12_{tag}.o")
        cp = os.path.join(cache_dir, f"s12_{tag}.proof")
        if os.path.isfile(co) and os.path.isfile(cp):
            shutil.copy2(co, obj)
            shutil.copy2(cp, prf)
            res = ode_audit.audit_binary(
                obj, proof_path=prf, expect_contract=EXPECTED_STAGE12_CONTRACT, verifier="both",
            )
            return arch, obj, res

    tool = os.path.join(LANG, "ode_tool.py")
    cmd = [
        sys.executable, tool, "pack", src_path,
        "--fn", "v_verify_elf64_dual",
        "--target", arch, "--c-abi",
        "--verifier", "both",
        "--store", VER, "--store", TASKS, "--store", os.path.join(ROOT, "std"),
        "--out", obj, "--proof", prf,
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"Stage 12 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE12_CONTRACT, verifier="both",
    )
    return arch, obj, res


class TestVerifierStage12(unittest.TestCase):
    def test_stage12_dual_isa_pack_audit_self_verify_and_attacks(self):
        src = os.path.join(VER, "verifier_stage12.ode")
        with tempfile.TemporaryDirectory(prefix="ode_stage12_") as d:
            jobs = [
                (src, arch, os.path.join(d, f"s12_{arch}.o"), os.path.join(d, f"s12_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            objs, syms, covs = {}, {}, {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                for arch, obj, res in pool.map(_pack_stage12_arch, jobs):
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertEqual(res["contract_b32"], EXPECTED_STAGE12_CONTRACT)
                    self.assertEqual(res["coverage"]["functions"], 125)
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    self.assertEqual(res["coverage"]["undef_symbols"], 0)
                    self.assertEqual(res["coverage"]["extra_exec_sections"], 0)
                    objs[arch] = obj
                    syms[arch] = res["symbol"]
                    covs[arch] = res["coverage"]

            self.assertEqual(syms["x86_64"], syms["arm64"])
            print(
                f"stage12_pack: x86_64={covs['x86_64']['instructions']} insns "
                f"({covs['x86_64']['code_bytes']} B), "
                f"arm64={covs['arm64']['instructions']} insns ({covs['arm64']['code_bytes']} B), "
                f"contract={EXPECTED_STAGE12_CONTRACT}",
                file=sys.stderr,
            )

            cases = []  # (label, elf_bytes, bundle_bytes, certs_bytes, expected_ret)

            # ---- 1. Real Ode C-ABI programs compiled to verbatim raw ELF64 on BOTH ISAs ----
            add3_src = """\
fn add3_plus7(a: number, b: number, c: number) -> u64
    requires a <= 1000, b <= 1000, c <= 1000
    returns a + b + c + 7
    trace depends on a, b, c
    stack 0
{
    return a + b + c + 7
}
"""
            # AArch64 real program
            eb_a_add, sym_a_add = _compile_arm64_elf(add3_src, "add3_plus7", d)
            ti, sti, si, snm, words_a_add = _locate_elf_sym(eb_a_add, sym_name=sym_a_add)
            arm_add = build_stage10_bundle(
                eb_a_add, ti, sti, si, snm, words_a_add, 3,
                _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000),
                [7, 1, 1, 1] + [0] * 28,
            )
            cases.append(("real_arm64_add3_plus7", arm_add[0], arm_add[1], arm_add[2], 1))

            # x86-64 real program
            eb_x_add, sym_x_add = _compile_x86_elf(add3_src, "add3_plus7", d)
            ti, sti, si, snm, raw_x_add = _locate_elf_sym_bytes(eb_x_add, sym_name=sym_x_add)
            x86_add = build_stage11_bundle(
                eb_x_add, ti, sti, si, snm, raw_x_add,
                _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + _r_rng(3, 0, 1000),
                [7, 1, 1, 1] + [0] * 28,
            )
            cases.append(("real_x86_add3_plus7", x86_add[0], x86_add[1], x86_add[2], 1))

            max2_src = """\
fn max2(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns if a < b then b else a
    trace depends on a, b
    stack 0
{
    if a < b { return b }
    return a
}
"""
            eb_a_m2, sym_a_m2 = _compile_arm64_elf(max2_src, "max2", d)
            ti, sti, si, snm, words_a_m2 = _locate_elf_sym(eb_a_m2, sym_name=sym_a_m2)
            for lbl, pf, wr in [
                ("real_arm64_max2_lt", _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + [[-1, -1, 1] + [0] * 29], [0, 0, 1] + [0] * 29),
                ("real_arm64_max2_ge", _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + [[0, 1, -1] + [0] * 29], [0, 1, 0] + [0] * 29),
            ]:
                bm = build_stage10_bundle(eb_a_m2, ti, sti, si, snm, words_a_m2, 2, pf, wr)
                cases.append((lbl, bm[0], bm[1], bm[2], 1))

            eb_x_m2, sym_x_m2 = _compile_x86_elf(max2_src, "max2", d)
            ti, sti, si, snm, raw_x_m2 = _locate_elf_sym_bytes(eb_x_m2, sym_name=sym_x_m2)
            for lbl, pf, wr in [
                ("real_x86_max2_lt", _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + [[-1, -1, 1] + [0] * 29], [0, 0, 1] + [0] * 29),
                ("real_x86_max2_ge", _r_rng(1, 0, 1000) + _r_rng(2, 0, 1000) + [[0, 1, -1] + [0] * 29], [0, 1, 0] + [0] * 29),
            ]:
                bm = build_stage11_bundle(eb_x_m2, ti, sti, si, snm, raw_x_m2, pf, wr)
                cases.append((lbl, bm[0], bm[1], bm[2], 1))

            # ---- 2. SELF-VERIFICATION OF 4 AARCH64 FUNCTIONS INSIDE STAGE 12'S OWN `s12_arm64.o` ----
            with open(objs["arm64"], "rb") as f:
                s12_arm_elf = f.read()

            dec_ref = os.path.join(TASKS, "verifier_arm64_decode_reference.ode")
            s8_src = os.path.join(VER, "verifier_stage8.ode")

            def _find_arm_self_fn(src_file, fn_name, stores):
                o_p = os.path.join(d, f"ref_{fn_name}.o")
                p_p = os.path.join(d, f"ref_{fn_name}.proof")
                ode_audit.pack_verified(
                    src_file, out_obj=o_p, out_proof=p_p,
                    fn_name=fn_name, target="arm64", c_abi=True, stores=stores, verifier="odeverify",
                )
                with open(o_p, "rb") as f:
                    rb = f.read()
                parsed_r = ode_audit.parse_elf64(rb)
                tb = parsed_r["by_name"][".text"][0]["body"]
                exp_s = next(s for s in parsed_r["symbols"] if s["bind"] == 1)
                want_bytes = bytes(tb[exp_s["value"]:exp_s["value"] + exp_s["size"]])
                return _locate_elf_sym(s12_arm_elf, match_code=want_bytes)

            # 2a. `reg_of` (13 AArch64 words)
            ti, sti, si, snm, w_reg = _find_arm_self_fn(dec_ref, "reg_of", (TASKS,))
            self.assertEqual(len(w_reg), 13)
            self_arm_reg0 = None
            for lbl, pf, wr in [
                ("self_arm64_reg_of_0_3",   _r_rng(1, 0, 3),   [0, 1] + [0] * 30),
                ("self_arm64_reg_of_4_7",   _r_rng(1, 4, 7),   [8] + [0] * 31),
                ("self_arm64_reg_of_8_11",  _r_rng(1, 8, 11),  [-4, 1] + [0] * 30),
                ("self_arm64_reg_of_12_31", _r_rng(1, 12, 31), [8] + [0] * 31),
            ]:
                bm = build_stage10_bundle(s12_arm_elf, ti, sti, si, snm, w_reg, 1, pf, wr)
                cases.append((lbl, bm[0], bm[1], bm[2], 1))
                if self_arm_reg0 is None:
                    self_arm_reg0 = bm

            # 2b. `cond_of` (22 AArch64 words)
            ti, sti, si, snm, w_cond = _find_arm_self_fn(dec_ref, "cond_of", (TASKS,))
            self.assertEqual(len(w_cond), 22)
            self_arm_cond3 = None
            for lbl, pf, wr in [
                ("self_arm64_cond_of_0",     _r_eq(1, 0),       [4] + [0] * 31),
                ("self_arm64_cond_of_1",     _r_eq(1, 1),       [5] + [0] * 31),
                ("self_arm64_cond_of_2",     _r_eq(1, 2),       [1] + [0] * 31),
                ("self_arm64_cond_of_3",     _r_eq(1, 3),       [0] + [0] * 31),
                ("self_arm64_cond_of_4_7",   _r_rng(1, 4, 7),   [5] + [0] * 31),
                ("self_arm64_cond_of_8",     _r_eq(1, 8),       [3] + [0] * 31),
                ("self_arm64_cond_of_9",     _r_eq(1, 9),       [2] + [0] * 31),
                ("self_arm64_cond_of_10_15", _r_rng(1, 10, 15), [5] + [0] * 31),
            ]:
                bm = build_stage10_bundle(s12_arm_elf, ti, sti, si, snm, w_cond, 1, pf, wr)
                cases.append((lbl, bm[0], bm[1], bm[2], 1))
                if lbl == "self_arm64_cond_of_3":
                    self_arm_cond3 = bm

            # 2c. `v_jcc_mode95` (34 AArch64 words — immediately preceded by a 4-byte R_AARCH64_JUMP26
            # at `fn_off - 4`, exercising Stage 12's exact 4-byte vs 8-byte relocation extent check!)
            ti, sti, si, snm, w_mode = _find_arm_self_fn(s8_src, "v_jcc_mode95", (VER,))
            self.assertEqual(len(w_mode), 34)
            self_arm_mode00 = None
            for lbl, pf, wr in [
                ("self_arm64_jcc_mode_0_0", _r_eq(1, 0) + _r_eq(2, 0),     [22] + [0] * 31),
                ("self_arm64_jcc_mode_0_1", _r_eq(1, 0) + _r_eq(2, 1),     [9] + [0] * 31),
                ("self_arm64_jcc_mode_1_0", _r_eq(1, 1) + _r_eq(2, 0),     [9] + [0] * 31),
                ("self_arm64_jcc_mode_1_1", _r_eq(1, 1) + _r_eq(2, 1),     [22] + [0] * 31),
                ("self_arm64_jcc_mode_2_0", _r_eq(1, 2) + _r_eq(2, 0),     [6] + [0] * 31),
                ("self_arm64_jcc_mode_2_1", _r_eq(1, 2) + _r_eq(2, 1),     [25] + [0] * 31),
                ("self_arm64_jcc_mode_3_0", _r_eq(1, 3) + _r_eq(2, 0),     [25] + [0] * 31),
                ("self_arm64_jcc_mode_3_1", _r_eq(1, 3) + _r_eq(2, 1),     [6] + [0] * 31),
                ("self_arm64_jcc_mode_4_x", _r_eq(1, 4) + _r_rng(2, 0, 1), [9] + [0] * 31),
            ]:
                bm = build_stage10_bundle(s12_arm_elf, ti, sti, si, snm, w_mode, 2, pf, wr)
                cases.append((lbl, bm[0], bm[1], bm[2], 1))
                if self_arm_mode00 is None:
                    self_arm_mode00 = bm

            # 2d. `v_jcc_bias95` (34 AArch64 words)
            ti, sti, si, snm, w_bias = _find_arm_self_fn(s8_src, "v_jcc_bias95", (VER,))
            self.assertEqual(len(w_bias), 34)
            for lbl, pf, wr in [
                ("self_arm64_jcc_bias_0_0", _r_eq(1, 0) + _r_eq(2, 0),     [1] + [0] * 31),
                ("self_arm64_jcc_bias_0_1", _r_eq(1, 0) + _r_eq(2, 1),     [0] + [0] * 31),
                ("self_arm64_jcc_bias_1_0", _r_eq(1, 1) + _r_eq(2, 0),     [0] + [0] * 31),
                ("self_arm64_jcc_bias_1_1", _r_eq(1, 1) + _r_eq(2, 1),     [1] + [0] * 31),
                ("self_arm64_jcc_bias_2_0", _r_eq(1, 2) + _r_eq(2, 0),     [0] + [0] * 31),
                ("self_arm64_jcc_bias_2_1", _r_eq(1, 2) + _r_eq(2, 1),     [1] + [0] * 31),
                ("self_arm64_jcc_bias_3_0", _r_eq(1, 3) + _r_eq(2, 0),     [1] + [0] * 31),
                ("self_arm64_jcc_bias_3_1", _r_eq(1, 3) + _r_eq(2, 1),     [0] + [0] * 31),
                ("self_arm64_jcc_bias_4_x", _r_eq(1, 4) + _r_rng(2, 0, 1), [0] + [0] * 31),
            ]:
                bm = build_stage10_bundle(s12_arm_elf, ti, sti, si, snm, w_bias, 2, pf, wr)
                cases.append((lbl, bm[0], bm[1], bm[2], 1))

            arm_self_insns = len(w_reg) + len(w_cond) + len(w_mode) + len(w_bias)
            self.assertEqual(arm_self_insns, 103)

            # ---- 3. SELF-VERIFICATION OF 8 X86-64 FUNCTIONS INSIDE STAGE 12'S OWN `s12_x86_64.o` ----
            with open(objs["x86_64"], "rb") as f:
                s12_x86_elf = f.read()

            parsed_sx = ode_audit.parse_elf64(s12_x86_elf)
            sx_text = parsed_sx["by_name"][".text"][0]
            sx_symtab = next(s for s in parsed_sx["sections"] if s["type"] == 2)
            sx_tb = bytes(sx_text["body"])

            def _find_x86_self_fn(expected_len, head_bytes):
                hits = []
                for s in parsed_sx["symbols"]:
                    if s["type"] != 2 or s["shndx"] != sx_text["idx"]:
                        continue
                    sl = sx_tb[s["value"]:s["value"] + s["size"]]
                    if len(sl) == expected_len and sl.startswith(head_bytes):
                        hits.append((sx_text["idx"], sx_symtab["idx"], s["index"], s["name"], sl))
                self.assertEqual(len(hits), 1, f"len={expected_len} head={head_bytes.hex()} hits={len(hits)}")
                return hits[0]

            def _cover_x86_table(tag, expected_len, head_bytes, table_dict, default_val, max_in=255):
                ti, sti, si, snm, raw = _find_x86_self_fn(expected_len, head_bytes)
                keys = sorted(table_dict.keys())
                first_b = None
                for k in keys:
                    bm = build_stage11_bundle(s12_x86_elf, ti, sti, si, snm, raw, _r_eq(1, k), [table_dict[k]] + [0] * 31)
                    if first_b is None:
                        first_b = bm
                    cases.append((f"self_x86_{tag}_eq{k}", bm[0], bm[1], bm[2], 1))
                lo = 0
                for k in keys:
                    if lo <= k - 1:
                        bm = build_stage11_bundle(s12_x86_elf, ti, sti, si, snm, raw, _r_rng(1, lo, k - 1), [default_val] + [0] * 31)
                        cases.append((f"self_x86_{tag}_rng_{lo}_{k - 1}", bm[0], bm[1], bm[2], 1))
                    lo = k + 1
                if lo <= max_in:
                    bm = build_stage11_bundle(s12_x86_elf, ti, sti, si, snm, raw, _r_rng(1, lo, max_in), [default_val] + [0] * 31)
                    cases.append((f"self_x86_{tag}_rng_{lo}_{max_in}", bm[0], bm[1], bm[2], 1))
                return raw, first_b

            r_jcc8, self_x86_jcc8 = _cover_x86_table("jcc8", 92, bytes.fromhex("4883ff727508"), {114: 0, 115: 1, 116: 4, 117: 5, 118: 2, 119: 3}, 6, 255)
            r_jcc32, _ = _cover_x86_table("jcc32", 110, bytes.fromhex("4881ff82000000"), {130: 0, 131: 1, 132: 4, 133: 5, 134: 2, 135: 3}, 6, 255)
            r_rexrr, _ = _cover_x86_table("rexrr", 40, bytes.fromhex("4883ff487412"), {72: 1, 73: 1, 76: 1, 77: 1}, 0, 255)
            r_rrop, _ = _cover_x86_table("rrop", 95, bytes.fromhex("4881ff89000000"), {1: 3, 33: 14, 41: 5, 49: 7, 57: 8, 137: 2}, 0, 255)
            r_rexri, _ = _cover_x86_table("rexri", 28, bytes.fromhex("4883ff487406"), {72: 1, 73: 1}, 0, 255)
            r_shri, _ = _cover_x86_table("shri", 36, bytes.fromhex("4883ff047508"), {4: 16, 5: 17}, 0, 7)
            r_aluri, _ = _cover_x86_table("aluri", 64, bytes.fromhex("4883ff00750848c7c004"), {0: 4, 4: 15, 5: 6, 7: 9}, 0, 7)
            r_regmap, _ = _cover_x86_table("regmap", 120, bytes.fromhex("4883ff00750848c7c000"), {0: 0, 1: 4, 2: 3, 6: 2, 7: 1, 8: 5, 9: 6, 10: 7}, 8, 15)
            x86_self_bytes = sum(len(x) for x in (r_jcc8, r_jcc32, r_rexrr, r_rrop, r_rexri, r_shri, r_aluri, r_regmap))
            x86_self_insns = sum(len(_decode_x86_stream_to_s8(x)[0]) for x in (r_jcc8, r_jcc32, r_rexrr, r_rrop, r_rexri, r_shri, r_aluri, r_regmap))
            self.assertEqual(x86_self_bytes, 585)
            self.assertEqual(x86_self_insns, 160)

            # ---- 4. 18 Adversarial Cross-ISA, Hardened AArch64, and Hardened x86-64 Attacks ----
            eb_aa, bb_aa, cb_aa, meta_aa = arm_add
            eb_xa, bb_xa, cb_xa, meta_xa = x86_add
            eb_sr, bb_sr, cb_sr, _ = self_arm_reg0
            eb_sc, bb_sc, cb_sc, meta_sc = self_arm_cond3
            eb_sj, bb_sj, cb_sj, _ = self_x86_jcc8

            p_aa = ode_audit.parse_elf64(eb_aa)
            aa_shoff = struct.unpack_from("<Q", eb_aa, 40)[0]
            aa_text = p_aa["by_name"][".text"][0]

            p_sa = ode_audit.parse_elf64(eb_sr)
            sa_shoff = struct.unpack_from("<Q", eb_sr, 40)[0]
            sa_rela = next(s for s in p_sa["sections"] if s["type"] == 4 and s["info"] == p_sa["by_name"][".text"][0]["idx"])

            p_xa = ode_audit.parse_elf64(eb_xa)
            xa_shoff = struct.unpack_from("<Q", eb_xa, 40)[0]
            xa_text = p_xa["by_name"][".text"][0]

            p_sx_rela = next(s for s in parsed_sx["sections"] if s["type"] == 4 and s["info"] == sx_text["idx"])
            sx_shoff = struct.unpack_from("<Q", eb_sj, 40)[0]

            # Cross-ISA / dispatch (1..5)
            e1 = bytearray(eb_aa); struct.pack_into("<H", e1, 18, 243)  # EM_RISCV
            cases.append(("atk01_bad_e_machine_riscv", bytes(e1), bb_aa, cb_aa, 0))
            e2 = bytearray(eb_aa); struct.pack_into("<H", e2, 18, 62)   # spoofed x86 on arm64 ELF
            cases.append(("atk02_cross_isa_spoof_x86_on_arm64", bytes(e2), bb_aa, cb_aa, 0))
            e3 = bytearray(eb_xa); struct.pack_into("<H", e3, 18, 183)  # spoofed arm64 on x86 ELF
            cases.append(("atk03_cross_isa_spoof_arm64_on_x86", bytes(e3), bb_xa, cb_xa, 0))
            cases.append(("atk04_truncated_elf_63", eb_aa[:63], bb_aa, cb_aa, 0))
            cases.append(("atk05_truncated_bundle_95", eb_aa, bb_aa[:95], cb_aa, 0))

            # Hardened AArch64 Stage 12 attacks (6..12)
            e6 = bytearray(eb_aa)
            struct.pack_into("<Q", e6, aa_shoff + aa_text["idx"] * 64 + 8, aa_text["flags"] & ~2)
            cases.append(("atk06_arm64_text_missing_shf_alloc", bytes(e6), bb_aa, cb_aa, 0))

            e7 = bytearray(eb_sr)
            struct.pack_into("<I", e7, sa_shoff + sa_rela["idx"] * 64 + 4, 9)  # SHT_REL targeting .text
            cases.append(("atk07_arm64_sht_rel_targeting_text", bytes(e7), bb_sr, cb_sr, 0))

            e8 = bytearray(eb_sr)
            struct.pack_into("<I", e8, sa_rela["offset"] + 4, 1)  # non-zero high-32 r_offset
            cases.append(("atk08_arm64_reloc_high32_nonzero", bytes(e8), bb_sr, cb_sr, 0))

            e9 = bytearray(eb_aa)
            struct.pack_into("<Q", e9, aa_shoff + aa_text["idx"] * 64 + 8, aa_text["flags"] | 1)
            cases.append(("atk09_arm64_wx_text_writable", bytes(e9), bb_aa, cb_aa, 0))

            e10 = bytearray(eb_aa)
            struct.pack_into("<Q", e10, aa_shoff + p_aa["shstrndx"] * 64 + 8, 1 | 4)
            cases.append(("atk10_arm64_wx_shstrtab", bytes(e10), bb_aa, cb_aa, 0))

            e11 = bytearray(eb_aa)
            aa_sym = p_aa["symbols"][meta_aa["sym_idx"]]
            e11[aa_text["offset"] + aa_sym["value"]] ^= 0x01
            cases.append(("atk11_arm64_tampered_insn_word", bytes(e11), bb_aa, cb_aa, 0))

            # Attack 12: AArch64 forged `a != b` dead-branch pair on `cond_of` inside `s12_arm64.o`
            po_sc, so_sc = meta_sc["prog_off"], meta_sc["states_off"]
            n_st_sc = struct.unpack_from("<I", bb_sc, po_sc + 12)[0]
            bne_si = next(
                i for i in range(n_st_sc)
                if struct.unpack_from("<I", bb_sc, po_sc + 32 + struct.unpack_from("<I", bb_sc, so_sc + i * 64)[0] * 16)[0] == 10
                and struct.unpack_from("<I", bb_sc, so_sc + i * 64 + 24)[0] == 0xFFFFFFFF
            )
            pair_off = struct.unpack_from("<I", bb_sc, so_sc + bne_si * 64 + 32)[0]
            c1_off, _ = struct.unpack_from("<2I", cb_sc, pair_off)
            c12 = bytearray(cb_sc)
            struct.pack_into("<2I", c12, pair_off, c1_off, c1_off)
            cases.append(("atk12_arm64_forged_bne_dead_cert", eb_sc, bb_sc, bytes(c12), 0))

            # Hardened x86-64 Stage 12 attacks (13..18)
            po_xa, so_xa = meta_xa["prog_off"], meta_xa["states_off"]
            n_st_xa = struct.unpack_from("<I", bb_xa, po_xa + 12)[0]
            add_si = next(
                i for i in range(n_st_xa)
                if struct.unpack_from("<I", bb_xa, po_xa + 32 + struct.unpack_from("<I", bb_xa, so_xa + i * 64)[0] * 16)[0] in (3, 4)
            )
            b13 = bytearray(bb_xa)
            add_succ = struct.unpack_from("<I", b13, so_xa + add_si * 64 + 24)[0]
            struct.pack_into("<I", b13, so_xa + add_succ * 64 + 20, 1)
            cases.append(("atk13_x86_stale_flags_after_add", eb_xa, bytes(b13), cb_xa, 0))

            e14 = bytearray(eb_sj)
            struct.pack_into("<I", e14, sx_shoff + p_sx_rela["idx"] * 64 + 4, 9)
            cases.append(("atk14_x86_sht_rel_targeting_text", bytes(e14), bb_sj, cb_sj, 0))

            e15 = bytearray(eb_sj)
            struct.pack_into("<I", e15, p_sx_rela["offset"] + 4, 1)
            cases.append(("atk15_x86_reloc_high32_nonzero", bytes(e15), bb_sj, cb_sj, 0))

            e16 = bytearray(eb_xa)
            struct.pack_into("<Q", e16, xa_shoff + xa_text["idx"] * 64 + 8, xa_text["flags"] & ~2)
            cases.append(("atk16_x86_text_missing_shf_alloc", bytes(e16), bb_xa, cb_xa, 0))

            e17 = bytearray(eb_xa)
            struct.pack_into("<Q", e17, xa_shoff + xa_text["idx"] * 64 + 8, xa_text["flags"] | 1)
            cases.append(("atk17_x86_wx_text_writable", bytes(e17), bb_xa, cb_xa, 0))

            e18 = bytearray(eb_xa)
            xa_sym = p_xa["symbols"][meta_xa["sym_idx"]]
            e18[xa_text["offset"] + xa_sym["value"]] ^= 0x01
            cases.append(("atk18_x86_tampered_opcode", bytes(e18), bb_xa, cb_xa, 0))

            # Attack 19: Boundary-overlap check — mutate a `.rela.text` entry right at `fn_off - 4`
            # (or inject an 8-byte R_AARCH64_ABS64=257 at `fn_off - 4`) so its 8-byte write crosses
            # into `v_jcc_mode95` `[fn_off, fn_off + 136)` -> MUST be refused!
            eb_sm, bb_sm, cb_sm, meta_sm = self_arm_mode00
            p_sm = ode_audit.parse_elf64(eb_sm)
            sm_sym = p_sm["symbols"][meta_sm["sym_idx"]]
            sm_rela = next(s for s in p_sm["sections"] if s["type"] == 4 and s["info"] == p_sm["by_name"][".text"][0]["idx"])
            e19 = bytearray(eb_sm)
            # Point the first `.rela.text` entry at `fn_off - 4` with type `R_AARCH64_ABS64 = 257` (8-byte write!)
            struct.pack_into("<Q", e19, sm_rela["offset"], sm_sym["value"] - 4)
            struct.pack_into("<I", e19, sm_rela["offset"] + 8, 257)
            cases.append(("atk19_arm64_8byte_reloc_boundary_overlap", bytes(e19), bb_sm, cb_sm, 0))

            n_pos = sum(1 for c in cases if c[4] == 1)
            n_atk = sum(1 for c in cases if c[4] == 0)
            self.assertEqual(n_atk, 19)
            self.assertGreaterEqual(n_pos, 90)

            manifest = []
            for idx, (label, eb_i, bb_i, cb_i, exp) in enumerate(cases):
                ep = os.path.join(d, f"c{idx}_e.bin")
                bp = os.path.join(d, f"c{idx}_b.bin")
                cp = os.path.join(d, f"c{idx}_c.bin")
                with open(ep, "wb") as f:
                    f.write(eb_i)
                with open(bp, "wb") as f:
                    f.write(bb_i)
                with open(cp, "wb") as f:
                    f.write(cb_i)
                manifest.append((label, ep, len(eb_i), bp, len(bb_i), cp, len(cb_i), exp))

            def stage12_c_body(fn_call):
                lines = [
                    "    struct timespec t0, t1;",
                    "    clock_gettime(CLOCK_MONOTONIC, &t0);",
                ]
                for label, ep, en, bp, bn, cp, cn, exp in manifest:
                    lines.append(f"    {{ /* {label} (expect {exp}) */")
                    lines.append(f'        uint8_t *eb = read_all("{ep}", {en});')
                    lines.append(f'        uint8_t *bb = read_all("{bp}", {bn});')
                    lines.append(f'        uint8_t *cb = read_all("{cp}", {cn});')
                    lines.append(f"        uint64_t got = {fn_call}(eb, {en}, bb, {bn}, cb, {cn});")
                    lines.append(
                        f'        if (got != {exp}ULL) {{ fprintf(stderr, "FAIL {label}: got=%llu want={exp}\\n", '
                        f"(unsigned long long)got); return 1; }}"
                    )
                    lines.append("        free(eb); free(bb); free(cb);")
                    lines.append("    }")
                lines.append("    clock_gettime(CLOCK_MONOTONIC, &t1);")
                lines.append("    double ms = (t1.tv_sec - t0.tv_sec) * 1000.0 + (t1.tv_nsec - t0.tv_nsec) / 1e6;")
                lines.append(
                    f'    fprintf(stderr, "stage12_native: {n_pos}/{n_pos} dual-ISA raw ELF64 + self-check '
                    f'(12 fns: 4 arm64 [103 insns] + 8 x86_64 [160 insns], 997 B) + '
                    f'{n_atk}/{n_atk} attacks OK in %.3f ms\\n", ms);'
                )
                return "\n".join(lines)

            read_helper = """
static uint8_t *read_all(const char *path, size_t n) {
    uint8_t *buf = (uint8_t *)malloc(n ? n : 1);
    FILE *fp = fopen(path, "rb");
    if (!buf || !fp || (n && fread(buf, 1, n, fp) != n)) exit(2);
    fclose(fp);
    return buf;
}
"""
            ran_native = False
            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if IS_LINUX_X86 and cc:
                ran_native = True
                sym = syms["x86_64"]
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
uint64_t {sym}(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
int main(void) {{
{stage12_c_body(sym)}
    puts("verifier_stage12_x86: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s12.c")
                exe_p = os.path.join(d, "run_s12")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run([cc, "-O1", "-o", exe_p, c_p, objs["x86_64"]], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage12_x86: OK")
                if r.stderr.strip():
                    print(r.stderr.strip(), file=sys.stderr)

            if IS_MAC_ARM and shutil.which("clang"):
                ran_native = True
                with open(objs["arm64"], "rb") as f:
                    b = f.read()
                _, _, _, _, _, _, e_shoff, _, _, _, _, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(
                    "<16sHHIQQQIHHHHHH", b, 0
                )
                secs = [
                    struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize)
                    for i in range(e_shnum)
                ]
                shstr_off = secs[e_shstrndx][4]
                sname = lambda idx: b[shstr_off + idx:b.index(0, shstr_off + idx)].decode("ascii", "replace")
                tb, eoff, sv = b"", 0, {}
                for sn, st, _, _, so, sz, sl in secs:
                    if sname(sn) == ".text":
                        tb = b[so:so + sz]
                    elif st == 2:
                        stro = secs[sl][4]
                        for idx, pos in enumerate(range(so, so + sz, 24)):
                            nm, _, _, _, val, _ = struct.unpack_from("<IBBHQQ", b, pos)
                            sv[idx] = val
                            if b[stro + nm:b.index(0, stro + nm)].decode("ascii", "replace") == syms["arm64"]:
                                eoff = val
                buf = bytearray(tb)
                for sn, st, _, _, so, sz, _ in secs:
                    if st == 4 and sname(sn) == ".rela.text":
                        for pos in range(so, so + sz, 24):
                            ro, ri, ra = struct.unpack_from("<QQq", b, pos)
                            if (ri & 0xFFFFFFFF) in (282, 283):
                                imm26 = (((sv[ri >> 32] + ra) - ro) >> 2) & 0x03FFFFFF
                                ins = struct.unpack_from("<I", buf, ro)[0]
                                struct.pack_into("<I", buf, ro, (ins & 0xFC000000) | imm26)
                bin_p = os.path.join(d, "s12_arm64.bin")
                with open(bin_p, "wb") as bf:
                    bf.write(bytes(buf))
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#include <pthread.h>
#include <libkern/OSCacheControl.h>
typedef uint64_t (*s12_fn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
static s12_fn_t load_jit(const char *path, size_t n, size_t entry_off) {{
    if (!pthread_jit_write_protect_supported_np()) exit(2);
    uint8_t *tmp = read_all(path, n);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (s12_fn_t)((uint8_t *)p + entry_off);
}}
int main(void) {{
    s12_fn_t fn_s12 = load_jit("{bin_p}", {len(buf)}, {eoff});
{stage12_c_body("fn_s12")}
    puts("verifier_stage12_arm64: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s12_arm64.c")
                exe_p = os.path.join(d, "run_s12_arm64")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage12_arm64: OK")
                if r.stderr.strip():
                    print(r.stderr.strip(), file=sys.stderr)
            if IS_LINUX_X86 or IS_MAC_ARM:
                self.assertTrue(ran_native, "native host execution did not run")


if __name__ == "__main__":
    unittest.main()
