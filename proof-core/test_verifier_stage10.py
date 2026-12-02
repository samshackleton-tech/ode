#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 10 (`examples/verifier/verifier_stage10.ode`).

Verifies the 81-function end-to-end raw ELF64 `.o` AArch64 verifier in 100% portable
High-Level Ode (eliminating the external ELF64 parser from Bob's reliance set by
parsing, auditing W^X, binding symbols & relocations, and checking machine-code
words straight from verbatim raw ELF64 `.o` files before calling Stage 9):
  1. Packs and dual-verifies (`odeverify` + `ode-verify2`) on BOTH x86-64 and AArch64
     with an identical nameless contract ID across architectures and 100% executable
     coverage (81 functions, 0 hooks).
  2. Executes Stage 10 natively on the host CPU (x86-64 Linux ELF or Apple Silicon
     AArch64 JIT):
       - 4 real Ode programs compiled to verbatim raw ELF64 AArch64 `.o` files on disk
         (zero external ELF parser or decoder in the verification loop);
       - 30 raw-ELF self-verification proofs covering 100% of the input domains of FOUR
         real functions inside Stage 10's OWN compiled `s10_arm64.o` ELF64 file on disk
         (103 real AArch64 instructions: `reg_of` [13 words], `cond_of` [22 words],
         `v_jcc_mode95` [34 words], and `v_jcc_bias95` [34 words]);
       - 15 adversarial ELF64 header, W^X, section-name, symbol-type/name, relocation-
         injection, raw-`.text` tamper, `b.ne` condition-code, half-refuted `a != b`
         dead-branch certificate, padding, and proof-certificate attacks (all 15 must be
         refused with return value 0).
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
from test_verifier_stage9 import build_stage9_bundle

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_MAC_ARM = platform.system() == "Darwin" and ARM_MACHINE

EXPECTED_STAGE10_CONTRACT = "n7qx73kagghvlyq4cuz2luyt27uvbhrttofirzedqze4jmtegnkq"


def _pack_stage10_arch(args):
    src_path, arch, obj, prf = args
    tool = os.path.join(LANG, "ode_tool.py")
    cmd = [
        sys.executable, tool, "pack", src_path,
        "--fn", "v_verify_elf64_arm64",
        "--target", arch, "--c-abi",
        "--verifier", "both",
        "--store", VER, "--store", TASKS,
        "--out", obj, "--proof", prf,
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"Stage 10 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE10_CONTRACT, verifier="both",
    )
    return arch, obj, res


def _compile_arm64_elf(src_txt, fn_name, workdir):
    src_p = os.path.join(workdir, f"{fn_name}.ode")
    obj_p = os.path.join(workdir, f"{fn_name}.o")
    prf_p = os.path.join(workdir, f"{fn_name}.proof")
    with open(src_p, "w", encoding="utf-8") as f:
        f.write(src_txt)
    res = ode_audit.pack_verified(
        src_p, out_obj=obj_p, out_proof=prf_p,
        fn_name=fn_name, target="arm64", c_abi=True, verifier="odeverify",
    )
    assert res["verdict"] == "shown", res
    with open(obj_p, "rb") as f:
        elf_bytes = f.read()
    return elf_bytes, res["symbol"]


def _locate_elf_sym(elf_bytes, sym_name=None, match_code=None):
    parsed = ode_audit.parse_elf64(elf_bytes)
    text_sec = parsed["by_name"][".text"][0]
    symtab_sec = next(s for s in parsed["sections"] if s["type"] == 2)
    text_body = bytes(text_sec["body"])
    for s in parsed["symbols"]:
        if s["type"] != 2 or s["shndx"] != text_sec["idx"]:
            continue
        if sym_name is not None and s["name"] != sym_name:
            continue
        if match_code is not None:
            sl = text_body[s["value"]:s["value"] + s["size"]]
            if sl != match_code:
                continue
        words = list(struct.unpack(f"<{s['size'] // 4}I", text_body[s["value"]:s["value"] + s["size"]]))
        return text_sec["idx"], symtab_sec["idx"], s["index"], s["name"], words
    raise AssertionError(f"symbol not found in ELF (sym_name={sym_name!r})")


def build_stage10_bundle(elf_bytes, text_sh_idx, symtab_sh_idx, sym_idx, sym_name, words, n_args, pre_facts, want_row):
    """Build Stage 10 `(elf, bundle, certs)` triple from raw ELF64 `.o` bytes and Stage 9 witness."""
    pb, sb, cb, coff, w64 = build_stage9_bundle(words, n_args, pre_facts, want_row)
    name_b = sym_name.encode("ascii")
    assert 1 <= len(name_b) <= 64
    prog_off = 96
    prog_len = len(pb)
    states_off = ((prog_off + prog_len + 15) // 16) * 16
    states_len = len(sb)
    bundle = bytearray(states_off + states_len)
    struct.pack_into(
        "<8I", bundle, 0,
        prog_off, prog_len, states_off, states_len,
        text_sh_idx, symtab_sh_idx, sym_idx, len(name_b),
    )
    bundle[32:32 + len(name_b)] = name_b
    bundle[prog_off:prog_off + prog_len] = pb
    bundle[states_off:states_off + states_len] = sb
    return elf_bytes, bytes(bundle), cb, {
        "prog_off": prog_off,
        "states_off": states_off,
        "code_off": coff,
        "w64": w64,
        "text_sh_idx": text_sh_idx,
        "symtab_sh_idx": symtab_sh_idx,
        "sym_idx": sym_idx,
        "sym_name": sym_name,
    }


@unittest.skipUnless(shutil.which("lake"), "Lean's `lake` is not installed here")
class VerifierStage10Tests(unittest.TestCase):
    def test_stage10_raw_elf64_arm64_verifier_dual_and_native(self):
        src_path = os.path.join(VER, "verifier_stage10.ode")
        self.assertTrue(os.path.isfile(src_path))
        with tempfile.TemporaryDirectory(prefix="ode_s10_") as d:
            objs, syms, contract_ids = {}, {}, {}
            tasks = [
                (src_path, arch, os.path.join(d, f"s10_{arch}.o"), os.path.join(d, f"s10_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                for arch, obj, res in pool.map(_pack_stage10_arch, tasks):
                    self.assertEqual(res["verdict"], "shown", f"Stage 10 pack failed on {arch}: {res}")
                    self.assertEqual(res["contract_b32"], EXPECTED_STAGE10_CONTRACT)
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res["verifiers"]["verify2"]["ok"])
                    self.assertEqual(res["coverage"]["functions"], 81)
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    objs[arch] = obj
                    syms[arch] = res["symbol"]
                    contract_ids[arch] = res["contract_b32"]
            self.assertEqual(contract_ids["x86_64"], contract_ids["arm64"])

            # ---- 4 real Ode programs verified straight from verbatim raw ELF64 `.o` files ----
            real_programs = [
                (
                    "add3_plus7",
                    3,
                    """\
fn add3_plus7(a: number, b: number, c: number) -> u64
    requires a <= 1000000000, b <= 1000000000, c <= 1000000000
    returns a + b + c + 7
    trace depends on a, b, c
    stack 0
{
    let s1: u64 := a + b
    let s2: u64 := s1 + c
    return s2 + 7
}
""",
                    [
                        [0, 1] + [0] * 30, [10**9, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [10**9, 0, -1] + [0] * 29,
                        [0, 0, 0, 1] + [0] * 28, [10**9, 0, 0, -1] + [0] * 28,
                    ],
                    [7, 1, 1, 1] + [0] * 28,
                ),
                (
                    "guarded_sub_dead",
                    2,
                    """\
fn guarded_sub_dead(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000, b <= a
    returns a - b
    trace depends on a, b
    stack 0
{
    if a < b { return 999 }
    return a - b
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                        [0, 1, -1] + [0] * 29,
                    ],
                    [0, 1, -1] + [0] * 29,
                ),
                (
                    "branch_both_live",
                    2,
                    """\
fn branch_both_live(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns a + b
    trace depends on a, b
    stack 0
{
    if a < b {
        let d: u64 := b - a
        let t: u64 := a + a
        return t + d
    }
    let d2: u64 := a - b
    let t2: u64 := b + b
    return t2 + d2
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                    ],
                    [0, 1, 1] + [0] * 29,
                ),
                (
                    "eq_branch_linear",
                    2,
                    """\
fn eq_branch_linear(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns a + b
    trace depends on a, b
    stack 0
{
    if a != b {
        return a + b
    }
    return a + a
}
""",
                    [
                        [0, 1] + [0] * 30, [1000, -1] + [0] * 30,
                        [0, 0, 1] + [0] * 29, [1000, 0, -1] + [0] * 29,
                    ],
                    [0, 1, 1] + [0] * 29,
                ),
            ]

            cases = []  # (label, elf, bundle, certs, expect_ok)
            bundles = {}
            for name, n_args, src_txt, pre_f, want_r in real_programs:
                elf_b, sym_nm = _compile_arm64_elf(src_txt, name, d)
                t_idx, st_idx, s_idx, found_nm, words = _locate_elf_sym(elf_b, sym_name=sym_nm)
                eb, bb, cb, meta = build_stage10_bundle(
                    elf_b, t_idx, st_idx, s_idx, found_nm, words, n_args, pre_f, want_r,
                )
                cases.append((f"real_elf_{name}", eb, bb, cb, 1))
                bundles[name] = (eb, bb, cb, meta)

            # ---- Raw-ELF Self-Verification: feed Stage 10's OWN verbatim `s10_arm64.o` straight from disk! ----
            # Self-verify 100% of the full input domain of FOUR real functions inside `s10_arm64.o`
            # (103 real AArch64 instructions total):
            #   1. `reg_of`       (13 words, 4 partitions covering `0 <= r <= 31`)
            #   2. `cond_of`      (22 words, 8 partitions covering `0 <= c <= 15`)
            #   3. `v_jcc_mode95` (34 words, 9 partitions covering `0 <= cond <= 4, 0 <= side <= 1`)
            #   4. `v_jcc_bias95` (34 words, 9 partitions covering `0 <= cond <= 4, 0 <= side <= 1`)
            with open(objs["arm64"], "rb") as f:
                s10_elf = f.read()

            def _find_self_fn(src_file, fn_name, extra_stores):
                fo = os.path.join(d, f"self_{fn_name}_arm64.o")
                fp = os.path.join(d, f"self_{fn_name}_arm64.proof")
                fres = ode_audit.pack_verified(
                    src_file, out_obj=fo, out_proof=fp,
                    fn_name=fn_name, target="arm64", c_abi=True,
                    verifier="odeverify", stores=extra_stores,
                )
                self.assertEqual(fres["verdict"], "shown", f"helper {fn_name} failed: {fres}")
                with open(fo, "rb") as ff:
                    ftext = bytes(ode_audit.parse_elf64(ff.read())["by_name"][".text"][0]["body"])
                return _locate_elf_sym(s10_elf, match_code=ftext)

            def _r_eq(var_idx, k):
                r_ge = [-k] + [0] * 31
                r_ge[var_idx] = 1
                r_le = [k] + [0] * 31
                r_le[var_idx] = -1
                return [r_ge, r_le]

            def _r_rng(var_idx, lo, hi):
                r_ge = [-lo] + [0] * 31
                r_ge[var_idx] = 1
                r_le = [hi] + [0] * 31
                r_le[var_idx] = -1
                return [r_ge, r_le]

            dec_ref = os.path.join(TASKS, "verifier_arm64_decode_reference.ode")
            s8_src = os.path.join(VER, "verifier_stage8.ode")

            # 1. `reg_of` (13 words)
            t_idx, st_idx, s_idx, reg_sym_nm, self_reg_words = _find_self_fn(dec_ref, "reg_of", (TASKS,))
            self.assertEqual(len(self_reg_words), 13)
            for label, pf, wr in [
                ("self_elf_reg_of_0_3",   _r_rng(1, 0, 3),   [0, 1] + [0] * 30),
                ("self_elf_reg_of_4_7",   _r_rng(1, 4, 7),   [8] + [0] * 31),
                ("self_elf_reg_of_8_11",  _r_rng(1, 8, 11),  [-4, 1] + [0] * 30),
                ("self_elf_reg_of_12_31", _r_rng(1, 12, 31), [8] + [0] * 31),
            ]:
                eb, bb, cb, meta = build_stage10_bundle(
                    s10_elf, t_idx, st_idx, s_idx, reg_sym_nm, self_reg_words, 1, pf, wr,
                )
                cases.append((label, eb, bb, cb, 1))
                if label == "self_elf_reg_of_0_3":
                    self_case = (eb, bb, cb, meta)

            # 2. `cond_of` (22 words, `b.ne` chain)
            ct_idx, cst_idx, cs_idx, cond_sym_nm, self_cond_words = _find_self_fn(dec_ref, "cond_of", (TASKS,))
            self.assertEqual(len(self_cond_words), 22)
            for label, pf, wr in [
                ("self_elf_cond_of_0",     _r_eq(1, 0),       [4] + [0] * 31),
                ("self_elf_cond_of_1",     _r_eq(1, 1),       [5] + [0] * 31),
                ("self_elf_cond_of_2",     _r_eq(1, 2),       [1] + [0] * 31),
                ("self_elf_cond_of_3",     _r_eq(1, 3),       [0] + [0] * 31),
                ("self_elf_cond_of_4_7",   _r_rng(1, 4, 7),   [5] + [0] * 31),
                ("self_elf_cond_of_8",     _r_eq(1, 8),       [3] + [0] * 31),
                ("self_elf_cond_of_9",     _r_eq(1, 9),       [2] + [0] * 31),
                ("self_elf_cond_of_10_15", _r_rng(1, 10, 15), [5] + [0] * 31),
            ]:
                eb, bb, cb, meta = build_stage10_bundle(
                    s10_elf, ct_idx, cst_idx, cs_idx, cond_sym_nm, self_cond_words, 1, pf, wr,
                )
                cases.append((label, eb, bb, cb, 1))
                if label == "self_elf_cond_of_3":
                    self_cond_eq3 = (eb, bb, cb, meta)

            # 3. `v_jcc_mode95` (34 words, 2-arg nested `b.ne` table inside Stage 8!)
            mt_idx, mst_idx, ms_idx, mode_sym_nm, self_mode_words = _find_self_fn(s8_src, "v_jcc_mode95", (VER,))
            self.assertEqual(len(self_mode_words), 34)
            for label, pf, wr in [
                ("self_elf_jcc_mode_0_0", _r_eq(1, 0) + _r_eq(2, 0),    [22] + [0] * 31),
                ("self_elf_jcc_mode_0_1", _r_eq(1, 0) + _r_eq(2, 1),    [9] + [0] * 31),
                ("self_elf_jcc_mode_1_0", _r_eq(1, 1) + _r_eq(2, 0),    [9] + [0] * 31),
                ("self_elf_jcc_mode_1_1", _r_eq(1, 1) + _r_eq(2, 1),    [22] + [0] * 31),
                ("self_elf_jcc_mode_2_0", _r_eq(1, 2) + _r_eq(2, 0),    [6] + [0] * 31),
                ("self_elf_jcc_mode_2_1", _r_eq(1, 2) + _r_eq(2, 1),    [25] + [0] * 31),
                ("self_elf_jcc_mode_3_0", _r_eq(1, 3) + _r_eq(2, 0),    [25] + [0] * 31),
                ("self_elf_jcc_mode_3_1", _r_eq(1, 3) + _r_eq(2, 1),    [6] + [0] * 31),
                ("self_elf_jcc_mode_4_x", _r_eq(1, 4) + _r_rng(2, 0, 1), [9] + [0] * 31),
            ]:
                eb, bb, cb, meta = build_stage10_bundle(
                    s10_elf, mt_idx, mst_idx, ms_idx, mode_sym_nm, self_mode_words, 2, pf, wr,
                )
                cases.append((label, eb, bb, cb, 1))

            # 4. `v_jcc_bias95` (34 words, 2-arg nested `b.ne` table inside Stage 8!)
            bt_idx, bst_idx, bs_idx, bias_sym_nm, self_bias_words = _find_self_fn(s8_src, "v_jcc_bias95", (VER,))
            self.assertEqual(len(self_bias_words), 34)
            for label, pf, wr in [
                ("self_elf_jcc_bias_0_0", _r_eq(1, 0) + _r_eq(2, 0),    [1] + [0] * 31),
                ("self_elf_jcc_bias_0_1", _r_eq(1, 0) + _r_eq(2, 1),    [0] + [0] * 31),
                ("self_elf_jcc_bias_1_0", _r_eq(1, 1) + _r_eq(2, 0),    [0] + [0] * 31),
                ("self_elf_jcc_bias_1_1", _r_eq(1, 1) + _r_eq(2, 1),    [1] + [0] * 31),
                ("self_elf_jcc_bias_2_0", _r_eq(1, 2) + _r_eq(2, 0),    [0] + [0] * 31),
                ("self_elf_jcc_bias_2_1", _r_eq(1, 2) + _r_eq(2, 1),    [1] + [0] * 31),
                ("self_elf_jcc_bias_3_0", _r_eq(1, 3) + _r_eq(2, 0),    [1] + [0] * 31),
                ("self_elf_jcc_bias_3_1", _r_eq(1, 3) + _r_eq(2, 1),    [0] + [0] * 31),
                ("self_elf_jcc_bias_4_x", _r_eq(1, 4) + _r_rng(2, 0, 1), [0] + [0] * 31),
            ]:
                eb, bb, cb, meta = build_stage10_bundle(
                    s10_elf, bt_idx, bst_idx, bs_idx, bias_sym_nm, self_bias_words, 2, pf, wr,
                )
                cases.append((label, eb, bb, cb, 1))

            # ---- 15 Adversarial Raw-ELF64, W^X, Symbol, Relocation, b.ne, and Proof Attacks (ALL MUST return 0!) ----
            eb_add, bb_add, cb_add, meta_add = bundles["add3_plus7"]
            parsed_add = ode_audit.parse_elf64(eb_add)
            e_shoff = struct.unpack_from("<Q", eb_add, 40)[0]
            text_sec = parsed_add["by_name"][".text"][0]
            shstr_sec = parsed_add["sections"][parsed_add["shstrndx"]]
            symtab_sec = parsed_add["sections"][meta_add["symtab_sh_idx"]]

            # Attack 1: Corrupt ELF magic byte
            e1 = bytearray(eb_add)
            e1[0] = 0x7E
            cases.append(("atk01_bad_elf_magic", bytes(e1), bb_add, cb_add, 0))

            # Attack 2: Wrong e_machine (x86-64=62 instead of AArch64=183)
            e2 = bytearray(eb_add)
            struct.pack_into("<H", e2, 18, 62)
            cases.append(("atk02_wrong_e_machine_x86", bytes(e2), bb_add, cb_add, 0))

            # Attack 3: W^X violation — mark `.text` writable (`SHF_WRITE | SHF_EXECINSTR`)
            e3 = bytearray(eb_add)
            tsh_off = e_shoff + text_sec["idx"] * 64
            struct.pack_into("<Q", e3, tsh_off + 8, text_sec["flags"] | 1)
            cases.append(("atk03_wx_violation_text_writable", bytes(e3), bb_add, cb_add, 0))

            # Attack 4: W^X violation on a DIFFERENT section (`.shstrtab` marked RWX!)
            e4 = bytearray(eb_add)
            ssh_off = e_shoff + parsed_add["shstrndx"] * 64
            struct.pack_into("<Q", e4, ssh_off + 8, 1 | 4)
            cases.append(("atk04_wx_violation_other_section", bytes(e4), bb_add, cb_add, 0))

            # Attack 5: Rename `.text` in `.shstrtab` to `.fake`
            e5 = bytearray(eb_add)
            name_at = shstr_sec["offset"] + text_sec["sh_name"]
            e5[name_at:name_at + 5] = b".fake"
            cases.append(("atk05_spoofed_text_section_name", bytes(e5), bb_add, cb_add, 0))

            # Attack 6: Change symbol st_type from STT_FUNC (2) to STT_OBJECT (1)
            e6 = bytearray(eb_add)
            sym_at = symtab_sec["offset"] + meta_add["sym_idx"] * 24
            e6[sym_at + 4] = (e6[sym_at + 4] & 0xF0) | 1
            cases.append(("atk06_sym_wrong_st_type", bytes(e6), bb_add, cb_add, 0))

            # Attack 7: Symbol name mismatch in bundle (wrong contract hash byte)
            b7 = bytearray(bb_add)
            b7[32 + 10] ^= 1
            cases.append(("atk07_sym_name_mismatch", eb_add, bytes(b7), cb_add, 0))

            # Attack 8: Symbol name prefix spoofing (`sym_name_len` shortened by 1 -> missing NUL)
            b8 = bytearray(bb_add)
            struct.pack_into("<I", b8, 28, len(meta_add["sym_name"]) - 1)
            cases.append(("atk08_sym_name_prefix_no_nul", eb_add, bytes(b8), cb_add, 0))

            # Attack 9: Inject a `.rela.text` relocation overlapping `reg_of` inside `s10_arm64.o`!
            eb_self, bb_self, cb_self, meta_self = self_case
            parsed_self = ode_audit.parse_elf64(eb_self)
            rela_sec = parsed_self["by_name"][".rela.text"][0]
            reg_sym_entry = parsed_self["symbols"][meta_self["sym_idx"]]
            e9 = bytearray(eb_self)
            # Overwrite first `.rela.text` entry's `r_offset` to point right into `reg_of`!
            struct.pack_into("<Q", e9, rela_sec["offset"], reg_sym_entry["value"])
            cases.append(("atk09_injected_rela_overlapping_fn", bytes(e9), bb_self, cb_self, 0))

            # Attack 10: Raw `.text` opcode bit-flip directly inside the ELF64 `.o` file (`add` -> `sub`)
            e10 = bytearray(eb_add)
            add_idx = next(
                i for i, w in enumerate(meta_add["w64"])
                if (w >> 21) == 1112 and ((w >> 10) & 63) == 0
            )
            at_word = text_sec["offset"] + 4 * add_idx
            orig_w = struct.unpack_from("<I", e10, at_word)[0]
            struct.pack_into("<I", e10, at_word, orig_w ^ (1 << 30))
            cases.append(("atk10_raw_elf_text_byte_flip", bytes(e10), bb_add, cb_add, 0))

            # Attack 11: Non-`ret` padding word in `prog` beyond `st_size`
            b11 = bytearray(bb_add)
            pad_at = meta_add["prog_off"] + meta_add["code_off"] + 4 * 63
            struct.pack_into("<I", b11, pad_at, 0xD503201F)  # nop instead of ret
            cases.append(("atk11_non_ret_padding_word", eb_add, bytes(b11), cb_add, 0))

            # Attack 12: Valid raw ELF64 `.o` + matching `.text`, corrupted Stage-9/8 proof cert
            b12 = bytearray(bb_add)
            po = meta_add["prog_off"]
            so = meta_add["states_off"]
            n_st = struct.unpack_from("<I", b12, po + 12)[0]
            add_si = next(
                i for i in range(n_st)
                if struct.unpack_from("<I", b12, po + 32 + struct.unpack_from("<I", b12, so + i * 64)[0] * 16)[0] in (3, 4)
            )
            struct.pack_into("<I", b12, so + add_si * 64 + 36, 0)
            cases.append(("atk12_valid_elf_corrupt_s9_proof", eb_add, bytes(b12), cb_add, 0))

            # Attack 13: Forged `a != b` dead cert pair `(c1, c1)` (only refutes `<`, not `>`)
            eb_c3, bb_c3, cb_c3, meta_c3 = self_cond_eq3
            po_c3 = meta_c3["prog_off"]
            so_c3 = meta_c3["states_off"]
            n_st_c3 = struct.unpack_from("<I", bb_c3, po_c3 + 12)[0]
            bne_si = next(
                i for i in range(n_st_c3)
                if struct.unpack_from("<I", bb_c3, po_c3 + 32 + struct.unpack_from("<I", bb_c3, so_c3 + i * 64)[0] * 16)[0] == 10
                and struct.unpack_from("<I", bb_c3, so_c3 + i * 64 + 24)[0] == 0xFFFFFFFF
            )
            pair_off = struct.unpack_from("<I", bb_c3, so_c3 + bne_si * 64 + 32)[0]
            c1_off, c2_off = struct.unpack_from("<2I", cb_c3, pair_off)
            c13 = bytearray(cb_c3)
            struct.pack_into("<2I", c13, pair_off, c1_off, c1_off)
            cases.append(("atk13_forged_ne_dead_only_lt", eb_c3, bb_c3, bytes(c13), 0))

            # Attack 14: Forged `a != b` dead cert pair `(c2, c2)` (only refutes `>`, not `<`)
            c14 = bytearray(cb_c3)
            struct.pack_into("<2I", c14, pair_off, c2_off, c2_off)
            cases.append(("atk14_forged_ne_dead_only_gt", eb_c3, bb_c3, bytes(c14), 0))

            # Attack 15: Tamper `b.ne` condition code in `cond_of` inside `s10_arm64.o` (`NE=1` -> `AL=14`)
            e15 = bytearray(eb_c3)
            b15 = bytearray(bb_c3)
            parsed_c3 = ode_audit.parse_elf64(eb_c3)
            c3_text = parsed_c3["by_name"][".text"][0]
            c3_sym = parsed_c3["symbols"][meta_c3["sym_idx"]]
            bne_word_idx = next(i for i, w in enumerate(self_cond_words) if (w >> 24) == 0x54 and (w & 15) == 1)
            bad_w = (self_cond_words[bne_word_idx] & ~15) | 14
            struct.pack_into("<I", e15, c3_text["offset"] + c3_sym["value"] + 4 * bne_word_idx, bad_w)
            struct.pack_into("<I", b15, po_c3 + meta_c3["code_off"] + 4 * bne_word_idx, bad_w)
            cases.append(("atk15_tamper_bne_cond_code", bytes(e15), bytes(b15), cb_c3, 0))

            n_pos = sum(1 for c in cases if c[4] == 1)
            n_atk = sum(1 for c in cases if c[4] == 0)
            self.assertEqual(n_pos, 34)
            self.assertEqual(n_atk, 15)

            manifest = []
            for idx, (label, eb, bb, cb, exp) in enumerate(cases):
                ep = os.path.join(d, f"c{idx}_e.bin")
                bp = os.path.join(d, f"c{idx}_b.bin")
                cp = os.path.join(d, f"c{idx}_c.bin")
                with open(ep, "wb") as f:
                    f.write(eb)
                with open(bp, "wb") as f:
                    f.write(bb)
                with open(cp, "wb") as f:
                    f.write(cb)
                manifest.append((label, ep, len(eb), bp, len(bb), cp, len(cb), exp))

            def stage10_c_body(fn_call):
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
                    f'    fprintf(stderr, "stage10_native: {n_pos}/{n_pos} raw ELF64 + self-check + '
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
            cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            if IS_LINUX_X86 and cc:
                sym = syms["x86_64"]
                c_src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
uint64_t {sym}(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
int main(void) {{
{stage10_c_body(sym)}
    puts("verifier_stage10_x86: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s10.c")
                exe_p = os.path.join(d, "run_s10")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run([cc, "-O1", "-o", exe_p, c_p, objs["x86_64"]], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage10_x86: OK")
                if r.stderr.strip():
                    print(r.stderr.strip(), file=sys.stderr)

            if IS_MAC_ARM and shutil.which("clang"):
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
                bin_p = os.path.join(d, "s10_arm64.bin")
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
typedef uint64_t (*s10_fn_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t, const uint8_t *, uint64_t);
{read_helper}
static s10_fn_t load_jit(const char *path, size_t n, size_t entry_off) {{
    uint8_t *tmp = read_all(path, n);
    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);
    if (p == MAP_FAILED) exit(2);
    pthread_jit_write_protect_np(0);
    memcpy(p, tmp, n);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
    free(tmp);
    return (s10_fn_t)((uint8_t *)p + entry_off);
}}
int main(void) {{
    s10_fn_t fn_s10 = load_jit("{bin_p}", {len(buf)}, {eoff});
{stage10_c_body("fn_s10")}
    puts("verifier_stage10_arm64: OK");
    return 0;
}}
"""
                c_p = os.path.join(d, "run_s10_arm64.c")
                exe_p = os.path.join(d, "run_s10_arm64")
                with open(c_p, "w", encoding="utf-8") as f:
                    f.write(c_src)
                subprocess.run(["clang", "-O1", "-o", exe_p, c_p], check=True, capture_output=True, text=True)
                r = subprocess.run([exe_p], check=True, capture_output=True, text=True)
                self.assertEqual(r.stdout.strip(), "verifier_stage10_arm64: OK")
                if r.stderr.strip():
                    print(r.stderr.strip(), file=sys.stderr)


if __name__ == "__main__":
    unittest.main()
