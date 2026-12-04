#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 14 (`examples/verifier/verifier_stage14.ode`).

Verifies the unified dual-ISA (AArch64 + x86-64) whole-module multi-function
ELF64 `.o` call-graph, looping-CFG, and termination verifier in 100% pure
portable High-Level Ode (`v_verify_mod_elf64_dual`):
  1. Packs and dual-verifies (`odeverify` + `ode-verify2` = `shown`) on BOTH
     x86-64 and AArch64 with identical nameless contract ID
     `EXPECTED_STAGE14_CONTRACT` and 100% `.text` coverage (0 hooks, 0 undefs,
     `needs none`).
  2. Executes Stage 14 natively on real silicon (x86-64 Linux ELF or Apple
     Silicon AArch64 `MAP_JIT`):
       - 9 real compiled multi-function Ode ELF64 `.o` positive tests across
         BOTH AArch64 and x86-64 (including non-trivial Farkas place-register
         equality join proving `c0` & `c1` implications):
           * `add2 -> caller_add5` (two sequential calls on both ISAs)
           * `add2 -> loop_add2` (function call inside a looping CFG with
             single-measure termination on both ISAs, plus non-trivial
             Farkas place-register equality variant on AArch64)
           * `add_pair(x, y) -> caller_pair` (2-arg call with preserved
             registers surviving across the call on both ISAs)
           * `add2 -> add3 -> loop_add3` (3-function nested call chain inside
             a loop on AArch64)
           * `add2 + add7 -> loop_two_callees` (3-function module calling TWO
             distinct callees inside a loop on x86-64)
       - 49 adversarial mutation tests targeting EVERY Stage-14 soundness
         boundary (all 49 must return 0), including every Audit-29 & 29B gate:
           * strict ELF section allowlist & coverage: omitted `STT_FUNC`
             symbol (C1a), non-NOP code byte hidden in `.text` alignment gap
             on both ISAs (C1b), allocatable `.ctors` section, extra read-only
             executable section, `SHT_INIT_ARRAY` hook, `SHT_DYNSYM` section,
             non-zero reserved symbol 0 (`STN_UNDEF`), section beyond EOF,
             stray `.rela.text` entry in padding outside all functions,
             `STB_WEAK` & `STB_GLOBAL` preemptible internal callees, local
             final export, interior NUL in symbol name, System V callee-saved
             `RBX` clobber on x86-64 export, `.text` `sh_addralign < 4` /
             non-power-of-two `6` & disallowed `sh_flags` bit,
           * coherent end-to-end frame/ABI isolation: coherent AArch64 `BL`
             without saved LR (`mov x0, x0`) and coherent x86-64 `CALL` with
             misaligned `sp_delta == 16`,
           * non-trivial place-register Farkas asymmetric corruption (`c0`-only
             and `c1`-only) and coherent termination failures (constant measure
             `m = n` failing decrease; negative measure `m = -1 - i` failing
             nonnegativity),
           * cyclic call, forged `.rela.text` target, missing/duplicate/bad
             addend `.rela.text`, overlapping ranges, duplicate `sym_idx`,
             clobbered register read, clobber-mask subset/self violations,
             missing call arg, `LDR_LR` wrong slot, `RET` teardown, bad
             `CallCert` pre/ret proofs, loop frame mismatch, raw `.text` &
             `.symtab` & W^X tampers.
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
import ode_canon
import ode_unified
import odec
from test_verifier_stage9 import (
    DEAD,
    _build_farkas_cert,
    _enc_row95,
    _r_add,
    _r_const,
    _r_neg,
    _r_sub,
    _r_var,
)
from test_verifier_stage11 import _r_rng
from test_verifier_stage13 import (
    _append_aligned,
    _build_subst_item,
    _jcc_guard_rows,
    _r_ge,
    _r_le,
    _run_native_cases,
)

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARM_MACHINE = platform.machine() in ("arm64", "aarch64")
IS_MAC_ARM = platform.system() == "Darwin" and ARM_MACHINE

EXPECTED_STAGE14_CONTRACT = "yuohphaday7zmjvfk6mzgfowobfvuzixqk5n2axd7hesnyhbh6nq"

X86_HW_TO_R16 = {
    0: 0, 7: 1, 6: 2, 2: 3, 1: 4, 8: 5, 9: 6, 10: 7,
    11: 8, 3: 9, 5: 10, 12: 11, 13: 12, 14: 13, 15: 14,
}


def _pack_stage14_arch(args):
    src_path, arch, obj, prf = args
    cache_dir = os.environ.get("ODE_STAGE14_PREBUILT_DIR")
    if cache_dir:
        tag = "x86_64" if arch == "x86_64" else "arm64"
        co = os.path.join(cache_dir, f"s14_{tag}.o")
        cp = os.path.join(cache_dir, f"s14_{tag}.proof")
        cd = os.path.join(cache_dir, f"s14_{tag}.src.b3")
        with open(src_path, "rb") as sf:
            src_b3 = ode_canon.blake3_b32(sf.read())
        if os.path.isfile(co) and os.path.isfile(cp) and os.path.isfile(cd):
            with open(cd, "r", encoding="utf-8") as df:
                cached_b3 = df.read().strip()
            if cached_b3 == src_b3:
                shutil.copy2(co, obj)
                shutil.copy2(cp, prf)
                res = ode_audit.audit_binary(
                    obj, proof_path=prf, expect_contract=EXPECTED_STAGE14_CONTRACT, verifier="both",
                )
                return arch, obj, res

    tool = os.path.join(LANG, "ode_tool.py")
    cmd = [
        sys.executable, tool, "pack", src_path,
        "--fn", "v_verify_mod_elf64_dual",
        "--target", arch, "--c-abi",
        "--verifier", "both",
        "--store", VER, "--store", TASKS, "--store", os.path.join(ROOT, "std"),
        "--out", obj, "--proof", prf,
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(f"Stage 14 pack failed on {arch} (rc={r.returncode}):\n{r.stdout}\n{r.stderr}")
    res = ode_audit.audit_binary(
        obj, proof_path=prf, expect_contract=EXPECTED_STAGE14_CONTRACT, verifier="both",
    )
    return arch, obj, res


# ---------------------------------------------------------------------------
# Multi-function ELF64 compiler helper (uses Ode's own compiler + ELF merger)
# ---------------------------------------------------------------------------

def _compile_multi_elf(src, fn_order, entry_fn, arch, tmpdir):
    sp = os.path.join(tmpdir, f"mod_{entry_fn}_{arch}.ode")
    with open(sp, "w", encoding="utf-8") as f:
        f.write(src)
    parsed = ode_unified.parse_unified(src, sp, c_abi_fn=entry_fn)
    unit_elfs = []
    rename = {}
    for i, name in enumerate(fn_order):
        inf = odec.compile_info(sp, name, target=arch, parsed=parsed)
        unit_elfs.append(inf["elf"])
        rename[name] = f"h{i}" if i < len(fn_order) - 1 else "top"
    m_arch = "arm64" if arch == "arm64" else "x86-64"
    elf_bytes = ode_audit.merge_elf_objects(unit_elfs, m_arch, rename, "top")
    return elf_bytes, [rename[n] for n in fn_order]


# ---------------------------------------------------------------------------
# Stage 14 Dual-ISA Decoders (AArch64 16-reg + SP/LR/BL, x86-64 16-reg + SP/CALL)
# ---------------------------------------------------------------------------

def _decode_arm64_fn_s14(code, fn_off, rela_map, sym_to_fi):
    """Decode an AArch64 function body into Stage-14 (op, a, b, imm) records (2 per word)."""
    assert len(code) % 4 == 0
    n_words = len(code) // 4
    insns = []
    n_calls = 0
    cond_map = {3: 0, 2: 1, 9: 2, 8: 3, 0: 4, 1: 5}
    for wi in range(n_words):
        w = struct.unpack_from("<I", code, wi * 4)[0]
        if w == 0x94000000:  # BL rel26 with reloc
            r_off = fn_off + wi * 4
            assert r_off in rela_map, f"missing arm64 rela at {r_off}"
            sym_idx, r_type, r_add = rela_map[r_off]
            assert r_type == 283 and r_add == 0
            insns.append((13, 0, 0, 0))
            insns.append((18, 0, 0, sym_to_fi[sym_idx]))
            n_calls += 1
        elif w == 0xD503201F:  # NOP
            insns.extend([(13, 0, 0, 0), (13, 0, 0, 0)])
        elif w == 0xD65F03C0:  # RET
            insns.extend([(13, 0, 0, 0), (12, 0, 0, 0)])
        elif (w >> 26) == 5:  # B rel26
            imm26 = w & 0x3FFFFFF
            if imm26 >= 0x2000000:
                imm26 -= 0x4000000
            insns.extend([(13, 0, 0, 0), (11, 0, 0, 2 * (wi + imm26))])
        elif (w >> 24) == 84 and ((w >> 4) & 1) == 0:  # B.cond
            imm19 = (w >> 5) & 0x7FFFF
            if imm19 >= 0x40000:
                imm19 -= 0x80000
            insns.extend([(13, 0, 0, 0), (10, cond_map[w & 15], 0, 2 * (wi + imm19))])
        elif (w >> 21) == 1684:  # MOVZ Xd, #imm16
            insns.extend([(13, 0, 0, 0), (1, w & 31, 0, (w >> 5) & 0xFFFF)])
        elif (w >> 21) == 1360 and ((w >> 5) & 0x7FF) == 31:  # MOV Xd, Xm
            insns.extend([(13, 0, 0, 0), (2, w & 31, (w >> 16) & 31, 0)])
        elif (w >> 21) == 1112 and ((w >> 10) & 63) == 0:  # ADD Xd, Xn, Xm
            rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
            if rd == rm and rd != rn:
                insns.extend([(2, rd, rm, 0), (3, rd, rn, 0)])
            else:
                insns.extend([(2, rd, rn, 0), (3, rd, rm, 0)])
        elif (w >> 22) == 580:  # ADD Xd/SP, Xn/SP, #imm12
            if (w & 0x3FF) == 0x3FF:
                insns.extend([(13, 0, 0, 0), (15, 0, 0, (w >> 10) & 0xFFF)])
            else:
                insns.extend([(2, w & 31, (w >> 5) & 31, 0), (4, w & 31, 0, (w >> 10) & 0xFFF)])
        elif (w >> 21) == 1624 and ((w >> 10) & 63) == 0:  # SUB Xd, Xn, Xm
            rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
            insns.extend([(2, rd, rn, 0), (5, rd, rm, 0)])
        elif (w >> 22) == 836:  # SUB Xd/SP, Xn/SP, #imm12
            if (w & 0x3FF) == 0x3FF:
                insns.extend([(13, 0, 0, 0), (14, 0, 0, (w >> 10) & 0xFFF)])
            else:
                insns.extend([(2, w & 31, (w >> 5) & 31, 0), (6, w & 31, 0, (w >> 10) & 0xFFF)])
        elif (w >> 21) == 1880 and ((w >> 10) & 63) == 0 and (w & 31) == 31:  # CMP Xn, Xm
            insns.extend([(13, 0, 0, 0), (8, (w >> 5) & 31, (w >> 16) & 31, 0)])
        elif (w >> 22) == 964 and (w & 31) == 31:  # CMP Xn, #imm12
            insns.extend([(13, 0, 0, 0), (9, (w >> 5) & 31, 0, (w >> 10) & 0xFFF)])
        elif (w >> 22) == 996 and (w & 0x3FF) == 0x3FE:  # STR x30, [sp, #off]
            insns.extend([(13, 0, 0, 0), (16, 0, 0, ((w >> 10) & 0xFFF) * 8)])
        elif (w >> 22) == 997 and (w & 0x3FF) == 0x3FE:  # LDR x30, [sp, #off]
            insns.extend([(13, 0, 0, 0), (17, 0, 0, ((w >> 10) & 0xFFF) * 8)])
        else:
            raise AssertionError(f"arm64 word 0x{w:08x} not handled at wi={wi}")
    return insns, n_calls


def _decode_x86_fn_s14(code, fn_off, rela_map, sym_to_fi):
    """Decode an x86-64 function body into Stage-14 (op, a, b, imm) records."""
    n = len(code)
    pc = 0
    offs = []
    lens = []
    while pc < n:
        b0 = code[pc]
        if b0 in (0xC3, 0x90):
            l = 1
        elif b0 in (0xEB, 0x72, 0x73, 0x76, 0x77, 0x74, 0x75):
            l = 2
        elif b0 in (0xE8, 0xE9):
            l = 5
        elif b0 == 0x0F:
            l = 6
        elif b0 in (0x48, 0x49, 0x4C, 0x4D):
            b1 = code[pc + 1]
            if b1 in (0x89, 0x01, 0x29, 0x39):
                l = 3
            elif b1 == 0x83:
                l = 4
            elif b1 in (0xC7, 0x81):
                l = 7
            else:
                raise AssertionError(f"x86 rex op {b0:02x} {b1:02x} not handled at pc={pc}")
        else:
            raise AssertionError(f"x86 byte {b0:02x} not handled at pc={pc}")
        offs.append(pc)
        lens.append(l)
        pc += l
    off_to_idx = {o: i for i, o in enumerate(offs)}

    jcc8_map = {0x72: 0, 0x73: 1, 0x76: 2, 0x77: 3, 0x74: 4, 0x75: 5}
    jcc32_map = {0x82: 0, 0x83: 1, 0x86: 2, 0x87: 3, 0x84: 4, 0x85: 5}
    rr_map = {0x89: 2, 0x01: 3, 0x29: 5, 0x39: 8}
    ri_map = {0: 4, 5: 6, 7: 9}

    insns = []
    n_calls = 0
    for o, l in zip(offs, lens):
        b0 = code[o]
        if l == 1:
            insns.append((12, 0, 0, 0) if b0 == 0xC3 else (13, 0, 0, 0))
        elif l == 2:
            r8 = code[o + 1]
            tgt = o + 2 + (r8 if r8 < 128 else r8 - 256)
            ti = off_to_idx[tgt]
            insns.append((11, 0, 0, ti) if b0 == 0xEB else (10, jcc8_map[b0], 0, ti))
        elif l == 3:
            b1, b2 = code[o + 1], code[o + 2]
            dst = X86_HW_TO_R16[((b0 & 1) << 3) + (b2 & 7)]
            src = X86_HW_TO_R16[(((b0 >> 2) & 1) << 3) + ((b2 >> 3) & 7)]
            insns.append((rr_map[b1], dst, src, 0))
        elif l == 4:
            b2, imm8 = code[o + 2], code[o + 3]
            if b0 == 0x48 and b2 == 0xEC:
                insns.append((14, 0, 0, imm8))
            elif b0 == 0x48 and b2 == 0xC4:
                insns.append((15, 0, 0, imm8))
            else:
                dst = X86_HW_TO_R16[((b0 & 1) << 3) + (b2 & 7)]
                insns.append((ri_map[(b2 >> 3) & 7], dst, 0, imm8))
        elif l == 5:
            if b0 == 0xE8:
                r_off = fn_off + o + 1
                assert r_off in rela_map, f"missing x86 rela at {r_off}"
                sym_idx, r_type, r_add = rela_map[r_off]
                assert r_type == 4 and r_add == -4
                insns.append((18, 0, 0, sym_to_fi[sym_idx]))
                n_calls += 1
            else:
                rel32 = struct.unpack_from("<i", code, o + 1)[0]
                insns.append((11, 0, 0, off_to_idx[o + 5 + rel32]))
        elif l == 6:
            b1 = code[o + 1]
            rel32 = struct.unpack_from("<i", code, o + 2)[0]
            insns.append((10, jcc32_map[b1], 0, off_to_idx[o + 6 + rel32]))
        elif l == 7:
            b1, b2 = code[o + 1], code[o + 2]
            imm32 = struct.unpack_from("<I", code, o + 3)[0]
            dst = X86_HW_TO_R16[((b0 & 1) << 3) + (b2 & 7)]
            if b1 == 0xC7:
                insns.append((1, dst, 0, imm32))
            else:
                insns.append((ri_map[(b2 >> 3) & 7], dst, 0, imm32))
    return insns, n_calls


# ---------------------------------------------------------------------------
# Stage 14 Whole-Module Symbolic Executor & Certificate Builder (16 regs)
# ---------------------------------------------------------------------------

def _build_farkas_dummy():
    """Syntactically valid 0-weight Farkas cert (cannot close a non-trivial goal)."""
    return struct.pack("<II", 0, 0)


def _build_place16_cert(
    si_regs, si_facts, hi_regs, hi_facts, hi_meas_vec, hi_rv,
    n_vars, subst_vecs, is_back, certs_buf,
    force_dummy_dec=False, force_dummy_ge0=False,
):
    subst_bytes = bytearray()
    for k in range(1, n_vars + 1):
        subst_bytes.extend(_enc_row95(subst_vecs[k]))
    subst_off = _append_aligned(certs_buf, subst_bytes)

    items = []
    for r in range(16):
        if ((hi_rv >> r) & 1) == 0:
            items.append((0, 0, 0, 0))
            continue
        sub_off, out_off, out_vec, _ = _build_subst_item(hi_regs[r], subst_vecs, n_vars, certs_buf)
        if out_vec == si_regs[r]:
            items.append((sub_off, 0, out_off, 0))
        else:
            # Stage 8 oblig95_ok codes: 22 = LT (contradict out_vec - si_reg - 1 >= 0),
            # 25 = GT (contradict si_reg - out_vec - 1 >= 0).
            g_lt = _r_sub(out_vec, si_regs[r]); g_lt[0] -= 1
            g_gt = _r_sub(si_regs[r], out_vec); g_gt[0] -= 1
            c0 = _append_aligned(certs_buf, _build_farkas_cert(si_facts, g_lt))
            c1 = _append_aligned(certs_buf, _build_farkas_cert(si_facts, g_gt))
            items.append((sub_off, c0, out_off, c1))

    for f_vec in hi_facts:
        sub_off, out_off, out_vec, _ = _build_subst_item(f_vec, subst_vecs, n_vars, certs_buf)
        goal = _r_neg(out_vec); goal[0] -= 1
        c_off = _append_aligned(certs_buf, _build_farkas_cert(si_facts, goal))
        items.append((sub_off, c_off, out_off, 0))

    ge0_c = dec_c = 0
    if is_back:
        assert hi_meas_vec is not None
        sub_off, out_off, sub_m, _ = _build_subst_item(hi_meas_vec, subst_vecs, n_vars, certs_buf)
        g_ge0 = _r_neg(sub_m); g_ge0[0] -= 1
        ge0_c = _append_aligned(
            certs_buf,
            _build_farkas_dummy() if force_dummy_ge0 else _build_farkas_cert(si_facts, g_ge0),
        )
        g_dec = _r_sub(sub_m, hi_meas_vec)
        dec_c = _append_aligned(
            certs_buf,
            _build_farkas_dummy() if force_dummy_dec else _build_farkas_cert(si_facts, g_dec),
        )
        items.append((sub_off, 0, out_off, 0))

    items_bytes = bytearray()
    for it in items:
        items_bytes.extend(struct.pack("<4I", *it))
    items_off = _append_aligned(certs_buf, items_bytes)
    place_off = _append_aligned(
        certs_buf,
        struct.pack("<8I", n_vars, len(hi_facts), 1 if is_back else 0, ge0_c, dec_c, subst_off, items_off, 0),
    )
    return place_off


def _build_call16_cert(si_regs, si_facts, callee_spec, is_x86, certs_buf):
    """Build Stage-14 `CallCert` (24 B) + subst table + ret subst + pre items."""
    cn_args = callee_spec["n_args"]
    c_nvars = cn_args + is_x86
    subst_vecs = {}
    subst_bytes = bytearray()
    if is_x86 == 0:
        for k in range(1, cn_args + 1):
            subst_vecs[k] = list(si_regs[k - 1])
            subst_bytes.extend(_enc_row95(subst_vecs[k]))
    else:
        subst_vecs[1] = _r_var(1)
        subst_bytes.extend(_enc_row95(subst_vecs[1]))
        for k in range(2, cn_args + 2):
            subst_vecs[k] = list(si_regs[k - 1])
            subst_bytes.extend(_enc_row95(subst_vecs[k]))
    subst_off = _append_aligned(certs_buf, subst_bytes)

    ret_sub_off, ret_out_off, ret_vec, _ = _build_subst_item(
        callee_spec["want_row"], subst_vecs, c_nvars, certs_buf,
    )
    pre_items_list = []
    pre_meta = []
    for p_vec in callee_spec["pre_facts"]:
        psub_off, pout_off, pout_vec, _ = _build_subst_item(p_vec, subst_vecs, c_nvars, certs_buf)
        goal = _r_neg(pout_vec); goal[0] -= 1
        c_off = _append_aligned(certs_buf, _build_farkas_cert(si_facts, goal))
        pre_items_list.append((psub_off, pout_off, c_off))
        pre_meta.append((psub_off, pout_off, c_off))

    pre_items_bytes = bytearray()
    for it in pre_items_list:
        pre_items_bytes.extend(struct.pack("<3I", *it))
    pre_items_off = _append_aligned(certs_buf, pre_items_bytes) if pre_items_bytes else 0

    co = _append_aligned(
        certs_buf,
        struct.pack("<6I", c_nvars, subst_off, ret_sub_off, ret_out_off, pre_items_off, 0),
    )
    return co, ret_vec, {
        "co": co,
        "subst_off": subst_off,
        "ret_sub_off": ret_sub_off,
        "ret_out_off": ret_out_off,
        "pre_items_off": pre_items_off,
        "pre_meta": pre_meta,
    }


def _build_fn_prog_states(insns, fn_spec, all_specs, is_x86, certs_buf):
    """Build Stage-14 (prog_bytes, states_bytes, meta) for one function in the module."""
    n_args = fn_spec["n_args"]
    pre_facts = fn_spec["pre_facts"]
    want_row = fn_spec["want_row"]
    places = fn_spec.get("places") or {}
    clobber_mask = fn_spec["clobber_mask"]

    row_pool = []
    def alloc_rows(rows):
        idx = len(row_pool)
        for r in rows:
            row_pool.append(list(r))
        return idx

    alloc_rows([[0] * 32])  # row 0 = zero row (at rows_off)

    nodes = []
    def new_node(pc, regs, facts, flag_valid, flag_row, kind, frame_id, rv, fm, meas_row=0, reg_row=None, fact_row=None):
        si = len(nodes)
        nd = {
            "si": si, "pc": pc, "n_facts": len(facts),
            "reg_row": alloc_rows(regs) if reg_row is None else reg_row,
            "flag_row": flag_row,
            "fact_row": (alloc_rows(facts) if facts else 0) if fact_row is None else fact_row,
            "flag_valid": flag_valid,
            "succ0": DEAD, "succ1": DEAD, "cert0": 0, "cert1": 0,
            "kind": kind, "place_off": 0, "meas_row": meas_row,
            "frame_id": frame_id, "rv": rv, "fm": fm,
            "regs": [list(r) for r in regs], "facts": [list(f) for f in facts],
            "call_meta": None,
        }
        nodes.append(nd)
        return si

    init_regs = [_r_var(k + 1) for k in range(16)]
    init_rv = ((1 << n_args) - 1) if is_x86 == 0 else (((1 << n_args) - 1) << 1)
    entry_si = new_node(0, init_regs, pre_facts, 0, 0, 0, 0, init_rv, 0)

    place_header_si = {}
    work = []

    def emit_arrival(pc, regs, facts, frame_id, rv, fm, reg_row=None, fact_row=None):
        pl = places[pc]
        hi = place_header_si.get(pc)
        is_back = hi is not None
        arr_si = new_node(pc, regs, facts, 0, 0, 1, frame_id, rv, fm, reg_row=reg_row, fact_row=fact_row)
        if not is_back:
            meas_row = alloc_rows([pl["measure"]]) if pl.get("measure") is not None else 0
            hi = new_node(
                pc, pl["regs"], pl["facts"], 0, 0, 0, -1,
                pl["rv"], pl["fm"], meas_row=meas_row,
            )
            nodes[hi]["frame_id"] = hi
            place_header_si[pc] = hi
            work.append(hi)
        subst_vecs = pl["subst_fn"](regs, facts, is_back)
        po = _build_place16_cert(
            regs, facts, pl["regs"], pl["facts"], pl.get("measure"), pl["rv"],
            pl["n_vars"], subst_vecs, is_back, certs_buf,
            force_dummy_dec=pl.get("force_dummy_dec", False),
            force_dummy_ge0=pl.get("force_dummy_ge0", False),
        )
        nodes[arr_si]["succ0"] = hi
        nodes[arr_si]["place_off"] = po
        return arr_si

    def step_to(next_pc, regs, facts, flag_valid, flag_row, frame_id, rv, fm, reg_row=None, fact_row=None):
        if next_pc in places:
            return emit_arrival(next_pc, regs, facts, frame_id, rv, fm, reg_row=reg_row, fact_row=fact_row)
        si = new_node(next_pc, regs, facts, flag_valid, flag_row, 0, frame_id, rv, fm, reg_row=reg_row, fact_row=fact_row)
        work.append(si)
        return si

    work.append(entry_si)
    while work:
        si = work.pop(0)
        nd = nodes[si]
        pc = nd["pc"]
        op, a, b, imm = insns[pc]
        regs = [list(r) for r in nd["regs"]]
        facts = [list(f) for f in nd["facts"]]
        fv, fr, fid, rv, fm = nd["flag_valid"], nd["flag_row"], nd["frame_id"], nd["rv"], nd["fm"]
        rr, frow = nd["reg_row"], nd["fact_row"]

        if op == 13:  # NOP
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, reg_row=rr, fact_row=frow)
        elif op in (1, 2):  # MOV_RI / MOV_RR
            nregs = [list(r) for r in regs]
            nregs[a] = _r_const(imm) if op == 1 else list(regs[b])
            nrv = rv | (1 << a)
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, nrv, fm, fact_row=frow)
        elif op in (3, 4, 5, 6):  # ADD/SUB RR/RI
            nregs = [list(r) for r in regs]
            if op == 3:
                out_v = _r_add(regs[a], regs[b])
            elif op == 4:
                out_v = _r_add(regs[a], _r_const(imm))
            elif op == 5:
                out_v = _r_sub(regs[a], regs[b])
            else:
                out_v = _r_sub(regs[a], _r_const(imm))
            nregs[a] = out_v
            g_lo = _r_neg(out_v); g_lo[0] -= 1
            g_hi = list(out_v); g_hi[0] -= (1 << 64)
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, nregs, facts, nfv, nfr, fid, rv, fm, fact_row=frow)
        elif op in (8, 9):  # CMP RR/RI
            fa = list(regs[a])
            fb = list(regs[b]) if op == 8 else _r_const(imm)
            nfr = alloc_rows([fa, fb])
            nd["succ0"] = step_to(pc + 1, regs, facts, 1, nfr, fid, rv, fm, reg_row=rr, fact_row=frow)
        elif op == 10:  # JCC
            fa = row_pool[fr]
            fb = row_pool[fr + 1]
            # side 0 = taken (imm), side 1 = fall-through (pc + 1)
            for side, tgt_pc, s_key, c_key in ((0, imm, "succ0", "cert0"), (1, pc + 1, "succ1", "cert1")):
                g_rows, _ = _jcc_guard_rows(a, fa, fb, side)
                nf = facts + g_rows
                nd[s_key] = step_to(tgt_pc, regs, nf, fv, fr, fid, rv, fm, reg_row=rr)
                nd[c_key] = 0
        elif op == 11:  # JMP
            nd["succ0"] = step_to(imm, regs, facts, fv, fr, fid, rv, fm, reg_row=rr, fact_row=frow)
        elif op == 12:  # RET
            g_lo = _r_sub(regs[0], want_row); g_lo[0] -= 1
            g_hi = _r_sub(want_row, regs[0]); g_hi[0] -= 1
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
        elif op == 14:  # SUB_SP imm
            nfm = imm << 16
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, nfm, reg_row=rr, fact_row=frow)
        elif op == 15:  # ADD_SP imm
            nfm = 0
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, nfm, reg_row=rr, fact_row=frow)
        elif op == 16:  # STR_LR off (arm64)
            sp_d = fm >> 16
            nfm = (sp_d << 16) | (imm << 4) | 1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, nfm, reg_row=rr, fact_row=frow)
        elif op == 17:  # LDR_LR off (arm64)
            sp_d = fm >> 16
            nfm = (sp_d << 16) | (imm << 4) | 1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, nfm, reg_row=rr, fact_row=frow)
        elif op == 18:  # CALL callee_idx
            cspec = all_specs[imm]
            c_cm = cspec["clobber_mask"]
            co, ret_vec, cmeta = _build_call16_cert(regs, facts, cspec, is_x86, certs_buf)
            nd["place_off"] = co
            nd["call_meta"] = cmeta
            nregs = [list(r) for r in regs]
            nregs[0] = ret_vec
            nrv = (rv & ~c_cm) | 1
            if is_x86 == 0:
                sp_d = fm >> 16
                slot = (fm >> 4) & 0xFFF
                nfm = (sp_d << 16) | (slot << 4) | 2
            else:
                nfm = fm
            nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, nrv, nfm, fact_row=frow)
        else:
            raise AssertionError(f"op {op} not handled")

    # Encode prog bytes
    n_insns = len(insns)
    n_states = len(nodes)
    want_off = 32 + n_insns * 16
    pre_off = want_off + 512
    rows_off = n_states * 64

    prog = bytearray()
    prog.extend(struct.pack("<8I", n_insns, n_args, len(pre_facts), n_states, want_off, pre_off, rows_off, 0))
    for op, a, b, imm in insns:
        prog.extend(struct.pack("<4I", op, a, b, imm))
    prog.extend(_enc_row95(want_row))
    for pf in pre_facts:
        prog.extend(_enc_row95(pf))

    # Encode states bytes
    states = bytearray()
    for nd in nodes:
        states.extend(struct.pack(
            "<16I",
            nd["pc"], nd["n_facts"], nd["reg_row"], nd["flag_row"],
            nd["fact_row"], nd["flag_valid"], nd["succ0"], nd["succ1"],
            nd["cert0"], nd["cert1"], nd["kind"], nd["place_off"],
            nd["meas_row"], nd["frame_id"], nd["rv"], nd["fm"],
        ))
    for r in row_pool:
        states.extend(_enc_row95(r))

    return bytes(prog), bytes(states), {
        "nodes": nodes, "insns": insns, "rows_off": rows_off,
        "want_off": want_off, "pre_off": pre_off, "clobber_mask": clobber_mask,
    }


def build_stage14_module_bundle(elf_bytes, fn_specs, is_x86):
    """Build complete Stage-14 `(elf_bytes, bundle_bytes, certs_bytes, meta)` for a module."""
    p = ode_audit.parse_elf64(elf_bytes)
    text_sec = p["by_name"][".text"][0]
    symtab_sec = p["by_name"][".symtab"][0]
    rela_secs = p["by_name"].get(".rela.text") or []
    rela_sh_idx = rela_secs[0]["idx"] if rela_secs else 0

    sym_by_name = {}
    for i, s in enumerate(p["symbols"]):
        if s["name"]:
            sym_by_name[s["name"]] = (i, s)

    rela_map = {}
    if rela_secs:
        rsec = rela_secs[0]
        rb = elf_bytes[rsec["offset"]:rsec["offset"] + rsec["size"]]
        for off in range(0, len(rb), 24):
            ro, ri, ra = struct.unpack_from("<QQq", rb, off)
            rela_map[ro] = (ri >> 32, ri & 0xFFFFFFFF, ra)

    sym_to_fi = {}
    fn_elf_info = []
    for fi, fsp in enumerate(fn_specs):
        sym_idx, srec = sym_by_name[fsp["sym_name"]]
        sym_to_fi[sym_idx] = fi
        fn_elf_info.append((sym_idx, srec["value"], srec["size"], fsp["sym_name"].encode("ascii")))

    certs_buf = bytearray(16)  # keep offset 0 unused
    n_fns = len(fn_specs)
    tbl_off = 32
    bundle = bytearray(32 + n_fns * 64)
    struct.pack_into("<8I", bundle, 0, n_fns, text_sec["idx"], symtab_sec["idx"], rela_sh_idx, tbl_off, 0, 0, 0)

    fn_metas = []
    for fi, fsp in enumerate(fn_specs):
        sym_idx, fn_off, fn_sz, name_bytes = fn_elf_info[fi]
        code = elf_bytes[text_sec["offset"] + fn_off:text_sec["offset"] + fn_off + fn_sz]
        if is_x86 == 0:
            insns, n_calls = _decode_arm64_fn_s14(code, fn_off, rela_map, sym_to_fi)
        else:
            insns, n_calls = _decode_x86_fn_s14(code, fn_off, rela_map, sym_to_fi)

        prog_b, states_b, fmeta = _build_fn_prog_states(insns, fsp, fn_specs, is_x86, certs_buf)
        sn_off = _append_aligned(bundle, name_bytes)
        p_off = _append_aligned(bundle, prog_b)
        s_off = _append_aligned(bundle, states_b)

        d_off = tbl_off + fi * 64
        struct.pack_into(
            "<16I", bundle, d_off,
            sym_idx, sn_off, len(name_bytes), fn_off, fn_sz,
            p_off, len(prog_b), s_off, len(states_b),
            fsp["n_args"], 0, fsp["clobber_mask"], n_calls,
            0, 0, 0,
        )
        fmeta.update({
            "fi": fi, "d_off": d_off, "sym_idx": sym_idx, "fn_off": fn_off, "fn_sz": fn_sz,
            "p_off": p_off, "p_len": len(prog_b), "s_off": s_off, "s_len": len(states_b),
            "n_calls": n_calls,
        })
        fn_metas.append(fmeta)

    meta = {
        "tbl_off": tbl_off, "text_sec": text_sec, "symtab_sec": symtab_sec,
        "rela_sec": rela_secs[0] if rela_secs else None, "fns": fn_metas,
    }
    return elf_bytes, bytes(bundle), bytes(certs_buf), meta


# ---------------------------------------------------------------------------
# Clobber-mask helpers
# ---------------------------------------------------------------------------

def _m(*regs):
    v = 0
    for r in regs:
        v |= 1 << r
    return v


# ---------------------------------------------------------------------------
# Main Test Suite
# ---------------------------------------------------------------------------

class TestVerifierStage14(unittest.TestCase):
    def test_stage14_dual_isa_whole_module_calls_loops_and_attacks(self):
        src = os.path.join(VER, "verifier_stage14.ode")
        with tempfile.TemporaryDirectory(prefix="ode_stage14_") as d:
            jobs = [
                (src, arch, os.path.join(d, f"s14_{arch}.o"), os.path.join(d, f"s14_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            objs, syms, covs = {}, {}, {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                for arch, obj, res in pool.map(_pack_stage14_arch, jobs):
                    self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                    self.assertEqual(res["contract_b32"], EXPECTED_STAGE14_CONTRACT)
                    self.assertEqual(res["coverage"]["hooks"], 0)
                    self.assertEqual(res["coverage"]["undef_symbols"], 0)
                    self.assertEqual(res["coverage"]["extra_exec_sections"], 0)
                    objs[arch] = obj
                    syms[arch] = res["symbol"]
                    covs[arch] = res["coverage"]

            self.assertEqual(syms["x86_64"], syms["arm64"])
            print(
                f"stage14_pack: x86_64={covs['x86_64']['functions']} fns / {covs['x86_64']['instructions']} insns "
                f"({covs['x86_64']['code_bytes']} B), "
                f"arm64={covs['arm64']['functions']} fns / {covs['arm64']['instructions']} insns "
                f"({covs['arm64']['code_bytes']} B), contract={EXPECTED_STAGE14_CONTRACT}",
                file=sys.stderr,
            )

            cases = []  # (label, elf_bytes, bundle_bytes, certs_bytes, expected_ret)

            # ---- 1. Real 2-function module (2 sequential calls): add2 -> caller_add5 (BOTH ISAs) ----
            src_add5 = """\
fn helper_add2(x: number) -> u64
    requires x <= 1000
    returns x + 2
    trace depends on x
{
    var r: u64 := x
    r := r + 2
    return r
}

fn caller_add5(a: number) -> u64
    requires a <= 500
    returns a + 5
    trace depends on a
{
    let t: u64 := helper_add2(a)
    let u: u64 := helper_add2(t)
    return u + 1
}
"""
            # AArch64: h0 writes x8, x0 (r8, r0); top writes x0, x8, x9
            eb_a5, names_a5 = _compile_multi_elf(src_add5, ["helper_add2", "caller_add5"], "caller_add5", "arm64", d)
            mod_a5 = build_stage14_module_bundle(eb_a5, [
                {
                    "sym_name": names_a5[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 1000), "want_row": _r_add(_r_var(1), _r_const(2)),
                },
                {
                    "sym_name": names_a5[1], "n_args": 1, "clobber_mask": _m(0, 8, 9),
                    "pre_facts": _r_rng(1, 0, 500), "want_row": _r_add(_r_var(1), _r_const(5)),
                },
            ], is_x86=0)
            cases.append(("pos_arm64_2fn_caller_add5", mod_a5[0], mod_a5[1], mod_a5[2], 1))

            # x86-64: h0 writes r11(r8), rax(r0); top writes rax(r0), rdi(r1), r8(r5), r9(r6), r11(r8)
            eb_x5, names_x5 = _compile_multi_elf(src_add5, ["helper_add2", "caller_add5"], "caller_add5", "x86_64", d)
            mod_x5 = build_stage14_module_bundle(eb_x5, [
                {
                    "sym_name": names_x5[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(2, 0, 1000), "want_row": _r_add(_r_var(2), _r_const(2)),
                },
                {
                    "sym_name": names_x5[1], "n_args": 1, "clobber_mask": _m(0, 1, 5, 6, 8),
                    "pre_facts": _r_rng(2, 0, 500), "want_row": _r_add(_r_var(2), _r_const(5)),
                },
            ], is_x86=1)
            cases.append(("pos_x86_2fn_caller_add5", mod_x5[0], mod_x5[1], mod_x5[2], 1))

            # ---- 2. Real 2-function module with LOOP + CALL: add2 -> loop_add2 (BOTH ISAs) ----
            src_loop2 = """\
fn add2(x: number) -> u64
    requires x <= 2000
    returns x + 2
    trace depends on x
{
    var r: u64 := x
    r := r + 2
    return r
}

fn loop_add2(a: number, n: number) -> u64
    requires a <= 100, n <= 100
    returns a + 2 * n
    trace depends on a, n
{
    var acc: u64 := a
    var i: u64 := 0
    while i < n
        maintains i <= n, acc == a + 2 * i
        decreases n - i
    {
        acc := add2(acc)
        i := i + 1
    }
    return acc
}
"""
            # AArch64 loop_add2: sub sp,#16; str lr,[sp,#0]; mov x9,x0; mov x10,#0; (pc=8) cmp x10,x1; ...
            eb_al2, names_al2 = _compile_multi_elf(src_loop2, ["add2", "loop_add2"], "loop_add2", "arm64", d)
            # Determine which regs loop_add2 uses for acc/i from decoded instructions!
            p_al2 = ode_audit.parse_elf64(eb_al2)
            tsec_al2 = p_al2["by_name"][".text"][0]
            top_sym_al2 = next(s for s in p_al2["symbols"] if s["name"] == names_al2[1])
            al2_words = [
                struct.unpack_from("<I", eb_al2, tsec_al2["offset"] + top_sym_al2["value"] + j * 4)[0]
                for j in range(top_sym_al2["size"] // 4)
            ]
            # word 2 = mov x_acc, x0; word 3 = movz x_i, #0; word 4 (pc=8) = cmp x_i, x1
            al2_r_acc = al2_words[2] & 31
            al2_r_i = al2_words[3] & 31
            al2_loop_rv = _m(1, al2_r_acc, al2_r_i)
            al2_loop_regs = [_r_var(k + 1) for k in range(16)]
            al2_loop_regs[al2_r_acc] = _r_var(9)
            al2_loop_regs[al2_r_i] = _r_var(10)
            al2_places = {
                8: {
                    "n_vars": 10,
                    "rv": al2_loop_rv,
                    "fm": (16 << 16) | 2,  # lr_state=2 at place accepts entry(1) & back-edge(2)!
                    "regs": al2_loop_regs,
                    "facts": (
                        _r_rng(1, 0, 100) + _r_rng(2, 0, 100)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(2))]
                        + [
                            _r_ge(_r_var(9), _r_add(_r_var(1), _r_add(_r_var(10), _r_var(10)))),
                            _r_le(_r_var(9), _r_add(_r_var(1), _r_add(_r_var(10), _r_var(10)))),
                        ]
                    ),
                    "measure": _r_sub(_r_var(2), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib, ra=al2_r_acc, ri=al2_r_i: {
                        **{k: _r_var(k) for k in range(1, 9)},
                        9: cr[ra], 10: cr[ri],
                    },
                }
            }
            mod_al2 = build_stage14_module_bundle(eb_al2, [
                {
                    "sym_name": names_al2[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 2000), "want_row": _r_add(_r_var(1), _r_const(2)),
                },
                {
                    "sym_name": names_al2[1], "n_args": 2, "clobber_mask": _m(0, 8, al2_r_acc, al2_r_i),
                    "pre_facts": _r_rng(1, 0, 100) + _r_rng(2, 0, 100),
                    "want_row": _r_add(_r_var(1), _r_add(_r_var(2), _r_var(2))),
                    "places": al2_places,
                },
            ], is_x86=0)
            cases.append(("pos_arm64_2fn_loop_add2", mod_al2[0], mod_al2[1], mod_al2[2], 1))

            # x86-64 loop_add2: sub rsp,8 (0); mov r8(r5),rdi(r1) (1); mov r9(r6),0 (2); (pc=3) cmp r9(r6),rsi(r2)
            eb_xl2, names_xl2 = _compile_multi_elf(src_loop2, ["add2", "loop_add2"], "loop_add2", "x86_64", d)
            xl2_loop_regs = [_r_var(k + 1) for k in range(16)]
            xl2_loop_regs[5] = _r_var(9)   # r8 = acc
            xl2_loop_regs[6] = _r_var(10)  # r9 = i
            xl2_places = {
                3: {
                    "n_vars": 10,
                    "rv": _m(2, 5, 6),  # rsi(r2), r8(r5), r9(r6)
                    "fm": 8 << 16,      # sp_delta = 8
                    "regs": xl2_loop_regs,
                    "facts": (
                        _r_rng(2, 0, 100) + _r_rng(3, 0, 100)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(3))]
                        + [
                            _r_ge(_r_var(9), _r_add(_r_var(2), _r_add(_r_var(10), _r_var(10)))),
                            _r_le(_r_var(9), _r_add(_r_var(2), _r_add(_r_var(10), _r_var(10)))),
                        ]
                    ),
                    "measure": _r_sub(_r_var(3), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {
                        **{k: _r_var(k) for k in range(1, 9)},
                        9: cr[5], 10: cr[6],
                    },
                }
            }
            mod_xl2 = build_stage14_module_bundle(eb_xl2, [
                {
                    "sym_name": names_xl2[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(2, 0, 2000), "want_row": _r_add(_r_var(2), _r_const(2)),
                },
                {
                    "sym_name": names_xl2[1], "n_args": 2, "clobber_mask": _m(0, 1, 5, 6, 8),
                    "pre_facts": _r_rng(2, 0, 100) + _r_rng(3, 0, 100),
                    "want_row": _r_add(_r_var(2), _r_add(_r_var(3), _r_var(3))),
                    "places": xl2_places,
                },
            ], is_x86=1)
            cases.append(("pos_x86_2fn_loop_add2", mod_xl2[0], mod_xl2[1], mod_xl2[2], 1))

            # ---- 3. Real 2-arg callee with preserved caller arg across CALL (BOTH ISAs) ----
            src_pair = """\
fn add_pair(x: number, y: number) -> u64
    requires x <= 500, y <= 500
    returns x + y
    trace depends on x, y
{
    var r: u64 := x
    r := r + y
    return r
}

fn caller_pair(a: number, b: number) -> u64
    requires a <= 200, b <= 200
    returns a + b + b
    trace depends on a, b
{
    let s: u64 := add_pair(a, b)
    return s + b
}
"""
            eb_ap, names_ap = _compile_multi_elf(src_pair, ["add_pair", "caller_pair"], "caller_pair", "arm64", d)
            mod_ap = build_stage14_module_bundle(eb_ap, [
                {
                    "sym_name": names_ap[0], "n_args": 2, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 500) + _r_rng(2, 0, 500),
                    "want_row": _r_add(_r_var(1), _r_var(2)),
                },
                {
                    "sym_name": names_ap[1], "n_args": 2, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 200) + _r_rng(2, 0, 200),
                    "want_row": _r_add(_r_add(_r_var(1), _r_var(2)), _r_var(2)),
                },
            ], is_x86=0)
            cases.append(("pos_arm64_2arg_preserved_across_call", mod_ap[0], mod_ap[1], mod_ap[2], 1))

            eb_xp, names_xp = _compile_multi_elf(src_pair, ["add_pair", "caller_pair"], "caller_pair", "x86_64", d)
            mod_xp = build_stage14_module_bundle(eb_xp, [
                {
                    "sym_name": names_xp[0], "n_args": 2, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(2, 0, 500) + _r_rng(3, 0, 500),
                    "want_row": _r_add(_r_var(2), _r_var(3)),
                },
                {
                    "sym_name": names_xp[1], "n_args": 2, "clobber_mask": _m(0, 5, 6, 7, 8),
                    "pre_facts": _r_rng(2, 0, 200) + _r_rng(3, 0, 200),
                    "want_row": _r_add(_r_add(_r_var(2), _r_var(3)), _r_var(3)),
                },
            ], is_x86=1)
            cases.append(("pos_x86_2arg_preserved_across_call", mod_xp[0], mod_xp[1], mod_xp[2], 1))

            # ---- 4. Real 3-function nested call chain inside loop: add2 -> add3 -> loop_add3 (AArch64) ----
            src_chain3 = """\
fn add2(x: number) -> u64
    requires x <= 2000
    returns x + 2
    trace depends on x
{
    var r: u64 := x
    r := r + 2
    return r
}

fn add3(x: number) -> u64
    requires x <= 1500
    returns x + 3
    trace depends on x
{
    let t: u64 := add2(x)
    return t + 1
}

fn loop_add3(a: number, n: number) -> u64
    requires a <= 100, n <= 100
    returns a + 3 * n
    trace depends on a, n
{
    var acc: u64 := a
    var i: u64 := 0
    while i < n
        maintains i <= n, acc == a + 3 * i
        decreases n - i
    {
        acc := add3(acc)
        i := i + 1
    }
    return acc
}
"""
            eb_c3, names_c3 = _compile_multi_elf(src_chain3, ["add2", "add3", "loop_add3"], "loop_add3", "arm64", d)
            p_c3 = ode_audit.parse_elf64(eb_c3)
            tsec_c3 = p_c3["by_name"][".text"][0]
            top_sym_c3 = next(s for s in p_c3["symbols"] if s["name"] == names_c3[2])
            c3_words = [
                struct.unpack_from("<I", eb_c3, tsec_c3["offset"] + top_sym_c3["value"] + j * 4)[0]
                for j in range(top_sym_c3["size"] // 4)
            ]
            c3_r_acc = c3_words[2] & 31
            c3_r_i = c3_words[3] & 31
            c3_loop_regs = [_r_var(k + 1) for k in range(16)]
            c3_loop_regs[c3_r_acc] = _r_var(9)
            c3_loop_regs[c3_r_i] = _r_var(10)
            c3_places = {
                8: {
                    "n_vars": 10,
                    "rv": _m(1, c3_r_acc, c3_r_i),
                    "fm": (16 << 16) | 2,
                    "regs": c3_loop_regs,
                    "facts": (
                        _r_rng(1, 0, 100) + _r_rng(2, 0, 100)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(2))]
                        + [
                            _r_ge(_r_var(9), _r_add(_r_var(1), _r_add(_r_var(10), _r_add(_r_var(10), _r_var(10))))),
                            _r_le(_r_var(9), _r_add(_r_var(1), _r_add(_r_var(10), _r_add(_r_var(10), _r_var(10))))),
                        ]
                    ),
                    "measure": _r_sub(_r_var(2), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib, ra=c3_r_acc, ri=c3_r_i: {
                        **{k: _r_var(k) for k in range(1, 9)},
                        9: cr[ra], 10: cr[ri],
                    },
                }
            }
            mod_c3 = build_stage14_module_bundle(eb_c3, [
                {
                    "sym_name": names_c3[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 2000), "want_row": _r_add(_r_var(1), _r_const(2)),
                },
                {
                    "sym_name": names_c3[1], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 1500), "want_row": _r_add(_r_var(1), _r_const(3)),
                },
                {
                    "sym_name": names_c3[2], "n_args": 2, "clobber_mask": _m(0, 8, c3_r_acc, c3_r_i),
                    "pre_facts": _r_rng(1, 0, 100) + _r_rng(2, 0, 100),
                    "want_row": _r_add(_r_var(1), _r_add(_r_var(2), _r_add(_r_var(2), _r_var(2)))),
                    "places": c3_places,
                },
            ], is_x86=0)
            cases.append(("pos_arm64_3fn_nested_chain_loop", mod_c3[0], mod_c3[1], mod_c3[2], 1))

            # ---- 5. Real 3-function module with TWO distinct callees in loop (x86-64) ----
            src_two_c = """\
fn inc2(x: number) -> u64
    requires x <= 2000
    returns x + 2
    trace depends on x
{
    var r: u64 := x
    r := r + 2
    return r
}

fn inc3(x: number) -> u64
    requires x <= 2000
    returns x + 3
    trace depends on x
{
    var r: u64 := x
    r := r + 3
    return r
}

fn loop_two(a: number, n: number) -> u64
    requires a <= 100, n <= 100
    returns a + 5 * n
    trace depends on a, n
{
    var acc: u64 := a
    var i: u64 := 0
    while i < n
        maintains i <= n, acc == a + 5 * i
        decreases n - i
    {
        acc := inc2(acc)
        acc := inc3(acc)
        i := i + 1
    }
    return acc
}
"""
            eb_x2c, names_x2c = _compile_multi_elf(src_two_c, ["inc2", "inc3", "loop_two"], "loop_two", "x86_64", d)
            x2c_regs = [_r_var(k + 1) for k in range(16)]
            x2c_regs[5] = _r_var(9)
            x2c_regs[6] = _r_var(10)
            five_i = _r_add(_r_var(10), _r_add(_r_var(10), _r_add(_r_var(10), _r_add(_r_var(10), _r_var(10)))))
            five_n = _r_add(_r_var(3), _r_add(_r_var(3), _r_add(_r_var(3), _r_add(_r_var(3), _r_var(3)))))
            x2c_places = {
                3: {
                    "n_vars": 10,
                    "rv": _m(2, 5, 6),
                    "fm": 8 << 16,
                    "regs": x2c_regs,
                    "facts": (
                        _r_rng(2, 0, 100) + _r_rng(3, 0, 100)
                        + [_r_ge(_r_var(10), _r_const(0)), _r_le(_r_var(10), _r_var(3))]
                        + [_r_ge(_r_var(9), _r_add(_r_var(2), five_i)), _r_le(_r_var(9), _r_add(_r_var(2), five_i))]
                    ),
                    "measure": _r_sub(_r_var(3), _r_var(10)),
                    "subst_fn": lambda cr, _cf, _ib: {
                        **{k: _r_var(k) for k in range(1, 9)},
                        9: cr[5], 10: cr[6],
                    },
                }
            }
            mod_x2c = build_stage14_module_bundle(eb_x2c, [
                {
                    "sym_name": names_x2c[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(2, 0, 2000), "want_row": _r_add(_r_var(2), _r_const(2)),
                },
                {
                    "sym_name": names_x2c[1], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(2, 0, 2000), "want_row": _r_add(_r_var(2), _r_const(3)),
                },
                {
                    "sym_name": names_x2c[2], "n_args": 2, "clobber_mask": _m(0, 1, 5, 6, 8),
                    "pre_facts": _r_rng(2, 0, 100) + _r_rng(3, 0, 100),
                    "want_row": _r_add(_r_var(2), five_n),
                    "places": x2c_places,
                },
            ], is_x86=1)
            cases.append(("pos_x86_3fn_two_callees_loop", mod_x2c[0], mod_x2c[1], mod_x2c[2], 1))

            # =====================================================================
            # 24 ADVERSARIAL MUTATION TESTS (EVERY SINGLE ONE MUST RETURN 0!)
            # =====================================================================

            # Base bundles for attacks
            ea, ba, ca, ma = mod_a5        # arm64 2-fn caller_add5
            ex, bx, cx, mx = mod_x5        # x86-64 2-fn caller_add5
            eal, bal, cal, mal = mod_al2   # arm64 2-fn loop_add2
            exl, bxl, cxl, mxl = mod_xl2   # x86-64 2-fn loop_add2
            e2c, b2c, c2c, m2c = mod_x2c   # x86-64 3-fn loop_two

            # Attack 01: Cyclic self-call (`CALL` callee_idx == fi == 1 instead of 0)
            b01 = bytearray(ba)
            f1a = ma["fns"][1]
            call_pc_a = next(i for i, ins in enumerate(f1a["insns"]) if ins[0] == 18)
            struct.pack_into("<I", b01, f1a["p_off"] + 32 + call_pc_a * 16 + 12, 1)
            cases.append(("atk01_arm64_self_recursive_call", ea, bytes(b01), ca, 0))

            # Attack 02: Forged `.rela.text` target symbol (swap inc2 -> inc3 reloc target on x86-64!)
            e02 = bytearray(e2c)
            rsec_2c = m2c["rela_sec"]
            ro0, ri0, ra0 = struct.unpack_from("<QQq", e02, rsec_2c["offset"])
            sym_inc3 = m2c["fns"][1]["sym_idx"]
            struct.pack_into("<Q", e02, rsec_2c["offset"] + 8, (sym_inc3 << 32) | (ri0 & 0xFFFFFFFF))
            cases.append(("atk02_x86_forged_rela_target_sym", bytes(e02), b2c, c2c, 0))

            # Attack 03: Missing `.rela.text` entry (truncate `.rela.text` by 1 entry on arm64)
            e03 = bytearray(ea)
            shoff_a = struct.unpack_from("<Q", e03, 40)[0]
            ridx_a = ma["rela_sec"]["idx"]
            struct.pack_into("<Q", e03, shoff_a + ridx_a * 64 + 32, ma["rela_sec"]["size"] - 24)
            cases.append(("atk03_arm64_missing_rela_entry", bytes(e03), ba, ca, 0))

            # Attack 04: Duplicate `.rela.text` entry at same `r_offset` on arm64
            e04 = bytearray(ea)
            rsec_a = ma["rela_sec"]
            # Overwrite 2nd rela entry with duplicate of 1st rela entry
            e04[rsec_a["offset"] + 24:rsec_a["offset"] + 48] = e04[rsec_a["offset"]:rsec_a["offset"] + 24]
            cases.append(("atk04_arm64_duplicate_rela_offset", bytes(e04), ba, ca, 0))

            # Attack 05a: Bad `.rela.text` addend on AArch64 (`r_addend = 4` instead of `0`)
            e05a = bytearray(ea)
            struct.pack_into("<q", e05a, rsec_a["offset"] + 16, 4)
            cases.append(("atk05a_arm64_bad_rela_addend", bytes(e05a), ba, ca, 0))

            # Attack 05b: Bad `.rela.text` addend on x86-64 (`r_addend = 0` instead of `-4`)
            e05b = bytearray(ex)
            rsec_x = mx["rela_sec"]
            struct.pack_into("<q", e05b, rsec_x["offset"] + 16, 0)
            cases.append(("atk05b_x86_bad_rela_addend", bytes(e05b), bx, cx, 0))

            # Attack 06: Overlapping `.text` byte range between f0 and f1 (extend f0 size into f1!)
            b06 = bytearray(ba)
            e06 = bytearray(ea)
            # Make f1 claim fn_off overlapping f0 by 4 bytes in both symtab and FnDesc
            f0_sz = ma["fns"][0]["fn_sz"]
            struct.pack_into("<I", b06, ma["fns"][1]["d_off"] + 12, f0_sz - 4)
            symtab_a = ma["symtab_sec"]
            struct.pack_into("<Q", e06, symtab_a["offset"] + ma["fns"][1]["sym_idx"] * 24 + 8, f0_sz - 4)
            cases.append(("atk06_overlapping_fn_text_ranges", bytes(e06), bytes(b06), ca, 0))

            # Attack 07: Duplicate `sym_idx` between f0 and f1
            b07 = bytearray(ba)
            struct.pack_into("<I", b07, ma["fns"][1]["d_off"], ma["fns"][0]["sym_idx"])
            cases.append(("atk07_duplicate_fn_sym_idx", ea, bytes(b07), ca, 0))

            # Attack 08: Forging `reg_valid` to keep a callee-clobbered register (r8) live across `CALL`!
            b08 = bytearray(ba)
            nd_call_a = next(n for n in f1a["nodes"] if n["kind"] == 0 and f1a["insns"][n["pc"]][0] == 18)
            succ_call_a = f1a["nodes"][nd_call_a["succ0"]]
            # Force bit 8 ON in successor's reg_valid even though callee h0 clobbers r8!
            self.assertEqual((succ_call_a["rv"] >> 8) & 1, 0)
            struct.pack_into("<I", b08, f1a["s_off"] + succ_call_a["si"] * 64 + 56, succ_call_a["rv"] | (1 << 8))
            cases.append(("atk08_arm64_keep_clobbered_reg_valid_after_call", ea, bytes(b08), ca, 0))

            # Attack 09: Callee clobber_mask NOT a subset of caller's clobber_mask (clear bit 8 from caller!)
            b09 = bytearray(bx)
            f1x = mx["fns"][1]
            orig_cm_x = struct.unpack_from("<I", b09, f1x["d_off"] + 44)[0]
            struct.pack_into("<I", b09, f1x["d_off"] + 44, orig_cm_x & ~(1 << 8))
            cases.append(("atk09_x86_callee_clobber_not_subset_of_caller", ex, bytes(b09), cx, 0))

            # Attack 10: Function writes register NOT in its own `clobber_mask` (clear bit 8 from h0!)
            b10 = bytearray(ba)
            struct.pack_into("<I", b10, ma["fns"][0]["d_off"] + 44, _m(0))
            cases.append(("atk10_arm64_write_outside_clobber_mask", ea, bytes(b10), ca, 0))

            # Attack 11: Calling 2-arg callee without arg2 valid (`si_rv` missing bit 1 on arm64)
            eap, bap, cap, map_m = mod_ap
            b11 = bytearray(bap)
            f1ap = map_m["fns"][1]
            nd_call_ap = next(n for n in f1ap["nodes"] if n["kind"] == 0 and f1ap["insns"][n["pc"]][0] == 18)
            struct.pack_into("<I", b11, f1ap["s_off"] + nd_call_ap["si"] * 64 + 56, nd_call_ap["rv"] & ~(1 << 1))
            cases.append(("atk11_arm64_call_missing_arg_valid_bit", eap, bytes(b11), cap, 0))

            # Attack 12: AArch64 `BL` without saved LR (`lr_state == 0` at call state!)
            b12 = bytearray(ba)
            fm_call = nd_call_a["fm"]
            self.assertEqual(fm_call & 15, 1)
            struct.pack_into("<I", b12, f1a["s_off"] + nd_call_a["si"] * 64 + 60, fm_call & ~15)
            cases.append(("atk12_arm64_bl_without_saved_lr", ea, bytes(b12), ca, 0))

            # Attack 13: AArch64 `RET` with LR still clobbered (`lr_state == 2` at RET!)
            b13 = bytearray(ba)
            nd_ret_a = next(n for n in f1a["nodes"] if n["kind"] == 0 and f1a["insns"][n["pc"]][0] == 12)
            self.assertEqual(nd_ret_a["fm"], 0)
            struct.pack_into("<I", b13, f1a["s_off"] + nd_ret_a["si"] * 64 + 60, 2)
            cases.append(("atk13_arm64_ret_with_clobbered_lr", ea, bytes(b13), ca, 0))

            # Attack 14: AArch64 `LDR_LR` restoring from wrong stack slot (`off = 8` instead of `0`)
            e14 = bytearray(ea)
            tsec_a = ma["text_sec"]
            ldr_wi = next(i // 2 for i, ins in enumerate(f1a["insns"]) if ins[0] == 17)
            ldr_file_off = tsec_a["offset"] + f1a["fn_off"] + ldr_wi * 4
            self.assertEqual(struct.unpack_from("<I", e14, ldr_file_off)[0], 0xF94003FE)
            # Change imm12 from 0 to 1 (offset 8 instead of 0) in BOTH ELF and prog!
            struct.pack_into("<I", e14, ldr_file_off, 0xF94007FE)
            b14 = bytearray(ba)
            struct.pack_into("<I", b14, f1a["p_off"] + 32 + (ldr_wi * 2 + 1) * 16 + 12, 8)
            cases.append(("atk14_arm64_ldr_lr_wrong_slot", bytes(e14), bytes(b14), ca, 0))

            # Attack 15: x86-64 `CALL` with misaligned SP (`sp_delta = 16` instead of `8`, mod 16 != 8!)
            b15 = bytearray(bx)
            nd_call_x = next(n for n in f1x["nodes"] if n["kind"] == 0 and f1x["insns"][n["pc"]][0] == 18)
            self.assertEqual(nd_call_x["fm"], 8 << 16)
            struct.pack_into("<I", b15, f1x["s_off"] + nd_call_x["si"] * 64 + 60, 16 << 16)
            cases.append(("atk15_x86_call_misaligned_sp", ex, bytes(b15), cx, 0))

            # Attack 16: `RET` with open stack frame (`sp_delta = 8` at RET on x86-64!)
            b16 = bytearray(bx)
            nd_ret_x = next(n for n in f1x["nodes"] if n["kind"] == 0 and f1x["insns"][n["pc"]][0] == 12)
            struct.pack_into("<I", b16, f1x["s_off"] + nd_ret_x["si"] * 64 + 60, 8 << 16)
            cases.append(("atk16_x86_ret_unreleased_sp", ex, bytes(b16), cx, 0))

            # Attack 17: Bad `CallCert` precondition Farkas proof (corrupt callee pre-obligation weight!)
            c17 = bytearray(ca)
            cm_a = nd_call_a["call_meta"]
            _, _, pre_farkas_off = cm_a["pre_meta"][0]
            c17[pre_farkas_off] ^= 0x01
            cases.append(("atk17_arm64_bad_call_pre_farkas_cert", ea, ba, bytes(c17), 0))

            # Attack 18: Forged callee return row at call site (add +1 to const lane of `ret_out`!)
            c18 = bytearray(cx)
            nd_call_x0 = next(n for n in f1x["nodes"] if n["kind"] == 0 and f1x["insns"][n["pc"]][0] == 18)
            ret_out_off_x = nd_call_x0["call_meta"]["ret_out_off"]
            old_c = struct.unpack_from("<Q", c18, ret_out_off_x)[0]
            struct.pack_into("<Q", c18, ret_out_off_x, old_c + 1)
            cases.append(("atk18_x86_forged_callee_ret_row", ex, bx, bytes(c18), 0))

            # Attack 19: Loop back-edge with mismatched `sp_delta` in `frame_meta` (`v_place_fm_ok`)
            b19 = bytearray(bxl)
            f1xl = mxl["fns"][1]
            arr_back_xl = [n for n in f1xl["nodes"] if n["kind"] == 1][-1]
            self.assertEqual(arr_back_xl["fm"], 8 << 16)
            struct.pack_into("<I", b19, f1xl["s_off"] + arr_back_xl["si"] * 64 + 60, 16 << 16)
            cases.append(("atk19_x86_loop_backedge_sp_mismatch", exl, bytes(b19), cxl, 0))

            # Attack 20: Loop arrival with `lr_state` forged `0 -> 1` on arm64 (`v_place_fm_ok`)
            b20 = bytearray(bal)
            f1al = mal["fns"][1]
            arr_ent_al = [n for n in f1al["nodes"] if n["kind"] == 1][0]
            self.assertEqual(arr_ent_al["fm"] & 15, 1)
            struct.pack_into("<I", b20, f1al["s_off"] + arr_ent_al["si"] * 64 + 60, arr_ent_al["fm"] & ~15)
            cases.append(("atk20_arm64_loop_arrival_unsaved_lr", eal, bytes(b20), cal, 0))

            # Attack 21a: Raw `.text` tamper in CALLEE `h0` on AArch64 (`add x8, x8, #2` -> `#3`)
            e21a = bytearray(ea)
            h0_add_off = tsec_a["offset"] + ma["fns"][0]["fn_off"] + 4
            self.assertEqual(struct.unpack_from("<I", e21a, h0_add_off)[0], 0x91000908)
            struct.pack_into("<I", e21a, h0_add_off, 0x91000D08)
            cases.append(("atk21a_arm64_tamper_callee_text", bytes(e21a), ba, ca, 0))

            # Attack 21b: Raw `.text` tamper in CALLER `top` on x86-64 (`add rax, 1` -> `add rax, 2`)
            e21b = bytearray(ex)
            tsec_x = mx["text_sec"]
            top_x_bytes = ex[tsec_x["offset"] + f1x["fn_off"]:tsec_x["offset"] + f1x["fn_off"] + f1x["fn_sz"]]
            pos_add1 = top_x_bytes.index(bytes([0x48, 0x83, 0xC0, 0x01]))
            e21b[tsec_x["offset"] + f1x["fn_off"] + pos_add1 + 3] = 0x02
            cases.append(("atk21b_x86_tamper_caller_text", bytes(e21b), bx, cx, 0))

            # Attack 22: ELF64 `.symtab` tamper (corrupt `st_size` of `h0`)
            e22 = bytearray(ea)
            struct.pack_into("<Q", e22, symtab_a["offset"] + ma["fns"][0]["sym_idx"] * 24 + 16, ma["fns"][0]["fn_sz"] + 4)
            cases.append(("atk22_arm64_symtab_st_size_tamper", bytes(e22), ba, ca, 0))

            # Attack 23: ELF64 W^X tamper (set `SHF_WRITE` on `.text` section header!)
            e23 = bytearray(ex)
            shoff_x = struct.unpack_from("<Q", e23, 40)[0]
            t_idx_x = tsec_x["idx"]
            old_fl = struct.unpack_from("<Q", e23, shoff_x + t_idx_x * 64 + 8)[0]
            struct.pack_into("<Q", e23, shoff_x + t_idx_x * 64 + 8, old_fl | 1)
            cases.append(("atk23_x86_elf_wx_violation", bytes(e23), bx, cx, 0))

            # =====================================================================
            # AUDIT-29 SOUNDNESS CLOSURE TESTS (C1, C2, C3, C4, H2, H3, H4, H5, H6)
            # =====================================================================

            # H4 Positive + Asymmetric Negatives: Non-trivial place-register Farkas join!
            # Keep hi_regs[al2_r_acc] = var9 (so back-edge si_reg = var9 + 2), while
            # subst maps var9 -> a + 2*(i + 1) (syntactically != var9 + 2!),
            # forcing BOTH c0 (si_reg >= out_vec) and c1 (out_vec >= si_reg) Farkas proofs!
            al2_nt_places = {
                8: {
                    **al2_places[8],
                    "subst_fn": lambda cr, _cf, ib, ra=al2_r_acc, ri=al2_r_i: {
                        **{k: _r_var(k) for k in range(1, 9)},
                        9: (_r_add(_r_var(1), _r_add(cr[ri], cr[ri])) if ib else cr[ra]),
                        10: cr[ri],
                    },
                }
            }
            mod_al2_nt = build_stage14_module_bundle(eb_al2, [
                {
                    "sym_name": names_al2[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 2000), "want_row": _r_add(_r_var(1), _r_const(2)),
                },
                {
                    "sym_name": names_al2[1], "n_args": 2, "clobber_mask": _m(0, 8, al2_r_acc, al2_r_i),
                    "pre_facts": _r_rng(1, 0, 100) + _r_rng(2, 0, 100),
                    "want_row": _r_add(_r_var(1), _r_add(_r_var(2), _r_var(2))),
                    "places": al2_nt_places,
                },
            ], is_x86=0)
            cases.append(("pos_arm64_nontrivial_place_reg_farkas", mod_al2_nt[0], mod_al2_nt[1], mod_al2_nt[2], 1))
            # Verify c0 and c1 are both non-zero at the back-edge arrival's PlaceCert item for al2_r_acc!
            ent_nt, bnt, cnt, mnt = mod_al2_nt
            f1_nt = mnt["fns"][1]
            arr_back_nt = [n for n in f1_nt["nodes"] if n["kind"] == 1][-1]
            place_off_nt = arr_back_nt["place_off"]
            items_off_nt = struct.unpack_from("<I", cnt, place_off_nt + 24)[0]
            _, c0_nt, _, c1_nt = struct.unpack_from("<4I", cnt, items_off_nt + al2_r_acc * 16)
            self.assertGreater(c0_nt, 0)
            self.assertGreater(c1_nt, 0)
            # H4a: corrupt ONLY c0 (c1 intact)
            c_h4a = bytearray(cnt)
            c_h4a[c0_nt] ^= 0x01
            cases.append(("atk_h4a_place_reg_farkas_bad_lo", ent_nt, bnt, bytes(c_h4a), 0))
            # H4b: corrupt ONLY c1 (c0 intact)
            c_h4b = bytearray(cnt)
            c_h4b[c1_nt] ^= 0x01
            cases.append(("atk_h4b_place_reg_farkas_bad_hi", ent_nt, bnt, bytes(c_h4b), 0))

            # H5a & H5b: Real coherent termination negatives (valid invariants & valid half-obligations)!
            # H5a: Constant nonnegative measure `m = n` (real valid `ge0_c`, valid invariants,
            # ONLY strict decrease `m' < m` fails -> syntactically valid 0-weight `dec_c`)!
            al2_const_m = {
                8: {**al2_places[8], "measure": _r_var(2), "force_dummy_dec": True},
            }
            mod_h5a = build_stage14_module_bundle(eb_al2, [
                {
                    "sym_name": names_al2[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 2000), "want_row": _r_add(_r_var(1), _r_const(2)),
                },
                {
                    "sym_name": names_al2[1], "n_args": 2, "clobber_mask": _m(0, 8, al2_r_acc, al2_r_i),
                    "pre_facts": _r_rng(1, 0, 100) + _r_rng(2, 0, 100),
                    "want_row": _r_add(_r_var(1), _r_add(_r_var(2), _r_var(2))),
                    "places": al2_const_m,
                },
            ], is_x86=0)
            cases.append(("atk_h5a_coherent_constant_measure", mod_h5a[0], mod_h5a[1], mod_h5a[2], 0))

            # H5b: Strictly decreasing negative measure `m = -1 - i` (real valid `dec_c`,
            # valid invariants, ONLY `m >= 0` fails -> syntactically valid 0-weight `ge0_c`)!
            al2_neg_m = {
                8: {**al2_places[8], "measure": _r_sub(_r_const(-1), _r_var(10)), "force_dummy_ge0": True},
            }
            mod_h5b = build_stage14_module_bundle(eb_al2, [
                {
                    "sym_name": names_al2[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 2000), "want_row": _r_add(_r_var(1), _r_const(2)),
                },
                {
                    "sym_name": names_al2[1], "n_args": 2, "clobber_mask": _m(0, 8, al2_r_acc, al2_r_i),
                    "pre_facts": _r_rng(1, 0, 100) + _r_rng(2, 0, 100),
                    "want_row": _r_add(_r_var(1), _r_add(_r_var(2), _r_var(2))),
                    "places": al2_neg_m,
                },
            ], is_x86=0)
            cases.append(("atk_h5b_coherent_negative_measure", mod_h5b[0], mod_h5b[1], mod_h5b[2], 0))

            # C1a: Omitted ELF `STT_FUNC` symbol (bundle lists ONLY h0 of 2-fn ELF `ea`!)
            mod_c1a = build_stage14_module_bundle(ea, [
                {
                    "sym_name": names_a5[0], "n_args": 1, "clobber_mask": _m(0, 8),
                    "pre_facts": _r_rng(1, 0, 1000), "want_row": _r_add(_r_var(1), _r_const(2)),
                },
            ], is_x86=0)
            cases.append(("atk_c1a_omitted_elf_stt_func", mod_c1a[0], mod_c1a[1], mod_c1a[2], 0))

            # C1b (arm64 + x86-64): Hidden non-NOP code byte inside `.text` alignment gap / tail!
            # On arm64 `ea`, append a 4-byte `BRK #0` (`0xD4200000`) to `.text` tail (outside all fns):
            e_c1b_a = bytearray(ea)
            old_text_a = bytes(e_c1b_a[tsec_a["offset"]:tsec_a["offset"] + tsec_a["size"]])
            while len(e_c1b_a) % 16 != 0:
                e_c1b_a.append(0)
            new_toff_a = len(e_c1b_a)
            e_c1b_a.extend(old_text_a + struct.pack("<I", 0xD4200000))
            struct.pack_into("<Q", e_c1b_a, shoff_a + tsec_a["idx"] * 64 + 24, new_toff_a)
            struct.pack_into("<Q", e_c1b_a, shoff_a + tsec_a["idx"] * 64 + 32, len(old_text_a) + 4)
            cases.append(("atk_c1b_arm64_non_nop_in_text_gap", bytes(e_c1b_a), ba, ca, 0))

            gap_x_off = mx["fns"][0]["fn_off"] + mx["fns"][0]["fn_sz"]
            self.assertLess(gap_x_off, mx["fns"][1]["fn_off"])
            e_c1b_x = bytearray(ex)
            e_c1b_x[tsec_x["offset"] + gap_x_off] = 0xCC  # INT3
            cases.append(("atk_c1b_x86_non_nop_in_text_gap", bytes(e_c1b_x), bx, cx, 0))

            # Helper to append one extra section header cleanly to an ELF64 buffer
            def _append_elf_section(elf_bytes, sh_type, sh_flags, payload=b"\x90\x90\x90\x90", sh_align=8):
                eb = bytearray(elf_bytes)
                shoff = struct.unpack_from("<Q", eb, 40)[0]
                shnum = struct.unpack_from("<H", eb, 60)[0]
                sh_tbl = bytes(eb[shoff:shoff + shnum * 64])
                # Place payload + extended section table at end of file
                while len(eb) % 8 != 0:
                    eb.append(0)
                pay_off = len(eb)
                eb.extend(payload)
                while len(eb) % 8 != 0:
                    eb.append(0)
                new_shoff = len(eb)
                eb.extend(sh_tbl)
                eb.extend(struct.pack(
                    "<IIQQQQIIQQ",
                    0, sh_type, sh_flags, 0, pay_off, len(payload), 0, 0, sh_align, 0,
                ))
                struct.pack_into("<Q", eb, 40, new_shoff)
                struct.pack_into("<H", eb, 60, shnum + 1)
                return bytes(eb)

            # C2a: Second read-only executable section (`SHF_ALLOC | SHF_EXECINSTR = 6`)!
            e_c2a = _append_elf_section(ex, sh_type=1, sh_flags=6, payload=b"\xC3\x90\x90\x90")
            cases.append(("atk_c2a_extra_exec_section", e_c2a, bx, cx, 0))

            # C2b: `SHT_INIT_ARRAY` (14) constructor hook section!
            e_c2b = _append_elf_section(ea, sh_type=14, sh_flags=2, payload=b"\x00" * 8)
            cases.append(("atk_c2b_init_array_hook", e_c2b, ba, ca, 0))

            # C3: Stray `.rela.text` relocation targeting alignment gap outside every function!
            e_c3 = bytearray(ex)
            rsec_x_idx = mx["rela_sec"]["idx"]
            new_rela = bytearray(e_c3[rsec_x["offset"]:rsec_x["offset"] + rsec_x["size"]])
            # Append a R_X86_64_PLT32 targeting gap_x_off (outside h0 and top!)
            new_rela.extend(struct.pack("<QQq", gap_x_off, (mx["fns"][0]["sym_idx"] << 32) | 4, -4))
            while len(e_c3) % 8 != 0:
                e_c3.append(0)
            new_roff = len(e_c3)
            e_c3.extend(new_rela)
            struct.pack_into("<Q", e_c3, shoff_x + rsec_x_idx * 64 + 24, new_roff)
            struct.pack_into("<Q", e_c3, shoff_x + rsec_x_idx * 64 + 32, len(new_rela))
            cases.append(("atk_c3_x86_stray_rela_in_padding_gap", bytes(e_c3), bx, cx, 0))

            # C4a & C4b: Weak (`STB_WEAK`) or global preemptible (`STB_GLOBAL`) internal callee!
            e_c4a = bytearray(ea)
            e_c4a[symtab_a["offset"] + ma["fns"][0]["sym_idx"] * 24 + 4] = (2 << 4) | 2  # STB_WEAK | STT_FUNC
            cases.append(("atk_c4a_arm64_weak_internal_callee", bytes(e_c4a), ba, ca, 0))
            e_c4b = bytearray(ea)
            e_c4b[symtab_a["offset"] + ma["fns"][0]["sym_idx"] * 24 + 4] = (1 << 4) | 2  # STB_GLOBAL | STT_FUNC
            cases.append(("atk_c4b_arm64_global_preemptible_callee", bytes(e_c4b), ba, ca, 0))

            # H2: Exported x86-64 function declaring System V callee-saved `RBX` (bit 9) in clobber_mask!
            b_h2 = bytearray(bx)
            struct.pack_into("<I", b_h2, f1x["d_off"] + 44, orig_cm_x | (1 << 9))
            cases.append(("atk_h2_x86_export_clobbers_sysv_rbx", ex, bytes(b_h2), cx, 0))

            # H6a & H6b: `.text` `sh_addralign = 1` (< 4) and disallowed `.text` flag bit (`SHF_MERGE`)!
            e_h6a = bytearray(ea)
            struct.pack_into("<Q", e_h6a, shoff_a + tsec_a["idx"] * 64 + 48, 1)
            cases.append(("atk_h6a_arm64_text_align_lt4", bytes(e_h6a), ba, ca, 0))
            e_h6b = bytearray(ex)
            struct.pack_into("<Q", e_h6b, shoff_x + t_idx_x * 64 + 8, 6 | 0x10)
            cases.append(("atk_h6b_x86_text_extra_flag_merge", bytes(e_h6b), bx, cx, 0))

            # H3a: Coherent end-to-end AArch64 `BL` without saved LR!
            # Replace `str x30, [sp, #0]` with architectural `mov x0, x0` (`0xAA0003E0`)
            # whose exact Stage-14 arm64 decoder records are `(13, 0, 0, 0)` (NOP) and
            # `(2, 0, 0, 0)` (`MOV r0, r0`, with r0 valid since n_args == 1!).
            # Propagate `lr_state = 0` coherently through EVERY state up to `BL` so
            # code matching & ALL predecessor steps PASS, isolating ONLY `v_check_call16_abi`!
            e_h3a = bytearray(ea)
            b_h3a = bytearray(ba)
            str_wi = next(i // 2 for i, ins in enumerate(f1a["insns"]) if ins[0] == 16)
            str_file_off = tsec_a["offset"] + f1a["fn_off"] + str_wi * 4
            self.assertEqual(struct.unpack_from("<I", e_h3a, str_file_off)[0], 0xF90003FE)
            struct.pack_into("<I", e_h3a, str_file_off, 0xAA0003E0)  # mov x0, x0
            struct.pack_into("<4I", b_h3a, f1a["p_off"] + 32 + (str_wi * 2) * 16, 13, 0, 0, 0)
            struct.pack_into("<4I", b_h3a, f1a["p_off"] + 32 + (str_wi * 2 + 1) * 16, 2, 0, 0, 0)
            str_si = next(n["si"] for n in f1a["nodes"] if n["pc"] == str_wi * 2 + 1)
            for nd in f1a["nodes"]:
                if str_si < nd["si"] <= nd_call_a["si"]:
                    fm_cur = struct.unpack_from("<I", b_h3a, f1a["s_off"] + nd["si"] * 64 + 60)[0]
                    struct.pack_into("<I", b_h3a, f1a["s_off"] + nd["si"] * 64 + 60, fm_cur & ~15)
            cases.append(("atk_h3a_coherent_arm64_bl_unsaved_lr", bytes(e_h3a), bytes(b_h3a), ca, 0))

            # H3b: Coherent end-to-end x86-64 `CALL` with misaligned SP (`sp_delta = 16`, mod 16 == 0)!
            # Patch `sub rsp, 8` -> `sub rsp, 16` and `add rsp, 8` -> `add rsp, 16` in BOTH ELF and prog,
            # and propagate `sp_delta = 16` coherently through EVERY state between SUB and ADD,
            # so EVERY predecessor step passes and ONLY `v_check_call16_abi` rejects at `CALL`!
            e_h3b = bytearray(ex)
            b_h3b = bytearray(bx)
            sub_pc_x = next(i for i, ins in enumerate(f1x["insns"]) if ins[0] == 14)
            add_pc_x = next(i for i, ins in enumerate(f1x["insns"]) if ins[0] == 15)
            pos_sub8 = top_x_bytes.index(bytes([0x48, 0x83, 0xEC, 0x08]))
            pos_add8 = top_x_bytes.index(bytes([0x48, 0x83, 0xC4, 0x08]))
            e_h3b[tsec_x["offset"] + f1x["fn_off"] + pos_sub8 + 3] = 16
            e_h3b[tsec_x["offset"] + f1x["fn_off"] + pos_add8 + 3] = 16
            struct.pack_into("<I", b_h3b, f1x["p_off"] + 32 + sub_pc_x * 16 + 12, 16)
            struct.pack_into("<I", b_h3b, f1x["p_off"] + 32 + add_pc_x * 16 + 12, 16)
            for nd in f1x["nodes"]:
                if nd["fm"] == (8 << 16):
                    struct.pack_into("<I", b_h3b, f1x["s_off"] + nd["si"] * 64 + 60, 16 << 16)
            cases.append(("atk_h3b_coherent_x86_call_misaligned_sp", bytes(e_h3b), bytes(b_h3b), cx, 0))

            # =====================================================================
            # AUDIT-29B HARDENING TESTS (STRICT ALLOWLIST, SYM0, DYNSYM, EOF, ALIGN)
            # =====================================================================

            # 29B-C1: Allocatable legacy `.ctors` SHT_PROGBITS section (`SHF_WRITE | SHF_ALLOC = 3`)!
            e_29b_c1 = _append_elf_section(ex, sh_type=1, sh_flags=3, payload=b"\x00" * 8)
            cases.append(("atk_29b_c1_alloc_ctors_section", e_29b_c1, bx, cx, 0))

            # 29B-C2: Non-zero reserved symbol 0 (`STN_UNDEF` carrying `STT_FUNC`!)
            e_29b_c2 = bytearray(ea)
            e_29b_c2[symtab_a["offset"] + 4] = 2  # STT_FUNC inside symbol 0!
            cases.append(("atk_29b_c2_nonzero_sym0", bytes(e_29b_c2), ba, ca, 0))

            # 29B-C3: Extra `SHT_DYNSYM` (11) dynamic symbol table section!
            e_29b_c3 = _append_elf_section(ex, sh_type=11, sh_flags=0, payload=b"\x00" * 24)
            cases.append(("atk_29b_c3_dynsym_section", e_29b_c3, bx, cx, 0))

            # 29B-C4a: Metadata `SHT_PROGBITS` section whose `sh_offset + sh_size > en` (beyond EOF)!
            e_29b_c4a = bytearray(_append_elf_section(ea, sh_type=1, sh_flags=0, payload=b"\x00" * 8))
            shoff_c4a = struct.unpack_from("<Q", e_29b_c4a, 40)[0]
            shnum_c4a = struct.unpack_from("<H", e_29b_c4a, 60)[0]
            struct.pack_into("<Q", e_29b_c4a, shoff_c4a + (shnum_c4a - 1) * 64 + 24, len(e_29b_c4a) + 64)
            cases.append(("atk_29b_c4a_sec_beyond_eof", bytes(e_29b_c4a), ba, ca, 0))

            # 29B-C4b: Non-power-of-two `.text` alignment (`sh_addralign = 6`)!
            e_29b_c4b = bytearray(ea)
            struct.pack_into("<Q", e_29b_c4b, shoff_a + tsec_a["idx"] * 64 + 48, 6)
            cases.append(("atk_29b_c4b_text_align_6", bytes(e_29b_c4b), ba, ca, 0))

            # 29B-MED: Embedded interior NUL inside symbol name (both `.strtab` and `bundle`)!
            e_29b_med = bytearray(ea)
            b_29b_med = bytearray(ba)
            str_sec_a = ode_audit.parse_elf64(ea)["sections"][symtab_a["link"]]
            h0_st_name = struct.unpack_from("<I", e_29b_med, symtab_a["offset"] + ma["fns"][0]["sym_idx"] * 24)[0]
            h0_sn_off = struct.unpack_from("<I", b_29b_med, ma["fns"][0]["d_off"] + 4)[0]
            e_29b_med[str_sec_a["offset"] + h0_st_name + 1] = 0
            b_29b_med[h0_sn_off + 1] = 0
            cases.append(("atk_29b_med_interior_nul_symname", bytes(e_29b_med), bytes(b_29b_med), ca, 0))

            # 29B-LOW: Final descriptor marked `STB_LOCAL` (2) instead of `STB_GLOBAL` (18)!
            e_29b_low = bytearray(ea)
            e_29b_low[symtab_a["offset"] + ma["fns"][1]["sym_idx"] * 24 + 4] = 2
            cases.append(("atk_29b_low_local_final_export", bytes(e_29b_low), ba, ca, 0))

            # Execute ALL 58 cases (9 positives + 49 attacks) natively on real host silicon!
            if IS_LINUX_X86:
                out_str = _run_native_cases(objs["x86_64"], syms["x86_64"], cases, d)
            elif IS_MAC_ARM:
                out_str = _run_native_cases(objs["arm64"], syms["arm64"], cases, d)
            else:
                self.skipTest("host platform not Linux x86-64 or macOS arm64")

            print(out_str, file=sys.stderr)
            self.assertIn(f"STAGE13_NATIVE {len(cases)}/{len(cases)} fails=0", out_str)


if __name__ == "__main__":
    unittest.main()
