#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 21 (`verifier_stage21.ode`).

Stage 21 (`v_verify_selfhost21_elf64`) composes Stages 8..20 by BLAKE3 digest
and adds five capabilities needed to self-decode 100.00% of x86-64 verifier
binaries and 100.00% of all `x0..x15` words on AArch64:
  1. 64-bit displaced buffer loads & stores (`OP_LDR_U64_MEM = 31`,
     `OP_STR_U64_MEM = 32`, `disp in 0..4088`, width 8) with Farkas
     `[addr + disp, addr + disp + 8) <= [base, base + len)` bounds.
  2. 32-bit zero-extending register moves (`OP_MOV32 = 33`), exact 64-bit
     constant construction (`OP_MOVK = 34`, `OP_MOV64 = 35`), and 3-term
     address arithmetic (`OP_LEA_SUM_DISP = 36`, `dst = base + idx + disp`).
  3. Widened 24-slot local stack-frame tracking (`k in 0..23`) for
     `OP_STACK_STR = 29` / `OP_STACK_LDR = 30`, with 24-slot loop `place`
     substitution/join and `(k + 1) * 8 + cs_dep * 8 <= sp_delta`.
  4. Sound System V AMD64 callee-saved register frame tracking
     (`OP_PUSH_CS = 37`, `OP_POP_CS = 38`, `r in 9..14`, LIFO 6-nibble
     `cs_stack` sidecar at `tbuf[12]`, `SUB_SP`/`ADD_SP` with `cs_dep > 0`,
     no writes or callee clobbers on `r in 9..14` before push, `cs == 0` at `RET`).
  5. Complete x86-64 self-decoding (`328/328` functions, `54,320/54,320`
     instructions = `100.00%` of Stage 21's own x86-64 binary, and `262/262`
     functions = `41,458/41,458` instructions of Stage 20's x86-64 binary).
"""

import concurrent.futures
import os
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
for _p in (HERE, LANG, KCHECK):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ode_audit
import ode_canon

from test_verifier_stage9 import (
    _build_farkas_cert, _enc_row95,
    _r_const, _r_var, _r_add, _r_sub, _r_neg,
)
from test_verifier_stage13 import (
    _append_aligned, _jcc_guard_rows, _r_ge, _r_le, _run_native_cases,
)
from test_verifier_stage14 import (
    _build_call16_cert, _build_place16_cert, _compile_multi_elf, _m,
)
from test_verifier_stage16 import (
    IS_LINUX_X86, IS_MAC_ARM,
    OP_LDRB_MEM, OP_AND_REG, OP_AND_IMM, OP_SHR_IMM, OP_LEA_ADD,
    pack_stage16_proof_container,
    _pub_set_bit, _cert_le_const, _cert_ge_const, _cert_ldrb_bounds,
    _buf_pre_facts,
)
from test_verifier_stage17 import (
    OP_LDR_U32_MEM, TBUF16_MAGIC,
    _entry_reg_valid, _x86_reg_idx, _cert_ldr32_bounds,
    _build_call_bufs17_cert, _build_call_range_cert,
)
from test_verifier_stage18 import OP_SHL_IMM, _r_scale
from test_verifier_stage19 import (
    OP_STRB_MEM, OP_STR_U32_MEM, OP_CSEL,
    _norm_bufs19, build_expected_contract19,
    _decode_arm64_fn_s19, _decode_x86_fn_s19,
    _build_csel19_cert, _build_ct_write_subject, _build_mini_verifier_subject19,
)
from test_verifier_stage20 import (
    OP_STACK_STR, OP_STACK_LDR,
    _x86_ilen20, _decode_arm64_fn_s20, _decode_x86_fn_s20,
    _cert_disp_mem_bounds20, _pack_single_ode,
    _build_stack_disp_subject, _build_hash_eq_ct_subject, _build_adler32_subject,
)

STAGE21_SRC = os.path.join(VER, "verifier_stage21.ode")
SUBJ21_SRC = os.path.join(VER, "verifier_selfhost_subject21.ode")
EXPECTED_STAGE21_CONTRACT = "ej2igf7bqhqa7zj65yuis3hbvrltnptfyklvb6r4y5ltrcyuihbq"
EXPECTED_SUBJ21_CONTRACT = "7nusg46gm7asngvttkd2cbz3ia7ycetsutijejoztdb5b7ypcwfa"

OP_LDR_U64_MEM = 31
OP_STR_U64_MEM = 32
OP_MOV32 = 33
OP_MOVK = 34
OP_MOV64 = 35
OP_LEA_SUM_DISP = 36
OP_PUSH_CS = 37
OP_POP_CS = 38


def _cs_depth(cs):
    for i in range(6):
        if ((cs >> (i * 4)) & 0xF) == 0:
            return i
    return 6


def _cs_push(cs, r):
    d = _cs_depth(cs)
    assert d < 6 and 9 <= r <= 14
    return cs + (r << (d * 4))


def _cs_pop(cs, r):
    d = _cs_depth(cs)
    assert d >= 1 and ((cs >> ((d - 1) * 4)) & 0xF) == r
    return cs - (r << ((d - 1) * 4))


def _cert_mem_bounds21(facts, addr_r, base_r, len_r, disp, certs_buf, allow_dummy_oob=False):
    """Build Stage-21 64-bit bounds `(c_lo, c_hi)` for `[addr + disp, addr + disp + 8)`."""
    return _cert_disp_mem_bounds20(facts, addr_r, base_r, len_r, disp, 8, certs_buf, allow_dummy_oob=allow_dummy_oob)


def _decode_arm64_fn_s21(code, fn_off, rela_map, sym_to_fi):
    """Decode an AArch64 function body into Stage-21 `(op, a, b, imm)` records."""
    assert len(code) % 4 == 0
    insns = []
    n_calls = 0
    for wi in range(len(code) // 4):
        w = struct.unpack_from("<I", code, wi * 4)[0]
        top10 = w >> 22
        imm12 = (w >> 10) & 4095
        rn, rt = (w >> 5) & 31, w & 31
        if top10 == 996 and rn == 31 and 8 <= imm12 <= 23 and rt < 16:
            insns.extend([(OP_STACK_STR, rt, 0, imm12), (13, 0, 0, 0)])
        elif top10 == 997 and rn == 31 and 8 <= imm12 <= 23 and rt < 16:
            insns.extend([(OP_STACK_LDR, rt, 0, imm12), (13, 0, 0, 0)])
        elif top10 == 997 and rn < 16 and rt < 16 and imm12 <= 511:
            insns.extend([(OP_LDR_U64_MEM, rt, rn, imm12 * 8), (13, 0, 0, 0)])
        elif top10 == 996 and rn < 16 and rt < 16 and imm12 <= 511:
            insns.extend([(OP_STR_U64_MEM, rn, rt, imm12 * 8), (13, 0, 0, 0)])
        elif (w >> 21) == 336 and ((w >> 10) & 63) == 0 and rn == 31 and rt < 16 and ((w >> 16) & 31) < 16:
            insns.extend([(OP_MOV32, rt, (w >> 16) & 31, 0), (13, 0, 0, 0)])
        elif (w >> 23) == 485 and 1 <= ((w >> 21) & 3) <= 3 and rt < 16:
            insns.extend([(OP_MOVK, rt, (w >> 21) & 3, (w >> 5) & 65535), (13, 0, 0, 0)])
        else:
            one_ins, one_c = _decode_arm64_fn_s20(code[wi * 4:(wi + 1) * 4], fn_off + wi * 4, rela_map, sym_to_fi)
            for op, a, b, imm in one_ins:
                if op in (10, 11):
                    imm = 2 * wi + imm
                insns.append((op, a, b, imm))
            n_calls += one_c
    return insns, n_calls


def _x86_modrm_mem_len21(code, p, has_b, max_disp):
    n = len(code)
    if p >= n:
        return 0
    m = code[p]
    if m >= 192:
        return 0
    rm = m & 7
    mod = m >> 6
    has_sib = (rm == 4)
    if has_sib:
        if has_b == 0 or p + 1 >= n or code[p + 1] != 36:
            return 0
    off_d = 2 if has_sib else 1
    if mod == 0:
        return 0 if rm == 5 else off_d
    if mod == 1:
        if p + off_d >= n:
            return 0
        d = code[p + off_d]
        if d > 127 or (d == 0 and rm != 5):
            return 0
        return off_d + 1
    if p + off_d + 4 > n:
        return 0
    d = struct.unpack_from("<I", code, p + off_d)[0]
    if d < 1 or d > max_disp:
        return 0
    return off_d + 4


def _x86_ilen21(code, pc):
    n = len(code)
    if pc >= n:
        return 0
    b0 = code[pc]
    # 1. Callee-saved push/pop, large sub/add rsp imm32, 24-slot stack mov [rsp+disp]
    if b0 in (83, 85, 91, 93):
        return 1
    if b0 == 65 and pc + 2 <= n and ((84 <= code[pc + 1] <= 87) or (92 <= code[pc + 1] <= 95)):
        return 2
    if b0 == 72 and pc + 7 <= n and code[pc + 1] == 129 and code[pc + 2] in (236, 196):
        imm = struct.unpack_from("<I", code, pc + 3)[0]
        if 128 <= imm <= 1536 and (imm & 7) == 0:
            return 7
    if b0 in (72, 76) and pc + 4 <= n and code[pc + 1] in (137, 139) and (code[pc + 2] & 7) == 4 and code[pc + 3] == 36:
        m = code[pc + 2]
        if m < 64:
            return 4
        if m < 128 and pc + 5 <= n and 8 <= code[pc + 4] <= 120 and (code[pc + 4] & 7) == 0:
            return 5
        if m < 192 and pc + 8 <= n:
            d32 = struct.unpack_from("<I", code, pc + 4)[0]
            if 128 <= d32 <= 184 and (d32 & 7) == 0:
                return 8
    # 2. movabs imm64, shr r, 1, mov r32, r32, lea [base+idx+disp], add/sub/cmp rax, imm32
    if b0 in (72, 73) and pc + 10 <= n and 184 <= code[pc + 1] <= 191:
        return 10
    if b0 == 72 and pc + 6 <= n and code[pc + 1] in (5, 45, 61) and struct.unpack_from("<I", code, pc + 2)[0] < 2147483648:
        return 6
    if b0 in (72, 73) and pc + 3 <= n and code[pc + 1] == 209 and 232 <= code[pc + 2] <= 239:
        return 3
    if b0 == 137 and pc + 2 <= n and code[pc + 1] >= 192:
        return 2
    if b0 in (65, 68, 69) and pc + 3 <= n and code[pc + 1] == 137 and code[pc + 2] >= 192:
        return 3
    if 72 <= b0 <= 79 and pc + 5 <= n and code[pc + 1] == 141 and 64 <= code[pc + 2] < 192 and (code[pc + 2] & 7) == 4 and code[pc + 3] < 64:
        if code[pc + 2] < 128 and code[pc + 4] < 128:
            return 5
        if code[pc + 2] >= 128 and pc + 8 <= n and struct.unpack_from("<I", code, pc + 4)[0] <= 4095:
            return 8
    # 3. 64-bit / 32-bit / 8-bit ModRM+SIB memory ops
    if b0 in (72, 73, 76, 77) and pc + 3 <= n and code[pc + 1] in (137, 139):
        ml = _x86_modrm_mem_len21(code, pc + 2, b0 & 1, 4088)
        if ml > 0:
            return 2 + ml
    if b0 in (64, 65, 68, 69) and pc + 4 <= n and code[pc + 1] == 15 and code[pc + 2] == 182:
        ml = _x86_modrm_mem_len21(code, pc + 3, b0 & 1, 4095)
        if ml > 0:
            return 3 + ml
    if b0 == 15 and pc + 3 <= n and code[pc + 1] == 182:
        ml = _x86_modrm_mem_len21(code, pc + 2, 0, 4095)
        if ml > 0:
            return 2 + ml
    if b0 in (65, 68, 69) and pc + 3 <= n and code[pc + 1] in (136, 137, 139):
        ml = _x86_modrm_mem_len21(code, pc + 2, b0 & 1, 4095 if code[pc + 1] == 136 else 4092)
        if ml > 0:
            return 2 + ml
    if b0 in (136, 137, 139) and pc + 2 <= n and (b0 != 136 or ((code[pc + 1] >> 3) & 7) < 4):
        ml = _x86_modrm_mem_len21(code, pc + 1, 0, 4095 if b0 == 136 else 4092)
        if ml > 0:
            return 1 + ml
    return _x86_ilen20(code, pc)


def _decode_x86_modrm_mem21(code, p, l_rem, has_b, op, is_store, r_reg):
    m = code[p]
    base = _x86_reg_idx((has_b << 3) | (m & 7))
    off_d = 2 if (m & 7) == 4 else 1
    if m < 64:
        disp = 0
    elif m < 128:
        disp = code[p + off_d]
    else:
        disp = struct.unpack_from("<I", code, p + off_d)[0]
    return (op, base if is_store else r_reg, r_reg if is_store else base, disp)


def _decode_x86_fn_s21(code, fn_off, rela_map, sym_to_fi):
    """Decode an x86-64 function body into Stage-21 `(op, a, b, imm)` records."""
    pc = 0
    offs, lens = [], []
    while pc < len(code):
        l = _x86_ilen21(code, pc)
        assert 1 <= l <= len(code) - pc, f"x86 decode21 failed at pc={pc} l={l} bytes={code[pc:pc+10].hex()}"
        offs.append(pc)
        lens.append(l)
        pc += l
    off_to_idx = {o: i for i, o in enumerate(offs)}
    jcc8_map = {0x72: 0, 0x73: 1, 0x76: 2, 0x77: 3, 0x74: 4, 0x75: 5}
    jcc32_map = {0x82: 0, 0x83: 1, 0x86: 2, 0x87: 3, 0x84: 4, 0x85: 5}
    insns = []
    n_calls = 0
    for pc, l in zip(offs, lens):
        b0 = code[pc]
        if l == 2 and b0 == 0xEB:
            rel = struct.unpack_from("<b", code, pc + 1)[0]
            insns.append((11, 0, 0, off_to_idx[pc + 2 + rel]))
        elif l == 2 and b0 in jcc8_map:
            rel = struct.unpack_from("<b", code, pc + 1)[0]
            insns.append((10, jcc8_map[b0], 0, off_to_idx[pc + 2 + rel]))
        elif l == 5 and b0 == 0xE9:
            rel = struct.unpack_from("<i", code, pc + 1)[0]
            insns.append((11, 0, 0, off_to_idx[pc + 5 + rel]))
        elif l == 6 and b0 == 0x0F and code[pc + 1] in jcc32_map:
            rel = struct.unpack_from("<i", code, pc + 2)[0]
            insns.append((10, jcc32_map[code[pc + 1]], 0, off_to_idx[pc + 6 + rel]))
        elif l == 1 and b0 in (83, 85):
            insns.append((OP_PUSH_CS, 9 if b0 == 83 else 10, 0, 0))
        elif l == 1 and b0 in (91, 93):
            insns.append((OP_POP_CS, 9 if b0 == 91 else 10, 0, 0))
        elif l == 2 and b0 == 65 and 84 <= code[pc + 1] <= 87:
            insns.append((OP_PUSH_CS, code[pc + 1] - 73, 0, 0))
        elif l == 2 and b0 == 65 and 92 <= code[pc + 1] <= 95:
            insns.append((OP_POP_CS, code[pc + 1] - 81, 0, 0))
        elif l == 7 and b0 == 72 and code[pc + 1] == 129 and code[pc + 2] in (236, 196):
            insns.append((14 if code[pc + 2] == 236 else 15, 0, 0, struct.unpack_from("<I", code, pc + 3)[0]))
        elif l in (4, 5, 8) and b0 in (72, 76) and code[pc + 1] in (137, 139) and (code[pc + 2] & 7) == 4 and code[pc + 3] == 36:
            reg = _x86_reg_idx((8 if b0 == 76 else 0) + ((code[pc + 2] >> 3) & 7))
            slot = 0 if l == 4 else (code[pc + 4] // 8 if l == 5 else struct.unpack_from("<I", code, pc + 4)[0] // 8)
            insns.append((OP_STACK_STR if code[pc + 1] == 137 else OP_STACK_LDR, reg, 0, slot))
        elif l == 10 and b0 in (72, 73) and 184 <= code[pc + 1] <= 191:
            dst = _x86_reg_idx(((b0 & 1) << 3) + (code[pc + 1] - 184))
            lo, hi = struct.unpack_from("<II", code, pc + 2)
            insns.append((OP_MOV64, dst, hi, lo))
        elif l == 6 and b0 == 72 and code[pc + 1] in (5, 45, 61):
            op_imm = 4 if code[pc + 1] == 5 else (6 if code[pc + 1] == 45 else 9)
            insns.append((op_imm, 0, 0, struct.unpack_from("<I", code, pc + 2)[0]))
        elif l == 3 and b0 in (72, 73) and code[pc + 1] == 209 and 232 <= code[pc + 2] <= 239:
            insns.append((OP_SHR_IMM, _x86_reg_idx(((b0 & 1) << 3) + (code[pc + 2] - 232)), 0, 1))
        elif l == 2 and b0 == 137 and code[pc + 1] >= 192:
            insns.append((OP_MOV32, _x86_reg_idx(code[pc + 1] & 7), _x86_reg_idx((code[pc + 1] >> 3) & 7), 0))
        elif l == 3 and b0 in (65, 68, 69) and code[pc + 1] == 137 and code[pc + 2] >= 192:
            insns.append((OP_MOV32, _x86_reg_idx(((b0 & 1) << 3) + (code[pc + 2] & 7)),
                          _x86_reg_idx((((b0 >> 2) & 1) << 3) + ((code[pc + 2] >> 3) & 7)), 0))
        elif l in (5, 8) and 72 <= b0 <= 79 and code[pc + 1] == 141 and 64 <= code[pc + 2] < 192 and (code[pc + 2] & 7) == 4 and code[pc + 3] < 64:
            dst = _x86_reg_idx((((b0 >> 2) & 1) << 3) + ((code[pc + 2] >> 3) & 7))
            base = _x86_reg_idx(((b0 & 1) << 3) + (code[pc + 3] & 7))
            ix = _x86_reg_idx((((b0 >> 1) & 1) << 3) + ((code[pc + 3] >> 3) & 7))
            disp = code[pc + 4] if l == 5 else struct.unpack_from("<I", code, pc + 4)[0]
            insns.append((OP_LEA_SUM_DISP, dst + base * 16, ix, disp))
        elif b0 in (72, 73, 76, 77) and l >= 3 and code[pc + 1] in (137, 139) and code[pc + 2] < 192:
            rr = _x86_reg_idx((((b0 >> 2) & 1) << 3) + ((code[pc + 2] >> 3) & 7))
            insns.append(_decode_x86_modrm_mem21(code, pc + 2, l - 2, b0 & 1,
                         OP_LDR_U64_MEM if code[pc + 1] == 139 else OP_STR_U64_MEM, code[pc + 1] == 137, rr))
        elif b0 in (64, 65, 68, 69) and l >= 4 and code[pc + 1] == 15 and code[pc + 2] == 182 and code[pc + 3] < 192:
            rr = _x86_reg_idx((((b0 >> 2) & 1) << 3) + ((code[pc + 3] >> 3) & 7))
            insns.append(_decode_x86_modrm_mem21(code, pc + 3, l - 3, b0 & 1, OP_LDRB_MEM, False, rr))
        elif b0 == 15 and l >= 3 and code[pc + 1] == 182 and code[pc + 2] < 192:
            rr = _x86_reg_idx((code[pc + 2] >> 3) & 7)
            insns.append(_decode_x86_modrm_mem21(code, pc + 2, l - 2, 0, OP_LDRB_MEM, False, rr))
        elif b0 in (65, 68, 69) and l >= 3 and code[pc + 1] in (136, 137, 139) and code[pc + 2] < 192:
            b1 = code[pc + 1]
            rr = _x86_reg_idx((((b0 >> 2) & 1) << 3) + ((code[pc + 2] >> 3) & 7))
            op_m = OP_LDR_U32_MEM if b1 == 139 else (OP_STRB_MEM if b1 == 136 else OP_STR_U32_MEM)
            insns.append(_decode_x86_modrm_mem21(code, pc + 2, l - 2, b0 & 1, op_m, b1 != 139, rr))
        elif b0 in (136, 137, 139) and l >= 2 and code[pc + 1] < 192:
            rr = _x86_reg_idx((code[pc + 1] >> 3) & 7)
            op_m = OP_LDR_U32_MEM if b0 == 139 else (OP_STRB_MEM if b0 == 136 else OP_STR_U32_MEM)
            insns.append(_decode_x86_modrm_mem21(code, pc + 1, l - 1, 0, op_m, b0 != 139, rr))
        else:
            one_ins, one_c = _decode_x86_fn_s20(code[pc:pc + l], fn_off + pc, rela_map, sym_to_fi)
            insns.extend(one_ins)
            n_calls += one_c
    return insns, n_calls


def _build_stack_place21_cert(si_srows, si_facts, hi_srows, hi_sv, h_nv, sub_map, certs_buf):
    """Build Stage-21 `splace_off` table (24 x 16 B records) for a loop `place`."""
    from test_verifier_stage13 import _build_subst_item
    recs = bytearray(24 * 16)
    for k in range(24):
        if ((hi_sv >> k) & 1) == 0:
            continue
        sub_off, out_off, out_row, _ = _build_subst_item(hi_srows[k], sub_map, h_nv, certs_buf)
        if out_row == si_srows[k]:
            cpair = 0
        else:
            g_lo = _r_sub(out_row, si_srows[k]); g_lo[0] -= 1
            g_hi = _r_sub(si_srows[k], out_row); g_hi[0] -= 1
            c_lo = _append_aligned(certs_buf, _build_farkas_cert(si_facts, g_lo))
            c_hi = _append_aligned(certs_buf, _build_farkas_cert(si_facts, g_hi))
            cpair = _append_aligned(certs_buf, struct.pack("<II", c_lo, c_hi))
        struct.pack_into("<4I", recs, k * 16, sub_off, cpair, out_off, 0)
    return _append_aligned(certs_buf, bytes(recs))


def _build_fn_prog_states21(insns, fn_spec, all_specs, is_x86, certs_buf):
    """Build Stage-21 `(prog_bytes, states_bytes, tstates, sstates_or_None, cs_states_or_None, meta)`."""
    n_args = fn_spec["n_args"]
    pre_facts = fn_spec.get("pre_facts", [])
    want = fn_spec.get("want", [0] * 32)
    use_range = fn_spec.get("use_range_want", 0)
    wlo, whi = fn_spec.get("want_lo", 0), fn_spec.get("want_hi", 0)
    bufs = _norm_bufs19(fn_spec.get("bufs", []))
    bufs3 = [(bl, ll, bp) for (bl, ll, bp, _brw) in bufs]
    init_pub_mask = fn_spec["init_pub_mask"]
    places = fn_spec.get("places", {})
    ldrb_buf_idx = fn_spec.get("ldrb_buf_idx", {})
    ldr32_buf_idx = fn_spec.get("ldr32_buf_idx", {})
    ldr64_buf_idx = fn_spec.get("ldr64_buf_idx", {})
    strb_buf_idx = fn_spec.get("strb_buf_idx", {})
    str32_buf_idx = fn_spec.get("str32_buf_idx", {})
    str64_buf_idx = fn_spec.get("str64_buf_idx", {})
    csel_bounds = fn_spec.get("csel_bounds", {})
    call_buf_map = fn_spec.get("call_buf_map", {})
    and_hi_map = fn_spec.get("and_hi_map", {})
    shr_hi_map = fn_spec.get("shr_hi_map", {})
    mov32_exact = fn_spec.get("mov32_exact", set())
    allow_dummy_oob = fn_spec.get("allow_dummy_oob", False)
    use_stack = fn_spec.get(
        "use_stack_sidecar",
        any(op in (OP_STACK_STR, OP_STACK_LDR) for op, _, _, _ in insns),
    )
    use_cs = fn_spec.get(
        "use_cs_sidecar",
        is_x86 == 1 and any(op in (OP_PUSH_CS, OP_POP_CS) for op, _, _, _ in insns),
    )

    row_pool = [[0] * 32]
    def alloc_rows(rows):
        idx = len(row_pool)
        for r in rows:
            row_pool.append(list(r))
        return idx

    init_regs = [_r_var(k + 1) for k in range(16)]
    zero_srows = [[0] * 32 for _ in range(24)]
    zero_sri = alloc_rows(zero_srows)
    nodes, tstates, sstates, cs_states, visited_places, work = [], [], [], [], {}, []

    def add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                 sv=0, spub=0, srows=None, sri=None, cs=0,
                 is_pl=0, pl_off=0, meas_row=0, reg_row=None, fact_row=None):
        rr = alloc_rows(regs) if reg_row is None else reg_row
        frow = alloc_rows(facts) if (fact_row is None and facts) else (fact_row or 0)
        sr = zero_srows if srows is None else srows
        s_idx = (zero_sri if srows is None else alloc_rows(sr)) if sri is None else sri
        si = len(nodes)
        nodes.append({
            "pc": pc, "n_facts": len(facts), "reg_row": rr, "flags_row": fr,
            "fact_row": frow, "flags_valid": fv, "succ0": 0xFFFFFFFF, "succ1": 0xFFFFFFFF,
            "cert0": 0, "cert1": 0, "is_place": is_pl, "place_off": pl_off,
            "meas_row": meas_row, "frame_id": fid, "reg_valid": rv, "frame_mask": fm,
            "_regs": regs, "_facts": facts, "_pm": pm, "_fp": fp, "_nv": nv,
            "_sv": sv, "_spub": spub, "_srows": sr, "_sri": s_idx, "_cs": cs,
        })
        tstates.append([pm, fp, nv, 0])
        sstates.append([sv, spub, s_idx, 0])
        cs_states.append(cs)
        return si

    def step_to(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, cs,
                reg_row=None, fact_row=None):
        if pc in places:
            spec_p = places[pc]
            p_nv = spec_p["n_vars"]
            hi = visited_places.get(pc)
            is_back = hi is not None
            arr_si = add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                              sv, spub, srows, sri, cs, is_pl=1, reg_row=reg_row, fact_row=fact_row)
            if not is_back:
                h_regs, h_rv, h_pm = spec_p["head_regs"], spec_p["head_rv"], spec_p["head_pm"]
                p_invs, p_meas = spec_p["invs"], spec_p.get("meas_row", None)
                h_sv = spec_p.get("head_sv", 0)
                h_spub = spec_p.get("head_spub", 0)
                h_srows = spec_p.get("head_srows", zero_srows)
                if len(h_srows) < 24:
                    h_srows = list(h_srows) + [[0] * 32 for _ in range(24 - len(h_srows))]
                h_m_row = alloc_rows([p_meas]) if p_meas is not None else 0
                hi = add_node(pc, h_regs, p_invs, 0, 0, 0, h_rv, fm, h_pm, 0, max(16, p_nv),
                              h_sv, h_spub, h_srows, None if h_sv else zero_sri, cs, meas_row=h_m_row)
                nodes[hi]["frame_id"] = hi
                visited_places[pc] = hi
                work.append(hi)
            hi_nd = nodes[hi]
            nodes[arr_si]["succ0"] = hi
            h_nv = max(16, p_nv)
            s_rows = spec_p["subst_fn"](regs, facts, srows) if spec_p.get("subst_uses_stack") else spec_p["subst_fn"](regs, facts)
            sub_map = {k: (s_rows[k - 1] if k <= len(s_rows) else _r_var(k)) for k in range(1, h_nv + 1)}
            nodes[arr_si]["place_off"] = _build_place16_cert(
                regs, facts, hi_nd["_regs"], hi_nd["_facts"],
                spec_p.get("meas_row", None), hi_nd["reg_valid"],
                h_nv, sub_map, is_back, certs_buf,
            )
            if use_stack and hi_nd["_sv"] != 0:
                sstates[arr_si][3] = _build_stack_place21_cert(
                    srows, facts, hi_nd["_srows"], hi_nd["_sv"], h_nv, sub_map, certs_buf,
                )
            return arr_si
        si = add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                      sv, spub, srows, sri, cs, reg_row=reg_row, fact_row=fact_row)
        work.append(si)
        return si

    def expand(si, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, cs, rr, frow):
        nd = nodes[si]
        pc = nd["pc"]
        op, a, b, imm = insns[pc]
        if op == 13:
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, cs, reg_row=rr, fact_row=frow)
        elif op == 12:
            if use_range == 0:
                g0 = _r_sub(regs[0], want); g0[0] -= 1
                g1 = _r_sub(want, regs[0]); g1[0] -= 1
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g0))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g1))
            else:
                nd["cert0"] = _cert_ge_const(facts, regs[0], wlo, certs_buf)
                nd["cert1"] = _cert_le_const(facts, regs[0], whi, certs_buf)
        elif op in (1, 2, 3, 4, 5, 6):
            nregs = [list(r) for r in regs]
            if op == 1: nregs[a] = _r_const(imm); npb = 1
            elif op == 2: nregs[a] = list(regs[b]); npb = (pm >> b) & 1
            elif op == 3: nregs[a] = _r_add(regs[a], regs[b]); npb = ((pm >> a) & 1) & ((pm >> b) & 1)
            elif op == 4: nregs[a] = _r_add(regs[a], _r_const(imm)); npb = (pm >> a) & 1
            elif op == 5: nregs[a] = _r_sub(regs[a], regs[b]); npb = ((pm >> a) & 1) & ((pm >> b) & 1)
            else: nregs[a] = _r_sub(regs[a], _r_const(imm)); npb = (pm >> a) & 1
            if op in (3, 4, 5, 6):
                g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
                g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
                nfv, nfr, nfp = 0, 0, 0
            else:
                nfv, nfr, nfp = fv, fr, fp
            nd["succ0"] = step_to(pc + 1, nregs, facts, nfv, nfr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), nfp, nv, sv, spub, srows, sri, cs, fact_row=frow)
        elif op in (8, 9):
            fa = list(regs[a])
            fb = list(regs[b]) if op == 8 else _r_const(imm)
            nfr = alloc_rows([fa, fb])
            nfp = (((pm >> a) & 1) & ((pm >> b) & 1)) if op == 8 else ((pm >> a) & 1)
            nd["succ0"] = step_to(pc + 1, regs, facts, 1, nfr, fid, rv, fm, pm, nfp, nv, sv, spub, srows, sri, cs, reg_row=rr, fact_row=frow)
        elif op == 11:
            nd["succ0"] = step_to(imm, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, cs, reg_row=rr, fact_row=frow)
        elif op == 10:
            fa, fb = row_pool[fr], row_pool[fr + 1]
            prune_dead = fn_spec.get("prune_dead_jcc", False)
            for side, tgt_pc, s_key, c_key in ((0, imm, "succ0", "cert0"), (1, pc + 1, "succ1", "cert1")):
                g_rows, _ = _jcc_guard_rows(a, fa, fb, side)
                if prune_dead and a < 4:
                    opp_rows, _ = _jcc_guard_rows(a, fa, fb, 1 - side)
                    dead_goal = _r_neg(opp_rows[0])
                    dead_goal[0] -= 1
                    try:
                        c_dead = _append_aligned(certs_buf, _build_farkas_cert(facts, dead_goal))
                        nd[s_key] = 0xFFFFFFFF
                        nd[c_key] = c_dead
                        continue
                    except Exception:
                        pass
                nd[s_key] = step_to(
                    tgt_pc, regs, facts + g_rows, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, cs,
                    reg_row=rr, fact_row=(frow if not g_rows else None),
                )
                nd[c_key] = 0
        elif op == 14:
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nfm = (_cs_depth(cs) * 8 + imm) << 16
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, nfm, pm, fp if nfv else 0, nv, 0, 0, zero_srows, zero_sri, cs, reg_row=rr, fact_row=frow)
        elif op == 15:
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nfm = (_cs_depth(cs) * 8) << 16
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, nfm, pm, fp if nfv else 0, nv, 0, 0, zero_srows, zero_sri, cs, reg_row=rr, fact_row=frow)
        elif op in (16, 17):
            nfm = ((fm >> 16) << 16) | (imm << 4) | 1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, nfm, pm, fp, nv, sv, spub, srows, sri, cs, reg_row=rr, fact_row=frow)
        elif op == 18:
            cspec = all_specs[imm]
            ccm = cspec["clobber_mask"]
            cbufs3 = [(bl, ll, bp) for (bl, ll, bp, _brw) in _norm_bufs19(cspec.get("bufs", []))]
            nrv = (rv & (~ccm & 0xFFFF)) | 1
            npm = _pub_set_bit(pm & (~ccm & 0xFFFF), 0, cspec.get("ret_pub_req", 1))
            nfm = (((fm >> 16) << 16) | (((fm >> 4) & 0xFFF) << 4) | 2) if is_x86 == 0 else fm
            if cbufs3:
                tstates[si][3] = _build_call_bufs17_cert(
                    regs, init_regs, facts, bufs3, cbufs3, call_buf_map[pc], certs_buf,
                    allow_dummy_oob=allow_dummy_oob,
                )
            if not cspec.get("use_range_want", False):
                c_off, r_vec, _ = _build_call16_cert(regs, facts, cspec, is_x86, certs_buf)
                nd["place_off"] = c_off
                nregs = [list(r) for r in regs]; nregs[0] = r_vec
                nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, nrv, nfm, npm, 0, nv, sv, spub, srows, sri, cs, fact_row=frow)
            else:
                nd["place_off"] = _build_call_range_cert(regs, facts, cspec, is_x86, certs_buf, allow_dummy_oob=allow_dummy_oob)
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[0] = _r_var(v_new)
                nfacts = facts + [_r_ge(_r_var(v_new), _r_const(cspec["want_lo"])), _r_le(_r_var(v_new), _r_const(cspec["want_hi"]))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, nrv, nfm, npm, 0, v_new, sv, spub, srows, sri, cs)
        elif op in (OP_LDRB_MEM, OP_LDR_U32_MEM, OP_LDR_U64_MEM):
            bi = ldrb_buf_idx[pc] if op == OP_LDRB_MEM else (ldr32_buf_idx[pc] if op == OP_LDR_U32_MEM else ldr64_buf_idx[pc])
            bl, ll, bp, _brw = bufs[bi]
            tstates[si][3] = bi
            w = 1 if op == OP_LDRB_MEM else (4 if op == OP_LDR_U32_MEM else 8)
            if w == 8:
                c0, c1 = _cert_mem_bounds21(facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], imm, certs_buf, allow_dummy_oob=allow_dummy_oob)
            elif imm == 0:
                c0, c1 = (_cert_ldrb_bounds if w == 1 else _cert_ldr32_bounds)(facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], certs_buf)
            else:
                c0, c1 = _cert_disp_mem_bounds20(facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], imm, w, certs_buf, allow_dummy_oob=allow_dummy_oob)
            hi_v = 255 if w == 1 else (4294967295 if w == 4 else ((1 << 64) - 1))
            nd["cert0"], nd["cert1"] = c0, c1
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi_v))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, bp), 0, v_new, sv, spub, srows, sri, cs)
        elif op in (OP_STRB_MEM, OP_STR_U32_MEM, OP_STR_U64_MEM):
            bi = strb_buf_idx[pc] if op == OP_STRB_MEM else (str32_buf_idx[pc] if op == OP_STR_U32_MEM else str64_buf_idx[pc])
            bl, ll, _bp, _brw = bufs[bi]
            tstates[si][3] = bi
            w = 1 if op == OP_STRB_MEM else (4 if op == OP_STR_U32_MEM else 8)
            if w == 8:
                c0, c1 = _cert_mem_bounds21(facts, regs[a], init_regs[bl - 1], init_regs[ll - 1], imm, certs_buf, allow_dummy_oob=allow_dummy_oob)
            elif imm == 0:
                c0, c1 = (_cert_ldrb_bounds if w == 1 else _cert_ldr32_bounds)(facts, regs[a], init_regs[bl - 1], init_regs[ll - 1], certs_buf)
            else:
                c0, c1 = _cert_disp_mem_bounds20(facts, regs[a], init_regs[bl - 1], init_regs[ll - 1], imm, w, certs_buf, allow_dummy_oob=allow_dummy_oob)
            nd["cert0"], nd["cert1"] = c0, c1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, cs, reg_row=rr, fact_row=frow)
        elif op == OP_CSEL:
            rf = imm >> 4
            lo_row, hi_row = csel_bounds[pc]
            nd["place_off"] = _build_csel19_cert(facts, regs[b], regs[rf], lo_row, hi_row, certs_buf, allow_dummy=allow_dummy_oob)
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_sub(_r_var(v_new), lo_row), _r_sub(hi_row, _r_var(v_new))]
            dst_p = 1 if (fp == 1 and ((pm >> b) & 1) == 1 and ((pm >> rf) & 1) == 1) else 0
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, dst_p), fp, v_new, sv, spub, srows, sri, cs)
        elif op == OP_STACK_STR:
            nsrows = [list(r) for r in srows]; nsrows[imm] = list(regs[a])
            nsv = sv | (1 << imm)
            nspub = _pub_set_bit(spub, imm, (pm >> a) & 1)
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, nsv, nspub, nsrows, None, cs, reg_row=rr, fact_row=frow)
        elif op == OP_STACK_LDR:
            nregs = [list(r) for r in regs]; nregs[a] = list(srows[imm])
            npm = _pub_set_bit(pm, a, (spub >> imm) & 1)
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, npm, fp, nv, sv, spub, srows, sri, cs, fact_row=frow)
        elif op == OP_MOV32:
            npm = _pub_set_bit(pm, a, (pm >> b) & 1)
            if pc in mov32_exact:
                g_lo = _r_neg(regs[b]); g_lo[0] -= 1
                g_hi = list(regs[b]); g_hi[0] -= (1 << 32)
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
                nregs = [list(r) for r in regs]; nregs[a] = list(regs[b])
                nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, npm, fp, nv, sv, spub, srows, sri, cs, fact_row=frow)
            else:
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
                nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(4294967295))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv | (1 << a), fm, npm, 0, v_new, sv, spub, srows, sri, cs)
        elif op == OP_MOVK:
            nregs = [list(r) for r in regs]
            nregs[a] = _r_add(regs[a], _r_const(imm << (b * 16)))
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv, fm, pm, fp, nv, sv, spub, srows, sri, cs, fact_row=frow)
        elif op == OP_MOV64:
            nregs = [list(r) for r in regs]
            nregs[a] = _r_const(imm + (b << 32))
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, 1), fp, nv, sv, spub, srows, sri, cs, fact_row=frow)
        elif op == OP_LEA_SUM_DISP:
            dst, base_r = a & 15, a >> 4
            nregs = [list(r) for r in regs]
            nregs[dst] = _r_add(_r_add(regs[base_r], regs[b]), _r_const(imm))
            g_lo = _r_neg(nregs[dst]); g_lo[0] -= 1
            g_hi = list(nregs[dst]); g_hi[0] -= (1 << 64)
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            npb = ((pm >> base_r) & 1) & ((pm >> b) & 1)
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << dst), fm, _pub_set_bit(pm, dst, npb), fp, nv, sv, spub, srows, sri, cs, fact_row=frow)
        elif op == OP_PUSH_CS:
            ncs = _cs_push(cs, a)
            nfm = (_cs_depth(ncs) * 8) << 16
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, nfm, pm, fp, nv, sv, spub, srows, sri, ncs, reg_row=rr, fact_row=frow)
        elif op == OP_POP_CS:
            ncs = _cs_pop(cs, a)
            nfm = (_cs_depth(ncs) * 8) << 16
            nrv = rv & ~(1 << a)
            npm = _pub_set_bit(pm, a, 0)
            nregs = [list(r) for r in regs]
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, nrv, nfm, npm, fp, nv, sv, spub, srows, sri, ncs, fact_row=frow)
        elif op in (OP_AND_REG, OP_AND_IMM, OP_SHR_IMM, OP_LEA_ADD, OP_SHL_IMM):
            if op == OP_AND_REG:
                hi = and_hi_map.get(pc, regs[b][0] if all(v == 0 for v in regs[b][1:]) else 255)
                tstates[si][3] = hi
                nd["cert0"] = _cert_ge_const(facts, regs[b], 0, certs_buf)
                nd["cert1"] = _cert_le_const(facts, regs[b], hi, certs_buf)
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
                nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi))]
                npb = ((pm >> a) & 1) & ((pm >> b) & 1)
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, _pub_set_bit(pm, a, npb), 0, v_new, sv, spub, srows, sri, cs)
            elif op == OP_AND_IMM:
                tstates[si][3] = imm
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
                nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(imm))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new, sv, spub, srows, sri, cs)
            elif op == OP_SHR_IMM:
                hi = shr_hi_map[pc]
                tstates[si][3] = hi
                nd["cert0"] = _cert_ge_const(facts, regs[a], 0, certs_buf)
                nd["cert1"] = _cert_le_const(facts, regs[a], hi, certs_buf)
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
                nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi >> imm))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new, sv, spub, srows, sri, cs)
            elif op == OP_LEA_ADD:
                nregs = [list(r) for r in regs]; nregs[a] = _r_add(regs[b], regs[imm])
                g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
                g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
                npb = ((pm >> b) & 1) & ((pm >> imm) & 1)
                nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), fp, nv, sv, spub, srows, sri, cs, fact_row=frow)
            else:
                nregs = [list(r) for r in regs]; nregs[a] = _r_scale(regs[b], 1 << imm)
                g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
                g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
                nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
                nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
                npb = (pm >> b) & 1
                nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), 0, nv, sv, spub, srows, sri, cs, fact_row=frow)
        else:
            raise AssertionError(f"Unexpected op {op} at pc={pc}")

    init_rv = _entry_reg_valid(n_args, is_x86)
    step_to(0, init_regs, list(pre_facts), 0, 0, 0, init_rv, 0, init_pub_mask, 0, 16, 0, 0, zero_srows, zero_sri, 0)
    while work:
        wsi = work.pop(0)
        wnd = nodes[wsi]
        expand(wsi, wnd["_regs"], wnd["_facts"], wnd["flags_valid"], wnd["flags_row"],
               wnd["frame_id"], wnd["reg_valid"], wnd["frame_mask"],
               wnd["_pm"], wnd["_fp"], wnd["_nv"],
               wnd["_sv"], wnd["_spub"], wnd["_srows"], wnd["_sri"], wnd["_cs"],
               wnd["reg_row"], wnd["fact_row"])

    n_insns, n_states, n_pre = len(insns), len(nodes), len(pre_facts)
    rows_off = n_states * 64
    want_off = 32 + n_insns * 16
    pre_off = want_off + 512
    prog_buf = bytearray(struct.pack("<IIIIIIII", n_insns, n_args, n_pre, n_states, want_off, pre_off, rows_off, 0))
    for op, a, b, imm in insns:
        prog_buf += struct.pack("<IIII", op, a, b, imm)
    prog_buf += _enc_row95(want)
    for pf in pre_facts:
        prog_buf += _enc_row95(pf)
    states_buf = bytearray()
    for nd in nodes:
        states_buf += struct.pack(
            "<IIIIIIIIIIIIIIII",
            nd["pc"], nd["n_facts"], nd["reg_row"], nd["flags_row"],
            nd["fact_row"], nd["flags_valid"], nd["succ0"], nd["succ1"],
            nd["cert0"], nd["cert1"], nd["is_place"], nd["place_off"],
            nd["meas_row"], nd["frame_id"], nd["reg_valid"], nd["frame_mask"],
        )
    for r in row_pool:
        states_buf += _enc_row95(r)
    return bytes(prog_buf), bytes(states_buf), tstates, (sstates if use_stack else None), (cs_states if use_cs else None), {
        "nodes": nodes, "tstates": tstates,
        "sstates": sstates if use_stack else None,
        "cs_states": cs_states if use_cs else None,
        "insns": insns,
    }


def build_stage21_module_bundle(elf_bytes, fn_specs, is_x86):
    """Build Stage-21 `(bundle_bytes, certs_bytes, tbuf_bytes, meta)` for an ELF64 `.o`."""
    parsed = ode_audit.parse_elf64(elf_bytes)
    text_sec = parsed["by_name"][".text"][0]
    text_data = elf_bytes[text_sec["offset"]:text_sec["offset"] + text_sec["size"]]
    text_shndx = text_sec["idx"]
    symtab_shndx = parsed["by_name"][".symtab"][0]["idx"]
    rela_secs = parsed["by_name"].get(".rela.text") or []
    rela_shndx = rela_secs[0]["idx"] if rela_secs else 0

    rela_map = {}
    if rela_secs:
        rsec = rela_secs[0]
        rdata = elf_bytes[rsec["offset"]:rsec["offset"] + rsec["size"]]
        for off in range(0, len(rdata), 24):
            r_off, r_info, r_add = struct.unpack_from("<QQq", rdata, off)
            rela_map[r_off] = (r_info >> 32, r_info & 0xFFFFFFFF, r_add)

    sym_by_name = {sym["name"]: (idx, sym) for idx, sym in enumerate(parsed["symbols"]) if sym["name"]}
    sym_to_fi = {sym_by_name[sp["sym_name"]][0]: fi for fi, sp in enumerate(fn_specs)}

    certs_buf = bytearray(16)
    fn_entries, fn_metas = [], []
    for fi, sp in enumerate(fn_specs):
        sym_idx, sym = sym_by_name[sp["sym_name"]]
        fn_off, fn_sz = sym["value"], sym["size"]
        fn_code = text_data[fn_off:fn_off + fn_sz]
        insns, n_calls = (
            _decode_x86_fn_s21(fn_code, fn_off, rela_map, sym_to_fi)
            if is_x86 else
            _decode_arm64_fn_s21(fn_code, fn_off, rela_map, sym_to_fi)
        )
        sp["_insns"] = insns
        if "build_places" in sp:
            sp["places"] = sp["build_places"](insns)
        prog_b, states_b, tstates, sstates, cs_states, fmeta = _build_fn_prog_states21(insns, sp, fn_specs, is_x86, certs_buf)
        fn_entries.append((sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, tstates, sstates, cs_states))
        fn_metas.append(fmeta)

    n_fns = len(fn_entries)
    tbl_off = 32
    bundle = bytearray(tbl_off + n_fns * 64)
    struct.pack_into("<8I", bundle, 0, n_fns, text_shndx, symtab_shndx, rela_shndx, tbl_off, 0, 0, 0)
    for fi, (sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, _, _, _) in enumerate(fn_entries):
        nb = sp["sym_name"].encode("ascii")
        n_off = _append_aligned(bundle, nb)
        p_off = _append_aligned(bundle, prog_b)
        s_off = _append_aligned(bundle, states_b)
        struct.pack_into(
            "<16I", bundle, tbl_off + fi * 64,
            sym_idx, n_off, len(nb), fn_off, fn_sz,
            p_off, len(prog_b), s_off, len(states_b),
            sp["n_args"], 0, sp["clobber_mask"], n_calls, 0, 0, 0,
        )

    t_tbl_off = 16
    tbuf = bytearray(t_tbl_off + n_fns * 64)
    any_cs = any(e[9] is not None for e in fn_entries)
    cs_tbl_off = 0
    if any_cs:
        cs_tbl_off = _append_aligned(tbuf, bytearray(n_fns * 4))
    struct.pack_into("<4I", tbuf, 0, TBUF16_MAGIC, n_fns, t_tbl_off, cs_tbl_off)
    t_offs = []
    for fi, (sp, _, _, _, _, _, _, tstates, sstates, cs_states) in enumerate(fn_entries):
        st_bytes = b"".join(struct.pack("<4I", *ts) for ts in tstates)
        st_off = _append_aligned(tbuf, st_bytes)
        ss_off = 0
        if sstates is not None:
            ss_bytes = b"".join(struct.pack("<4I", *ss) for ss in sstates)
            ss_off = _append_aligned(tbuf, ss_bytes)
        cs_off = 0
        if cs_states is not None:
            cs_bytes = b"".join(struct.pack("<I", c) for c in cs_states)
            cs_off = _append_aligned(tbuf, cs_bytes)
            struct.pack_into("<I", tbuf, cs_tbl_off + fi * 4, cs_off)
        bufs = _norm_bufs19(sp.get("bufs", []))
        use_r = 1 if sp.get("use_range_want", False) else 0
        wlo = sp.get("want_lo", 0)
        whi = sp.get("want_hi", 0)
        desc = bytearray(64)
        struct.pack_into("<8I", desc, 0, sp["init_pub_mask"], sp.get("ret_pub_req", 1),
                         len(bufs), st_off, use_r, wlo, whi, ss_off)
        for bi, (bl, ll, bp, brw) in enumerate(bufs):
            struct.pack_into("<4H", desc, 32 + bi * 8, bl, ll, bp, brw)
        tbuf[t_tbl_off + fi * 64:t_tbl_off + (fi + 1) * 64] = desc
        t_offs.append((st_off, ss_off, cs_off))
    return bytes(bundle), bytes(certs_buf), bytes(tbuf), {
        "fn_metas": fn_metas, "fn_entries": fn_entries, "t_offs": t_offs, "cs_tbl_off": cs_tbl_off,
    }


def _build_selfhost21_subject(is_x86, tmpdir, allow_dummy_oob=False, pre_out_len=16, pre_n_max=4096):
    """Build Stage-21 proof + `ExpectedContract` for real compiled `selfhost_probe21`."""
    arch = "x86_64" if is_x86 else "arm64"
    elf, sym = _pack_single_ode(SUBJ21_SRC, "selfhost_probe21", arch, tmpdir)
    bo, lo, bh, nh, voff = (2, 3, 4, 5, 6) if is_x86 else (1, 2, 3, 4, 5)
    pre = (
        _buf_pre_facts(bo, lo) + _buf_pre_facts(bh, nh)
        + [
            _r_ge(_r_var(lo), _r_const(pre_out_len)), _r_le(_r_var(lo), _r_const(pre_out_len)),
            _r_ge(_r_var(nh), _r_const(0)), _r_le(_r_var(nh), _r_const(pre_n_max)),
            _r_ge(_r_var(voff), _r_const(0)), _r_le(_r_var(voff), _r_const(64)),
        ]
    )
    pub = _m(bo - 1, lo - 1, bh - 1, nh - 1, voff - 1)
    bufs = [(bo, lo, 1, 1), (bh, nh, 1, 0)]
    # On x86-64, selfhost_probe21 saves/restores rbx (reg 9) via push/pop rbx!
    # Bob's ExpectedContract still expects ONLY caller-saved clobbers (< 512).
    fn_cm = _m(0, 2, 3, 4, 5, 6, 7, 8, 9) if is_x86 else _m(0, 5, 6, 7, 8, 9, 10, 11, 12, 13)
    exp_cm = (fn_cm & 511) if is_x86 else fn_cm
    sp = {
        "sym_name": sym, "n_args": 5, "clobber_mask": fn_cm,
        "init_pub_mask": pub, "ret_pub_req": 1, "bufs": bufs,
        "use_range_want": True, "want_lo": 0, "want_hi": 4, "pre_facts": pre,
        "use_stack_sidecar": True, "use_cs_sidecar": is_x86 == 1,
        "allow_dummy_oob": allow_dummy_oob,
    }
    def _cfg(insns):
        sp["ldrb_buf_idx"] = {i: 1 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        sp["ldr32_buf_idx"] = {i: 1 for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM}
        sp["ldr64_buf_idx"] = {i: 1 for i, x in enumerate(insns) if x[0] == OP_LDR_U64_MEM}
        sp["str64_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_STR_U64_MEM}
        sp["shr_hi_map"] = {i: 255 for i, x in enumerate(insns) if x[0] == OP_SHR_IMM}
        sp["and_hi_map"] = {i: 255 for i, x in enumerate(insns) if x[0] == OP_AND_REG}
        return {}
    sp["build_places"] = _cfg
    bundle, certs, tbuf, meta = build_stage21_module_bundle(elf, [sp], is_x86)
    expect = build_expected_contract19(
        is_x86, sym, 5, exp_cm, pub, 1, bufs, 1, 0, 4, [0] * 32, pre,
    )
    return elf, bundle, certs, tbuf, expect, meta


def _build_stage21_mutants(is_x86, tmpdir, elf, bundle, certs, tbuf, expect, meta):
    """Build targeted Stage-21 adversarial mutants; every single one MUST return 0."""
    muts = []
    fmeta = meta["fn_metas"][0]
    nodes, insns = fmeta["nodes"], fmeta["insns"]
    sstates, cs_states = fmeta["sstates"], fmeta["cs_states"]
    st_off, ss_off, cs_off = meta["t_offs"][0]
    tbl_off = struct.unpack_from("<I", bundle, 16)[0]
    p_off = struct.unpack_from("<I", bundle, tbl_off + 20)[0]
    s_off = struct.unpack_from("<I", bundle, tbl_off + 28)[0]
    rows_off = struct.unpack_from("<I", bundle, p_off + 24)[0]
    td_off = struct.unpack_from("<I", tbuf, 8)[0]

    def add_mut(name, m_elf=None, m_b=None, m_c=None, m_t=None, m_x=None):
        pf = pack_stage16_proof_container(
            bundle if m_b is None else bytes(m_b),
            certs if m_c is None else bytes(m_c),
            tbuf if m_t is None else bytes(m_t),
        )
        muts.append((name, elf if m_elf is None else bytes(m_elf), pf, expect if m_x is None else bytes(m_x), 0))

    def find_state(op, pred=lambda imm, nd: True):
        for si, nd in enumerate(nodes):
            if nd["is_place"] == 0 and insns[nd["pc"]][0] == op and pred(insns[nd["pc"]][3], nd):
                return si
        raise AssertionError(f"no state found for op={op} (is_x86={is_x86})")

    # 1-2. Tight 1-byte OOB on 64-bit store (out_len=15 < 8+8) & ro-buf store
    e1, b1, c1, t1, x1, _ = _build_selfhost21_subject(is_x86, tmpdir, allow_dummy_oob=True, pre_out_len=15)
    add_mut("str64_oob_by_1", e1, b1, c1, t1, x1)

    mt, mx = bytearray(tbuf), bytearray(expect)
    struct.pack_into("<H", mt, td_off + 32 + 6, 0)
    struct.pack_into("<H", mx, 64 + 6, 0)
    add_mut("str64_ro_buf", m_t=mt, m_x=mx)

    # 3-6. OP_LDR_U64_MEM & OP_STR_U64_MEM cert & trace-policy mutants
    si_l64 = find_state(OP_LDR_U64_MEM, lambda d, _: d == 24)
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_l64 * 64 + 32, 0)
    add_mut("ldr64_bad_cert0", m_b=mb)
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_l64 * 64 + 36, 0)
    add_mut("ldr64_bad_cert1", m_b=mb)

    mt = bytearray(tbuf); struct.pack_into("<I", mt, st_off + si_l64 * 16, 0)
    add_mut("ldr64_non_trace_addr", m_t=mt)

    si_s64 = find_state(OP_STR_U64_MEM, lambda d, _: d == 8)
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_s64 * 64 + 36, 0)
    add_mut("str64_bad_cert1", m_b=mb)
    mt = bytearray(tbuf); struct.pack_into("<I", mt, st_off + si_s64 * 16, 0)
    add_mut("str64_non_trace_addr", m_t=mt)

    # 7-11. High stack slots k=8, 9 (24-slot sidecar): missing sidecar, OOB frame, empty slot, row tamper, launder
    mt = bytearray(tbuf); struct.pack_into("<I", mt, td_off + 28, 0)
    add_mut("stack24_no_sidecar", m_t=mt)

    si_s9 = find_state(OP_STACK_STR, lambda k, _: k == 9)
    succ_s9 = nodes[si_s9]["succ0"]
    mb = bytearray(bundle)
    # Shrink sp_delta so (9+1)*8 + cs_dep*8 > sp_delta (on x86 cs_dep=1 -> needs 88, set 80! on arm64 needs 80, set 72!)
    bad_sp = 80 if is_x86 else 72
    struct.pack_into("<I", mb, s_off + si_s9 * 64 + 60, bad_sp << 16)
    add_mut("stack24_slot9_oob_with_cs_margin", m_b=mb)

    mb = bytearray(bundle)
    srb_s9 = s_off + rows_off + (sstates[succ_s9][2] + 9) * 512
    mb[srb_s9] ^= 1
    add_mut("stack24_slot9_corrupt_row", m_b=mb)

    mb = bytearray(bundle)
    srb_s8 = s_off + rows_off + (sstates[succ_s9][2] + 8) * 512
    mb[srb_s8] ^= 1
    add_mut("stack24_slot8_frame_clobber", m_b=mb)

    si_l9 = find_state(OP_STACK_LDR, lambda k, _: k == 9)
    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, ss_off + si_l9 * 16, sstates[si_l9][0] & ~(1 << 9))
    add_mut("stack24_slot9_uninit_ldr", m_t=mt)

    # 12-16. Architecture-specific new ops: x86-64 (MOV64, LEA_SUM_DISP, PUSH_CS/POP_CS) vs arm64 (MOVK, cs_off rejected)
    if is_x86:
        si_m64 = find_state(OP_MOV64)
        succ_m64 = nodes[si_m64]["succ0"]
        dst_m64 = insns[nodes[si_m64]["pc"]][1]
        mb = bytearray(bundle)
        r_off = s_off + rows_off + (nodes[succ_m64]["reg_row"] + dst_m64) * 512
        mb[r_off] ^= 1
        add_mut("mov64_wrong_const", m_b=mb)

        si_lea = find_state(OP_LEA_SUM_DISP)
        mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_lea * 64 + 32, 0)
        add_mut("lea_disp_bad_cert0", m_b=mb)
        mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_lea * 64 + 36, 0)
        add_mut("lea_disp_bad_cert1", m_b=mb)
        succ_lea = nodes[si_lea]["succ0"]
        dst_lea = insns[nodes[si_lea]["pc"]][1] & 15
        mb = bytearray(bundle)
        r_off = s_off + rows_off + (nodes[succ_lea]["reg_row"] + dst_lea) * 512
        mb[r_off] ^= 1
        add_mut("lea_disp_wrong_sum", m_b=mb)

        # Callee-saved register frame attacks on x86-64
        si_push = find_state(OP_PUSH_CS)
        succ_push = nodes[si_push]["succ0"]
        mt = bytearray(tbuf); struct.pack_into("<I", mt, cs_off + succ_push * 4, 0)
        add_mut("cs_push_drop_stack", m_t=mt)
        mt = bytearray(tbuf); struct.pack_into("<I", mt, cs_off + si_push * 4, 9)
        add_mut("cs_entry_nonzero_stack", m_t=mt)

        si_pop = find_state(OP_POP_CS)
        mt = bytearray(tbuf); struct.pack_into("<I", mt, cs_off + si_pop * 4, 10)
        add_mut("cs_pop_lifo_mismatch", m_t=mt)
        succ_pop = nodes[si_pop]["succ0"]
        mt = bytearray(tbuf); struct.pack_into("<I", mt, cs_off + succ_pop * 4, 9)
        add_mut("cs_ret_nonempty_stack", m_t=mt)

        # Write to callee-saved rbx (reg 9) before push
        si_w9 = find_state(OP_STACK_LDR, lambda _k, nd: insns[nd["pc"]][1] == 9)
        mt = bytearray(tbuf); struct.pack_into("<I", mt, cs_off + si_w9 * 4, 0)
        add_mut("cs_unsaved_write_rbx", m_t=mt)

        # Export callee-saved clobber WITHOUT cs_tbl_off -> must fail s16.expect16_hdr_ok
        mt = bytearray(tbuf); struct.pack_into("<I", mt, 12, 0)
        add_mut("cs_clobber_without_cs_table", m_t=mt)

        # Tamper caller-saved clobber mask above Bob's ExpectedContract
        mx = bytearray(expect); struct.pack_into("<I", mx, 12, 1)
        add_mut("cs_expect_caller_cm_tamper", m_x=mx)
    else:
        si_mk = find_state(OP_MOVK)
        succ_mk = nodes[si_mk]["succ0"]
        dst_mk = insns[nodes[si_mk]["pc"]][1]
        mb = bytearray(bundle)
        r_off = s_off + rows_off + (nodes[succ_mk]["reg_row"] + dst_mk) * 512
        mb[r_off] ^= 1
        add_mut("movk_wrong_const", m_b=mb)

        # Prior register value violating const_row_lt21 (set non-zero var coeff)
        mb = bytearray(bundle)
        r_prev = s_off + rows_off + (nodes[si_mk]["reg_row"] + dst_mk) * 512
        mb[r_prev + 16] = 1
        add_mut("movk_non_const_prior", m_b=mb)

        # Setting cs_tbl_off on ARM64 must be rejected!
        mt = bytearray(tbuf)
        cs_fake_off = _append_aligned(mt, struct.pack("<I", 0))
        struct.pack_into("<I", mt, 12, cs_fake_off)
        add_mut("arm64_cs_table_forbidden", m_t=mt)

    # ELF .text byte tamper
    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    melf = bytearray(elf)
    melf[tsec["offset"] + tsec["size"] - 8] ^= 0x04
    add_mut("elf_text_tamper", m_elf=melf)
    return muts


_MOV32_SUBJECT_ODE = """
fn v_mov32_probe(a: number, b: number) -> u64
    requires a <= 1000, b <= 8589934591
    returns a + ((b % 4294967296) & 255) below 1256
    trace depends on a
{
    let lo: u64 := a & 4294967295
    let clipped: u64 := b & 4294967295
    return lo + (clipped & 255)
}
"""


def _build_mov32_subject(is_x86, tmpdir):
    """Build Stage-21 positive + mutant cases exercising BOTH exact and range `OP_MOV32`."""
    arch = "x86_64" if is_x86 else "arm64"
    src_p = os.path.join(tmpdir, f"mov32_probe_{arch}.ode")
    with open(src_p, "w", encoding="utf-8") as f:
        f.write(_MOV32_SUBJECT_ODE)
    elf, sym = _pack_single_ode(src_p, "v_mov32_probe", arch, tmpdir)
    va, vb = (2, 3) if is_x86 else (1, 2)
    pre = [
        _r_ge(_r_var(va), _r_const(0)), _r_le(_r_var(va), _r_const(1000)),
        _r_ge(_r_var(vb), _r_const(0)), _r_le(_r_var(vb), _r_const(8589934591)),
    ]
    pub = _m(va - 1)  # `a` may show in trace; `b` kept out of trace -> result kept out of trace
    cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8) if is_x86 else _m(0, 8, 9, 10, 11, 12, 13)
    sp = {
        "sym_name": sym, "n_args": 2, "clobber_mask": cm,
        "init_pub_mask": pub, "ret_pub_req": 0, "bufs": [],
        "use_range_want": True, "want_lo": 0, "want_hi": 1255, "pre_facts": pre,
    }
    def _cfg(insns):
        m32_pcs = [i for i, x in enumerate(insns) if x[0] == OP_MOV32]
        assert len(m32_pcs) >= 2, f"expected >=2 OP_MOV32 insns on {arch}, got {insns}"
        # First OP_MOV32 (`a & 0xFFFFFFFF`) uses exact mode (`cert0!=0, cert1!=0`);
        # second (`b & 0xFFFFFFFF`) uses range mode (`cert0==0, cert1==0`).
        sp["mov32_exact"] = {m32_pcs[0]}
        return {}
    sp["build_places"] = _cfg
    bundle, certs, tbuf, meta = build_stage21_module_bundle(elf, [sp], is_x86)
    expect = build_expected_contract19(
        is_x86, sym, 2, cm, pub, 0, [], 1, 0, 1255, [0] * 32, pre,
    )
    pf = pack_stage16_proof_container(bundle, certs, tbuf)

    # Targeted OP_MOV32 mutants (exact cert0/cert1 missing, range trace launder)
    fmeta = meta["fn_metas"][0]
    nodes, insns = fmeta["nodes"], fmeta["insns"]
    st_off = meta["t_offs"][0][0]
    tbl_off = struct.unpack_from("<I", bundle, 16)[0]
    s_off = struct.unpack_from("<I", bundle, tbl_off + 28)[0]
    m32_sis = [si for si, nd in enumerate(nodes) if nd["is_place"] == 0 and insns[nd["pc"]][0] == OP_MOV32]
    si_exact, si_range = m32_sis[0], m32_sis[1]
    muts = []
    # Exact path: missing cert1 (cert0!=0, cert1==0) must be rejected
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_exact * 64 + 36, 0)
    muts.append(("mov32_exact_half_cert", elf, pack_stage16_proof_container(bytes(mb), certs, tbuf), expect, 0))
    # Exact path: bogus cert1 offset must fail Farkas
    mb = bytearray(bundle); struct.pack_into("<I", mb, s_off + si_exact * 64 + 36, 16)
    muts.append(("mov32_exact_bad_cert1", elf, pack_stage16_proof_container(bytes(mb), certs, tbuf), expect, 0))
    # Range path: launder non-trace `b` into trace bit of destination register
    succ_r = nodes[si_range]["succ0"]
    dst_r = insns[nodes[si_range]["pc"]][1]
    mt = bytearray(tbuf)
    struct.pack_into("<I", mt, st_off + succ_r * 16, fmeta["tstates"][succ_r][0] | (1 << dst_r))
    muts.append(("mov32_range_launder_pm", elf, pack_stage16_proof_container(bundle, certs, bytes(mt)), expect, 0))
    return elf, pf, expect, muts


def _scan_x86_elf_decode21(elf_path):
    """Scan every function in an x86-64 ELF64 `.o` using Stage 21's exact length decoder."""
    with open(elf_path, "rb") as f:
        elf = f.read()
    parsed = ode_audit.parse_elf64(elf)
    tsec = parsed["by_name"][".text"][0]
    text = elf[tsec["offset"]:tsec["offset"] + tsec["size"]]
    fns = [s for s in parsed["symbols"] if s["shndx"] == tsec["idx"] and s["size"] > 0]
    ok_fns, tot_insns, misses = 0, 0, []
    for sym in fns:
        code = text[sym["value"]:sym["value"] + sym["size"]]
        pc = 0
        fn_ok = True
        while pc < len(code):
            l = _x86_ilen21(code, pc)
            if l <= 0 or pc + l > len(code):
                misses.append((sym["name"], pc, code[pc:pc + 10].hex()))
                fn_ok = False
                break
            pc += l
            tot_insns += 1
        if fn_ok:
            ok_fns += 1
    return ok_fns, len(fns), tot_insns, misses


def _run_selfhost21_native_oracle(elf_bytes, sym_name, tmpdir):
    """Execute audited `selfhost_probe21.o` directly on host silicon (x86-64 & Apple Silicon MAP_JIT)."""
    parsed = ode_audit.parse_elf64(elf_bytes)
    tsec = parsed["by_name"][".text"][0]
    code = elf_bytes[tsec["offset"]:tsec["offset"] + tsec["size"]]
    fn_off = [s["value"] for s in parsed["symbols"] if s["name"] == sym_name][0]
    f_code = os.path.join(tmpdir, "selfhost21_text.bin")
    c_src = os.path.join(tmpdir, "selfhost21_oracle.c")
    bin_p = os.path.join(tmpdir, "selfhost21_oracle")
    with open(f_code, "wb") as f:
        f.write(code)
    with open(c_src, "w", encoding="utf-8") as f:
        f.write(r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif
static void *load_exec(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); exit(2); }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    uint8_t *tmp = (uint8_t *)malloc((size_t)sz);
    if (fread(tmp, 1, (size_t)sz, fp) != (size_t)sz) { perror("fread"); exit(3); }
    fclose(fp);
#ifdef __APPLE__
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(4); }
    pthread_jit_write_protect_np(0);
    memcpy(m, tmp, (size_t)sz);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(m, (size_t)sz);
#else
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(4); }
    memcpy(m, tmp, (size_t)sz);
    if (mprotect(m, 65536, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(5); }
#endif
    free(tmp);
    return m;
}
static uint64_t rd64(const uint8_t *p) { uint64_t v = 0; memcpy(&v, p, 8); return v; }
static uint32_t rd32(const uint8_t *p) { uint32_t v = 0; memcpy(&v, p, 4); return v; }
typedef uint64_t (*fn_t)(uint8_t *, uint64_t, const uint8_t *, uint64_t, uint64_t);
int main(int argc, char **argv) {
    uint8_t *m = (uint8_t *)load_exec(argv[1]);
    fn_t fn = (fn_t)(m + strtoull(argv[2], NULL, 10));
    uint8_t hdr[128], out[16];
    for (int i = 0; i < 128; i++) hdr[i] = (uint8_t)((i * 37 + 11) & 0xFF);
    uint64_t ns[5] = {0, 39, 40, 64, 128};
    uint64_t offs[4] = {0, 4, 8, 12};
    int n_checked = 0;
    for (int ni = 0; ni < 5; ni++) {
        for (int oi = 0; oi < 4; oi++) {
            for (int mode = 0; mode < 5; mode++) {
                uint64_t n = ns[ni], off = offs[oi];
                memset(out, 0xAA, sizeof(out));
                uint64_t w0 = 0x0102030405060708ULL;
                uint64_t w1 = (mode == 1) ? 0x100000000ULL : 0x0000000000000123ULL;
                uint64_t w2 = (mode == 2) ? 0x200000000ULL : 0x0000000000000456ULL;
                uint64_t w3 = 0x1122334455667788ULL;
                memcpy(hdr, &w0, 8); memcpy(hdr + 8, &w1, 8);
                memcpy(hdr + 16, &w2, 8); memcpy(hdr + 24, &w3, 8);
                uint32_t m_val = (mode == 0) ? 0xCAFEBABEu : 0xD503201Fu;
                uint32_t s5_val = (mode == 3) ? 0u : 0x00000077u;
                memcpy(hdr + off, &m_val, 4);
                memcpy(hdr + off + 4, &s5_val, 4);
                uint64_t got = fn(out, 16, hdr, n, off);
                uint64_t want = 0, wout0 = 0, wout1 = 0;
                if (n < 40 || off > 8) {
                    want = 0; wout0 = 0; wout1 = 0;
                } else {
                    uint64_t s0 = rd64(hdr), s1 = rd64(hdr + 8), s2 = rd64(hdr + 16), s3 = rd64(hdr + 24);
                    uint64_t s4 = rd32(hdr + off), s5 = rd32(hdr + off + 4);
                    uint64_t s6 = s4 & 255, s7 = s5 & 255;
                    uint64_t s8 = s6 >> 1, s9 = s7 >> 1;
                    if (s4 != 3573751839ULL) {
                        want = 1; wout0 = s0; wout1 = s3;
                    } else if (s1 >= 4294967296ULL) {
                        want = 2; wout0 = s6; wout1 = s8;
                    } else if (s2 >= 4294967296ULL) {
                        want = 2; wout0 = s7; wout1 = s9;
                    } else {
                        wout0 = s1 + s2 + (s0 & 255) + (s3 & 255) + hdr[0];
                        wout1 = s8 + s9 + s6 + s7 + s8 + s9;
                        want = (s5 == 0) ? 3 : 4;
                    }
                }
                if (got != want || rd64(out) != wout0 || rd64(out + 8) != wout1) {
                    fprintf(stderr, "MISMATCH n=%llu off=%llu mode=%d got=%llu want=%llu out0=%llx/%llx out1=%llx/%llx\n",
                            (unsigned long long)n, (unsigned long long)off, mode,
                            (unsigned long long)got, (unsigned long long)want,
                            (unsigned long long)rd64(out), (unsigned long long)wout0,
                            (unsigned long long)rd64(out + 8), (unsigned long long)wout1);
                    return 1;
                }
                n_checked++;
            }
        }
    }
    printf("SELFHOST21_NATIVE_ORACLE_OK %d/%d\n", n_checked, n_checked);
    return 0;
}
""")
    subprocess.run(["cc", "-O2", c_src, "-o", bin_p], check=True)
    r = subprocess.run([bin_p, f_code, str(fn_off)], capture_output=True, text=True, check=True)
    assert "SELFHOST21_NATIVE_ORACLE_OK 100/100" in r.stdout, r.stdout + r.stderr
    return r.stdout.strip()


def _pack_stage21_arch(args):
    src_path, arch, out_o, out_proof = args
    prebuilt = os.environ.get("ODE_STAGE21_PREBUILT_DIR")
    if prebuilt:
        cand_o = os.path.join(prebuilt, f"s21_{arch}.o")
        cand_p = os.path.join(prebuilt, f"s21_{arch}.proof")
        cand_b = os.path.join(prebuilt, f"s21_{arch}.src.b3")
        with open(src_path, "rb") as f:
            want_b3 = ode_canon.blake3_b32(f.read())
        if os.path.isfile(cand_o) and os.path.isfile(cand_p) and os.path.isfile(cand_b):
            with open(cand_b, "r", encoding="ascii") as fb3:
                have_b3 = fb3.read().strip()
            if have_b3 == want_b3:
                shutil.copy2(cand_o, out_o)
                shutil.copy2(cand_p, out_proof)
                res = ode_audit.audit_binary(out_o, out_proof, verifier="both")
                return arch, out_o, res
    env_old = {k: os.environ.get(k) for k in ("ODE_PROVE_MAX_ASKS", "ODE_PROVE_MAX_WORK", "ODE_PROVE_MAX_SOLVER_WORK")}
    os.environ.setdefault("ODE_PROVE_MAX_ASKS", "20000")
    os.environ.setdefault("ODE_PROVE_MAX_WORK", "0")
    os.environ.setdefault("ODE_PROVE_MAX_SOLVER_WORK", "0")
    try:
        res = ode_audit.pack_verified(
            src_path, None, out_o, out_proof,
            fn_name="v_verify_selfhost21_elf64",
            target=arch, c_abi=True, verifier="both",
            stores=[VER, TASKS, os.path.join(ROOT, "std")],
        )
    finally:
        for k, v in env_old.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
    return arch, out_o, res


class TestVerifierStage21(unittest.TestCase):
    def test_stage21_dual_isa_pack_self_decode_and_native_audit(self):
        with tempfile.TemporaryDirectory() as td:
            # 1. Verify BOTH x86_64 and arm64 Stage-21 binaries with odeverify + verify2
            jobs = [
                (STAGE21_SRC, arch, os.path.join(td, f"s21_{arch}.o"), os.path.join(td, f"s21_{arch}.proof"))
                for arch in ("x86_64", "arm64")
            ]
            if os.environ.get("ODE_STAGE21_PREBUILT_DIR"):
                results = [_pack_stage21_arch(j) for j in jobs]
            else:
                with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
                    results = list(ex.map(_pack_stage21_arch, jobs))
            outs, cids = {}, {}
            for arch, out_o, res in results:
                self.assertEqual(res["verdict"], "shown", f"Stage 21 {arch} failed: {res}")
                self.assertTrue(res["verifiers"]["odeverify"]["ok"], f"odeverify failed {arch}")
                self.assertTrue(res["verifiers"]["verify2"]["ok"], f"verify2 failed {arch}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE21_CONTRACT)
                self.assertTrue(os.path.isfile(out_o))
                outs[arch] = out_o
                cids[arch] = res["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])

            # 2. 100.00% self-decoding audit of Stage 21's OWN x86-64 binary!
            ok_fns, tot_fns, tot_insns, misses = _scan_x86_elf_decode21(outs["x86_64"])
            self.assertEqual(misses, [], f"Stage 21 x86-64 self-decode misses: {misses[:10]}")
            self.assertEqual(ok_fns, tot_fns)
            self.assertGreaterEqual(tot_fns, 300)
            self.assertGreaterEqual(tot_insns, 50000)
            print(f"STAGE21_X86_SELF_DECODE_OK {ok_fns}/{tot_fns} fns ({tot_insns}/{tot_insns} insns, 100.00%)")

            # 3. Verify verifier_selfhost_subject21.ode directly on BOTH ISAs via Lean + Rust!
            for tgt in ("x86_64", "arm64"):
                subj_o = os.path.join(td, f"selfhost_subj21_{tgt}.o")
                subj_p = os.path.join(td, f"selfhost_subj21_{tgt}.proof")
                sr = ode_audit.pack_verified(
                    SUBJ21_SRC, None, subj_o, subj_p,
                    fn_name="selfhost_probe21", target=tgt, c_abi=True, verifier="both",
                )
                self.assertEqual(sr["verdict"], "shown", f"selfhost_probe21 {tgt} not shown: {sr}")
                self.assertEqual(sr["contract_b32"], EXPECTED_SUBJ21_CONTRACT)

            host_arch = "x86_64" if IS_LINUX_X86 else ("arm64" if IS_MAC_ARM else None)
            if host_arch is None:
                self.skipTest("host platform is neither Linux x86-64 nor macOS arm64")

            # 4. Build positive dual-ISA ELF64 cases + targeted adversarial mutants
            cases = []
            host_subj_elf, host_subj_sym = None, None
            for is_x86 in (1, 0):
                tag = "x86" if is_x86 else "a64"
                # (a) Stage 21 real compiled selfhost_probe21 (ldr64/str64, mov64/movk, lea_sum_disp,
                #     24-slot stack slots 8 & 9, System V push/pop rbx callee-save frame on x86-64)
                elf, b, c, t, x, meta = _build_selfhost21_subject(is_x86, td)
                pf = pack_stage16_proof_container(b, c, t)
                cases.append((f"pos_selfhost21_{tag}", elf, pf, x, 1))
                if (is_x86 == 1 and IS_LINUX_X86) or (is_x86 == 0 and IS_MAC_ARM):
                    host_subj_elf = elf
                    host_subj_sym = meta["fn_entries"][0][0]["sym_name"]
                for mname, me, mp, mx, mwant in _build_stage21_mutants(is_x86, td, elf, b, c, t, x, meta):
                    cases.append((f"mut_{tag}_{mname}", me, mp, mx, mwant))

                # (b) OP_MOV32 dual-mode (exact + range) real compiled subject + mutants
                elf_m32, pf_m32, x_m32, muts_m32 = _build_mov32_subject(is_x86, td)
                cases.append((f"pos_mov32_dual_{tag}", elf_m32, pf_m32, x_m32, 1))
                for mname, me, mp, mx, mwant in muts_m32:
                    cases.append((f"mut_{tag}_{mname}", me, mp, mx, mwant))

                # (c) Stage 20 regression: verifier_stack_subject.ode (stack spills across CALL + loop place)
                elf20, b20, c20, t20, x20, m20 = _build_stack_disp_subject(is_x86, td)
                cases.append((f"pos_stage20_stack_disp_{tag}", elf20, pack_stage16_proof_container(b20, c20, t20), x20, 1))
                if is_x86:
                    # Callee clobbering rbx (bit 9) when caller has cs == 0 MUST fail cs_mask_covered!
                    mb_cs = bytearray(b20)
                    tbl20 = struct.unpack_from("<I", mb_cs, 16)[0]
                    h0_cm_old = struct.unpack_from("<I", mb_cs, tbl20 + 44)[0]
                    struct.pack_into("<I", mb_cs, tbl20 + 44, h0_cm_old | (1 << 9))
                    mt_cs = bytearray(t20)
                    cs_tbl20 = _append_aligned(mt_cs, bytearray(8))
                    cs0_off = _append_aligned(mt_cs, bytearray(len(m20["fn_metas"][0]["nodes"]) * 4))
                    cs1_off = _append_aligned(mt_cs, bytearray(len(m20["fn_metas"][1]["nodes"]) * 4))
                    struct.pack_into("<II", mt_cs, cs_tbl20, cs0_off, cs1_off)
                    struct.pack_into("<I", mt_cs, 12, cs_tbl20)
                    cases.append((
                        "mut_x86_cs_call_clobber_unsaved",
                        elf20, pack_stage16_proof_container(bytes(mb_cs), c20, bytes(mt_cs)), x20, 0,
                    ))

                # (d) Real production BLAKE3 hash_eq_ct.ode
                elf_h, bh, ch, th, xh, _ = _build_hash_eq_ct_subject(is_x86, td)
                cases.append((f"pos_blake3_hash_eq_ct_{tag}", elf_h, pack_stage16_proof_container(bh, ch, th), xh, 1))

                # (e) Real RFC 1950 adler32_unified.ode
                elf_a, ba, ca, ta, xa, _ = _build_adler32_subject(is_x86, td)
                cases.append((f"pos_rfc1950_adler32_{tag}", elf_a, pack_stage16_proof_container(ba, ca, ta), xa, 1))

                # (f) Stage 19 & Stage 18 regressions (tbuf[td+28] == 0, tbuf[12] == 0)
                elf19, pf19, x19, _, _ = _build_ct_write_subject(is_x86, td)
                cases.append((f"pos_stage19_ct_write_{tag}", elf19, pf19, x19, 1))
                elf18, pf18, x18, _, _ = _build_mini_verifier_subject19(is_x86, td)
                cases.append((f"pos_stage18_mini_farkas_{tag}", elf18, pf18, x18, 1))

            # 5. Execute ALL dual-ISA ELF64 audit cases natively on host silicon using verified Stage-21 binary!
            sym_s21 = f"ode_{EXPECTED_STAGE21_CONTRACT}"
            _run_native_cases(outs[host_arch], sym_s21, cases, td)
            print(f"STAGE21_NATIVE_CASES_OK {len(cases)}/{len(cases)} ({host_arch})")

            # 6. Execute audited selfhost_probe21.o live on host silicon vs reference oracle (80 vectors)!
            oracle_msg = _run_selfhost21_native_oracle(host_subj_elf, host_subj_sym, td)
            print(f"{oracle_msg} ({host_arch})")


if __name__ == "__main__":
    unittest.main()







