#!/usr/bin/env python3
"""Causal test suite for Verifier-in-Ode Stage 18 (`verifier_stage18.ode`).

Stage 18 (`v_verify_selfhost18_elf64`) composes Stage 17 (`s17`), Stage 16
(`s16`), Stage 14 (`s14`), and Stage 8 (`s8`) by BLAKE3 digest and adds exact
constant left-shift (`OP_SHL_IMM = 25`: x86-64 `shl r64, 1/imm8` and AArch64
`lsl xD, xN, #sh`, `1 <= sh <= 24`) with exact 95-bit signed row scaling
(`regs_succ[dst] == 2^sh * regs_cur[src]`), exact `[0, 2^64 - 1]` overflow
proofs, flag clearing, and trace noninterference propagation.

Self-hosting milestone: Stage 18 natively audits a real compiled 3-function
dual-ISA Ode-in-Ode ELF64 + Farkas certificate verifier (`verifier_mini_farkas.ode`)
on BOTH Linux x86-64 and Apple Silicon `MAP_JIT`, rejects tampered copies, and
we then execute that Stage-18-verified verifier binary live on host silicon.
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
    _build_call16_cert, _build_place16_cert, _build_subst_item,
    _compile_multi_elf, _decode_arm64_fn_s14, _m,
)
from test_verifier_stage16 import (
    IS_LINUX_X86, IS_MAC_ARM,
    OP_LDRB_MEM, OP_AND_REG, OP_AND_IMM, OP_SHR_IMM, OP_LEA_ADD,
    pack_stage16_proof_container, build_expected_contract16,
    _pub_set_bit, _cert_le_const, _cert_ge_const, _cert_ldrb_bounds,
    _compile_single_elf, _buf_pre_facts, _patch_u32,
)
from test_verifier_stage17 import (
    OP_LDR_U32_MEM, TBUF16_MAGIC,
    _entry_reg_valid, _x86_reg_idx, _x86_ilen17, _cert_ldr32_bounds,
    _build_call_bufs17_cert, _state_fact_row_off, _read_cell95, _write_cell95,
)

STAGE18_SRC = os.path.join(VER, "verifier_stage18.ode")
MINI_VERIFIER_SRC = os.path.join(VER, "verifier_mini_farkas.ode")
EXPECTED_STAGE18_CONTRACT = "br6uinx7kfe6n2csdjbcx66agujeafz7t3aqmtzmbhbbpsuonzoa"
EXPECTED_MINI_VERIFIER_CONTRACT = "ld7mglpf6r6h6tisyu4ij4cvj5age6nwbpovgq2b7ktkn2357kcq"
OP_SHL_IMM = 25


def _r_scale(row, factor):
    return [v * factor for v in row]


def _decode_arm64_fn_s18(code, fn_off, rela_map, sym_to_fi):
    """Decode an AArch64 function body into Stage-18 (op, a, b, imm) records."""
    assert len(code) % 4 == 0
    insns = []
    n_calls = 0
    for wi in range(len(code) // 4):
        w = struct.unpack_from("<I", code, wi * 4)[0]
        if (w >> 22) == 845 and 39 <= ((w >> 10) & 63) <= 62 and ((w >> 16) & 63) == ((w >> 10) & 63) + 1:
            rd, rn, sh = w & 31, (w >> 5) & 31, 63 - ((w >> 10) & 63)
            insns.extend([(OP_SHL_IMM, rd, rn, sh), (13, 0, 0, 0)])
        elif (w >> 10) == 3035136:
            insns.extend([(OP_LDR_U32_MEM, w & 31, (w >> 5) & 31, 0), (13, 0, 0, 0)])
        elif (w >> 10) == 937984:
            insns.extend([(OP_LDRB_MEM, w & 31, (w >> 5) & 31, 0), (13, 0, 0, 0)])
        elif (w >> 21) == 1104 and ((w >> 10) & 63) == 0:
            rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
            insns.extend([(2, rd, rn, 0), (OP_AND_REG, rd, rm, 0)])
        elif (w >> 22) == 845 and ((w >> 10) & 63) == 63:
            rd, rn, sh = w & 31, (w >> 5) & 31, (w >> 16) & 63
            insns.extend([(2, rd, rn, 0), (OP_SHR_IMM, rd, 0, sh)])
        elif (w >> 10) == 2396167:
            rd, rn = w & 31, (w >> 5) & 31
            insns.extend([(2, rd, rn, 0), (OP_AND_IMM, rd, 0, 255)])
        else:
            one_ins, one_c = _decode_arm64_fn_s14(code[wi * 4:(wi + 1) * 4], fn_off + wi * 4, rela_map, sym_to_fi)
            for op, a, b, imm in one_ins:
                if op in (10, 11):
                    imm = 2 * wi + imm
                insns.append((op, a, b, imm))
            n_calls += one_c
    return insns, n_calls


def _x86_ilen18(code, pc):
    n = len(code)
    if pc >= n:
        return 0
    l17 = _x86_ilen17(code, pc)
    if l17 != 0:
        return l17
    b0 = code[pc]
    if b0 in (0x48, 0x49):
        if pc + 3 <= n and code[pc + 1] == 0xD1 and 0xE0 <= code[pc + 2] <= 0xE7:
            return 3
        if pc + 4 <= n and code[pc + 1] == 0xC1 and 0xE0 <= code[pc + 2] <= 0xE7 and 1 <= code[pc + 3] <= 24:
            return 4
    return 0


def _decode_x86_fn_s18(code, fn_off, rela_map, sym_to_fi):
    """Decode an x86-64 function body into Stage-18 (op, a, b, imm) records."""
    pc = 0
    offs, lens = [], []
    while pc < len(code):
        l = _x86_ilen18(code, pc)
        assert 1 <= l <= len(code) - pc, f"x86 decode failed at pc={pc} l={l} rem={len(code) - pc} bytes={code[pc:pc+8].hex()}"
        offs.append(pc)
        lens.append(l)
        pc += l
    off_to_idx = {o: i for i, o in enumerate(offs)}
    jcc8_map = {0x72: 0, 0x73: 1, 0x76: 2, 0x77: 3, 0x74: 4, 0x75: 5}
    jcc32_map = {0x82: 0, 0x83: 1, 0x86: 2, 0x87: 3, 0x84: 4, 0x85: 5}
    rr_map = {0x89: 2, 0x01: 3, 0x29: 5, 0x39: 8, 0x21: OP_AND_REG}
    insns = []
    n_calls = 0
    for idx, (pc, l) in enumerate(zip(offs, lens)):
        b0 = code[pc]
        if l == 3 and b0 in (0x48, 0x49) and code[pc + 1] == 0xD1 and 0xE0 <= code[pc + 2] <= 0xE7:
            r = _x86_reg_idx(((b0 & 1) << 3) | (code[pc + 2] & 7))
            insns.append((OP_SHL_IMM, r, r, 1))
        elif l == 4 and b0 in (0x48, 0x49) and code[pc + 1] == 0xC1 and 0xE0 <= code[pc + 2] <= 0xE7:
            r = _x86_reg_idx(((b0 & 1) << 3) | (code[pc + 2] & 7))
            insns.append((OP_SHL_IMM, r, r, code[pc + 3]))
        elif l == 2 and b0 == 0x8B:
            m = code[pc + 1]
            insns.append((OP_LDR_U32_MEM, _x86_reg_idx((m >> 3) & 7), _x86_reg_idx(m & 7), 0))
        elif l == 3 and 0x40 <= b0 <= 0x47 and code[pc + 1] == 0x8B:
            m = code[pc + 2]
            rd = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            rs = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            insns.append((OP_LDR_U32_MEM, rd, rs, 0))
        elif l == 1 and b0 == 0xC3:
            insns.append((12, 0, 0, 0))
        elif l == 1 and b0 == 0x90:
            insns.append((13, 0, 0, 0))
        elif l == 2 and b0 == 0xEB:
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
        elif l == 5 and b0 == 0xE8:
            sym_idx, rtype, radd = rela_map[fn_off + pc + 1]
            assert rtype in (2, 4) and radd == -4
            insns.append((18, 0, 0, sym_to_fi[sym_idx]))
            n_calls += 1
        elif l == 3 and b0 == 0x0F and code[pc + 1] == 0xB6:
            m = code[pc + 2]
            insns.append((OP_LDRB_MEM, _x86_reg_idx((m >> 3) & 7), _x86_reg_idx(m & 7), 0))
        elif l == 4 and 0x40 <= b0 <= 0x47 and code[pc + 1] == 0x0F and code[pc + 2] == 0xB6:
            m = code[pc + 3]
            insns.append((OP_LDRB_MEM, _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7)),
                          _x86_reg_idx(((b0 & 1) << 3) | (m & 7)), 0))
        elif l == 4 and (b0 & 0xF8) == 0x48 and code[pc + 1] == 0x8D:
            m, sib = code[pc + 2], code[pc + 3]
            rd = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            rb = _x86_reg_idx(((b0 & 1) << 3) | (sib & 7))
            ri = _x86_reg_idx((((b0 >> 1) & 1) << 3) | ((sib >> 3) & 7))
            insns.append((OP_LEA_ADD, rd, rb, ri))
        elif l == 4 and b0 in (0x48, 0x49) and code[pc + 1] == 0xC1 and 0xE8 <= code[pc + 2] <= 0xEF:
            r = _x86_reg_idx(((b0 & 1) << 3) | (code[pc + 2] & 7))
            insns.append((OP_SHR_IMM, r, 0, code[pc + 3]))
        elif l == 4 and b0 in (0x48, 0x49) and code[pc + 1] == 0x83 and 0xE0 <= code[pc + 2] <= 0xE7:
            r = _x86_reg_idx(((b0 & 1) << 3) | (code[pc + 2] & 7))
            insns.append((OP_AND_IMM, r, 0, code[pc + 3]))
        elif l == 7 and b0 in (0x48, 0x49) and code[pc + 1] == 0x81 and 0xE0 <= code[pc + 2] <= 0xE7:
            r = _x86_reg_idx(((b0 & 1) << 3) | (code[pc + 2] & 7))
            insns.append((OP_AND_IMM, r, 0, struct.unpack_from("<I", code, pc + 3)[0]))
        elif l == 6 and b0 == 0x48 and code[pc + 1] == 0x25:
            insns.append((OP_AND_IMM, 0, 0, struct.unpack_from("<I", code, pc + 2)[0]))
        elif l == 5 and 0xB8 <= b0 <= 0xBF:
            insns.append((1, _x86_reg_idx(b0 - 0xB8), 0, struct.unpack_from("<I", code, pc + 1)[0]))
        elif l == 6 and b0 == 0x41 and 0xB8 <= code[pc + 1] <= 0xBF:
            insns.append((1, _x86_reg_idx(8 + code[pc + 1] - 0xB8), 0, struct.unpack_from("<I", code, pc + 2)[0]))
        elif l == 2 and b0 == 0x31:
            m = code[pc + 1]
            r = _x86_reg_idx(m & 7)
            assert ((m >> 3) & 7) == (m & 7)
            insns.append((1, r, 0, 0))
        elif l == 3 and b0 == 0x45 and code[pc + 1] == 0x31:
            m = code[pc + 2]
            r = _x86_reg_idx(8 + (m & 7))
            assert ((m >> 3) & 7) == (m & 7)
            insns.append((1, r, 0, 0))
        elif l == 3 and b0 in (0x48, 0x49, 0x4C, 0x4D) and code[pc + 1] in rr_map:
            m = code[pc + 2]
            op = rr_map[code[pc + 1]]
            reg = _x86_reg_idx((((b0 >> 2) & 1) << 3) | ((m >> 3) & 7))
            rm = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            insns.append((op, rm, reg, 0))
        elif l == 4 and b0 == 0x48 and code[pc + 1] == 0x83 and code[pc + 2] in (0xEC, 0xC4):
            insns.append((14 if code[pc + 2] == 0xEC else 15, 0, 0, code[pc + 3]))
        elif l == 4 and b0 in (0x48, 0x49) and code[pc + 1] == 0x83:
            m, imm = code[pc + 2], code[pc + 3]
            r = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            ext = (m >> 3) & 7
            op = {0: 4, 5: 6, 7: 9}[ext]
            insns.append((op, r, 0, imm))
        elif l == 7 and b0 in (0x48, 0x49) and code[pc + 1] == 0x81:
            m, imm = code[pc + 2], struct.unpack_from("<I", code, pc + 3)[0]
            r = _x86_reg_idx(((b0 & 1) << 3) | (m & 7))
            ext = (m >> 3) & 7
            op = {0: 4, 5: 6, 7: 9}[ext]
            insns.append((op, r, 0, imm))
        elif l == 6 and b0 == 0x48 and code[pc + 1] in (0x05, 0x2D, 0x3D):
            op = {0x05: 4, 0x2D: 6, 0x3D: 9}[code[pc + 1]]
            insns.append((op, 0, 0, struct.unpack_from("<I", code, pc + 2)[0]))
        elif l == 7 and b0 in (0x48, 0x49) and code[pc + 1] == 0xC7:
            r = _x86_reg_idx(((b0 & 1) << 3) | (code[pc + 2] & 7))
            insns.append((1, r, 0, struct.unpack_from("<I", code, pc + 3)[0]))
        else:
            raise AssertionError(f"Unsupported x86 insn at pc={pc} l={l}: {code[pc:pc+l].hex()}")
    return insns, n_calls


def _build_fn_prog_states18(insns, fn_spec, all_specs, is_x86, certs_buf):
    """Build Stage-18 `(prog_bytes, states_bytes, tstates_list)` for one function."""
    from test_verifier_stage17 import _build_call_range_cert
    n_args = fn_spec["n_args"]
    pre_facts = fn_spec.get("pre_facts", [])
    want = fn_spec.get("want", [0] * 32)
    use_range = fn_spec.get("use_range_want", 0)
    wlo = fn_spec.get("want_lo", 0)
    whi = fn_spec.get("want_hi", 0)
    bufs = fn_spec.get("bufs", [])
    init_pub_mask = fn_spec["init_pub_mask"]
    places = fn_spec.get("places", {})
    ldrb_buf_idx = fn_spec.get("ldrb_buf_idx", {})
    ldr32_buf_idx = fn_spec.get("ldr32_buf_idx", {})
    call_buf_map = fn_spec.get("call_buf_map", {})
    and_hi_map = fn_spec.get("and_hi_map", {})
    shr_hi_map = fn_spec.get("shr_hi_map", {})
    allow_dummy_oob = fn_spec.get("allow_dummy_oob", False)

    row_pool = [[0] * 32]
    def alloc_rows(rows):
        idx = len(row_pool)
        for r in rows:
            row_pool.append(list(r))
        return idx

    init_regs = [_r_var(k + 1) for k in range(16)]
    nodes, tstates, visited_places, work = [], [], {}, []

    def add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv,
                 is_pl=0, pl_off=0, meas_row=0, reg_row=None, fact_row=None):
        rr = alloc_rows(regs) if reg_row is None else reg_row
        frow = alloc_rows(facts) if (fact_row is None and facts) else (fact_row or 0)
        si = len(nodes)
        nodes.append({
            "pc": pc, "n_facts": len(facts), "reg_row": rr, "flags_row": fr,
            "fact_row": frow, "flags_valid": fv, "succ0": 0xFFFFFFFF, "succ1": 0xFFFFFFFF,
            "cert0": 0, "cert1": 0, "is_place": is_pl, "place_off": pl_off,
            "meas_row": meas_row, "frame_id": fid, "reg_valid": rv, "frame_mask": fm,
            "_regs": regs, "_facts": facts, "_pm": pm, "_fp": fp, "_nv": nv,
        })
        tstates.append([pm, fp, nv, 0])
        return si

    def step_to(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=None, fact_row=None):
        if pc in places:
            spec_p = places[pc]
            p_nv = spec_p["n_vars"]
            hi = visited_places.get(pc)
            is_back = hi is not None
            arr_si = add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, is_pl=1, reg_row=reg_row, fact_row=fact_row)
            if not is_back:
                h_regs, h_rv, h_pm = spec_p["head_regs"], spec_p["head_rv"], spec_p["head_pm"]
                p_invs, p_meas = spec_p["invs"], spec_p.get("meas_row", None)
                h_m_row = alloc_rows([p_meas]) if p_meas is not None else 0
                hi = add_node(pc, h_regs, p_invs, 0, 0, 0, h_rv, fm, h_pm, 0, max(16, p_nv), meas_row=h_m_row)
                nodes[hi]["frame_id"] = hi
                visited_places[pc] = hi
                work.append(hi)
            hi_nd = nodes[hi]
            nodes[arr_si]["succ0"] = hi
            h_nv = max(16, p_nv)
            s_rows = spec_p["subst_fn"](regs, facts)
            sub_map = {k: (s_rows[k - 1] if k <= len(s_rows) else _r_var(k)) for k in range(1, h_nv + 1)}
            nodes[arr_si]["place_off"] = _build_place16_cert(
                regs, facts, hi_nd["_regs"], hi_nd["_facts"],
                spec_p.get("meas_row", None), hi_nd["reg_valid"],
                h_nv, sub_map, is_back, certs_buf,
            )
            return arr_si
        si = add_node(pc, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=reg_row, fact_row=fact_row)
        work.append(si)
        return si

    def expand(si, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, rr, frow):
        nd = nodes[si]
        pc = nd["pc"]
        op, a, b, imm = insns[pc]
        if op == 13:
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=rr, fact_row=frow)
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
            nd["succ0"] = step_to(pc + 1, nregs, facts, nfv, nfr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), nfp, nv, fact_row=frow)
        elif op in (8, 9):
            fa = list(regs[a])
            fb = list(regs[b]) if op == 8 else _r_const(imm)
            nfr = alloc_rows([fa, fb])
            nfp = (((pm >> a) & 1) & ((pm >> b) & 1)) if op == 8 else ((pm >> a) & 1)
            nd["succ0"] = step_to(pc + 1, regs, facts, 1, nfr, fid, rv, fm, pm, nfp, nv, reg_row=rr, fact_row=frow)
        elif op == 11:
            nd["succ0"] = step_to(imm, regs, facts, fv, fr, fid, rv, fm, pm, fp, nv, reg_row=rr, fact_row=frow)
        elif op == 10:
            fa, fb = row_pool[fr], row_pool[fr + 1]
            for side, tgt_pc, s_key, c_key in ((0, imm, "succ0", "cert0"), (1, pc + 1, "succ1", "cert1")):
                g_rows, _ = _jcc_guard_rows(a, fa, fb, side)
                nd[s_key] = step_to(
                    tgt_pc, regs, facts + g_rows, fv, fr, fid, rv, fm, pm, fp, nv,
                    reg_row=rr, fact_row=(frow if not g_rows else None),
                )
                nd[c_key] = 0
        elif op == 14:
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, imm << 16, pm, fp if nfv else 0, nv, reg_row=rr, fact_row=frow)
        elif op == 15:
            nfv, nfr = (0, 0) if is_x86 else (fv, fr)
            nd["succ0"] = step_to(pc + 1, regs, facts, nfv, nfr, fid, rv, 0, pm, fp if nfv else 0, nv, reg_row=rr, fact_row=frow)
        elif op in (16, 17):
            nfm = ((fm >> 16) << 16) | (imm << 4) | 1
            nd["succ0"] = step_to(pc + 1, regs, facts, fv, fr, fid, rv, nfm, pm, fp, nv, reg_row=rr, fact_row=frow)
        elif op == 18:
            cspec = all_specs[imm]
            ccm = cspec["clobber_mask"]
            cbufs = cspec.get("bufs", [])
            nrv = (rv & (~ccm & 0xFFFF)) | 1
            npm = _pub_set_bit(pm & (~ccm & 0xFFFF), 0, cspec.get("ret_pub_req", 1))
            nfm = (((fm >> 16) << 16) | (((fm >> 4) & 0xFFF) << 4) | 2) if is_x86 == 0 else fm
            if cbufs:
                tstates[si][3] = _build_call_bufs17_cert(regs, init_regs, facts, bufs, cbufs, call_buf_map[pc], certs_buf, allow_dummy_oob=allow_dummy_oob)
            if not cspec.get("use_range_want", False):
                c_off, r_vec, _ = _build_call16_cert(regs, facts, cspec, is_x86, certs_buf)
                nd["place_off"] = c_off
                nregs = [list(r) for r in regs]; nregs[0] = r_vec
                nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, nrv, nfm, npm, 0, nv, fact_row=frow)
            else:
                nd["place_off"] = _build_call_range_cert(regs, facts, cspec, is_x86, certs_buf, allow_dummy_oob=allow_dummy_oob)
                v_new = nv + 1
                nregs = [list(r) for r in regs]; nregs[0] = _r_var(v_new)
                nfacts = facts + [_r_ge(_r_var(v_new), _r_const(cspec["want_lo"])), _r_le(_r_var(v_new), _r_const(cspec["want_hi"]))]
                nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, nrv, nfm, npm, 0, v_new)
        elif op in (OP_LDRB_MEM, OP_LDR_U32_MEM):
            bi = ldrb_buf_idx[pc] if op == OP_LDRB_MEM else ldr32_buf_idx[pc]
            bl, ll, bp = bufs[bi]
            tstates[si][3] = bi
            c0, c1 = (_cert_ldrb_bounds if op == OP_LDRB_MEM else _cert_ldr32_bounds)(
                facts, regs[b], init_regs[bl - 1], init_regs[ll - 1], certs_buf, allow_dummy_oob=allow_dummy_oob)
            hi_v = 255 if op == OP_LDRB_MEM else 4294967295
            nd["cert0"], nd["cert1"] = c0, c1
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi_v))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, bp), 0, v_new)
        elif op == OP_AND_REG:
            hi = and_hi_map.get(pc, regs[b][0] if all(v == 0 for v in regs[b][1:]) else 255)
            tstates[si][3] = hi
            nd["cert0"] = _cert_ge_const(facts, regs[b], 0, certs_buf)
            nd["cert1"] = _cert_le_const(facts, regs[b], hi, certs_buf)
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi))]
            npb = ((pm >> a) & 1) & ((pm >> b) & 1)
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, _pub_set_bit(pm, a, npb), 0, v_new)
        elif op == OP_AND_IMM:
            tstates[si][3] = imm
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(imm))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new)
        elif op == OP_SHR_IMM:
            hi = shr_hi_map[pc]
            tstates[si][3] = hi
            nd["cert0"] = _cert_ge_const(facts, regs[a], 0, certs_buf)
            nd["cert1"] = _cert_le_const(facts, regs[a], hi, certs_buf)
            v_new = nv + 1
            nregs = [list(r) for r in regs]; nregs[a] = _r_var(v_new)
            nfacts = facts + [_r_var(v_new), _r_le(_r_var(v_new), _r_const(hi >> imm))]
            nd["succ0"] = step_to(pc + 1, nregs, nfacts, 0, 0, fid, rv, fm, pm, 0, v_new)
        elif op == OP_LEA_ADD:
            nregs = [list(r) for r in regs]; nregs[a] = _r_add(regs[b], regs[imm])
            g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
            g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            npb = ((pm >> b) & 1) & ((pm >> imm) & 1)
            nd["succ0"] = step_to(pc + 1, nregs, facts, fv, fr, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), fp, nv, fact_row=frow)
        elif op == OP_SHL_IMM:
            nregs = [list(r) for r in regs]
            nregs[a] = _r_scale(regs[b], 1 << imm)
            g_lo = _r_neg(nregs[a]); g_lo[0] -= 1
            g_hi = list(nregs[a]); g_hi[0] -= (1 << 64)
            nd["cert0"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_lo))
            nd["cert1"] = _append_aligned(certs_buf, _build_farkas_cert(facts, g_hi))
            npb = (pm >> b) & 1
            nd["succ0"] = step_to(pc + 1, nregs, facts, 0, 0, fid, rv | (1 << a), fm, _pub_set_bit(pm, a, npb), 0, nv, fact_row=frow)
        else:
            raise AssertionError(f"Unexpected op {op} at pc={pc}")

    init_rv = _entry_reg_valid(n_args, is_x86)
    step_to(0, init_regs, list(pre_facts), 0, 0, 0, init_rv, 0, init_pub_mask, 0, 16)
    while work:
        wsi = work.pop(0)
        wnd = nodes[wsi]
        expand(wsi, wnd["_regs"], wnd["_facts"], wnd["flags_valid"], wnd["flags_row"],
               wnd["frame_id"], wnd["reg_valid"], wnd["frame_mask"],
               wnd["_pm"], wnd["_fp"], wnd["_nv"], wnd["reg_row"], wnd["fact_row"])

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
    return bytes(prog_buf), bytes(states_buf), tstates, {"nodes": nodes, "tstates": tstates, "insns": insns}


def build_stage18_module_bundle(elf_bytes, fn_specs, is_x86):
    """Build Stage-18 `(bundle_bytes, certs_bytes, tbuf_bytes, meta)` for an ELF64 `.o`."""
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
            _decode_x86_fn_s18(fn_code, fn_off, rela_map, sym_to_fi)
            if is_x86 else
            _decode_arm64_fn_s18(fn_code, fn_off, rela_map, sym_to_fi)
        )
        sp["_insns"] = insns
        if "build_places" in sp:
            sp["places"] = sp["build_places"](insns)
        prog_b, states_b, tstates, fmeta = _build_fn_prog_states18(insns, sp, fn_specs, is_x86, certs_buf)
        fn_entries.append((sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, tstates))
        fn_metas.append(fmeta)

    n_fns = len(fn_entries)
    tbl_off = 32
    bundle = bytearray(tbl_off + n_fns * 64)
    struct.pack_into("<8I", bundle, 0, n_fns, text_shndx, symtab_shndx, rela_shndx, tbl_off, 0, 0, 0)
    for fi, (sp, sym_idx, fn_off, fn_sz, n_calls, prog_b, states_b, _) in enumerate(fn_entries):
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
    struct.pack_into("<4I", tbuf, 0, TBUF16_MAGIC, n_fns, t_tbl_off, 0)
    for fi, (sp, _, _, _, _, _, _, tstates) in enumerate(fn_entries):
        st_bytes = b"".join(struct.pack("<4I", *ts) for ts in tstates)
        st_off = _append_aligned(tbuf, st_bytes)
        bufs = sp.get("bufs", [])
        use_r = 1 if sp.get("use_range_want", False) else 0
        wlo = sp.get("want_lo", 0)
        whi = sp.get("want_hi", 0)
        desc = bytearray(64)
        struct.pack_into("<8I", desc, 0, sp["init_pub_mask"], sp.get("ret_pub_req", 1),
                         len(bufs), st_off, use_r, wlo, whi, 0)
        for bi, (bl, ll, bp) in enumerate(bufs):
            struct.pack_into("<4H", desc, 32 + bi * 8, bl, ll, bp, 0)
        tbuf[t_tbl_off + fi * 64:t_tbl_off + (fi + 1) * 64] = desc
    return bytes(bundle), bytes(certs_buf), bytes(tbuf), {"fn_metas": fn_metas, "fn_entries": fn_entries}


SHL_CT_EDGE_SRC = """\
fn shl_ct_edge(x: u64, y: u64) -> u64
    requires x < 256, y < 256
    returns (x * 2) + (x * 4) + (x * 256) + (y * 65536) + (y * 16777216) below 5000000000
    trace depends on x
{
    let a: u64 := x << 1
    let b: u64 := x << 2
    let c: u64 := x << 8
    let d: u64 := y << 16
    let e: u64 := y << 24
    return a + b + c + d + e
}
"""


def _build_shl_ct_edge_subject(is_x86, tmpdir):
    """Real compiled Ode fn exercising `OP_SHL_IMM` (1, 2, 8, 16, 24) + kept-out-of-trace `y` (`pub=0`)."""
    p = os.path.join(tmpdir, f"shl_ct_{is_x86}.ode")
    with open(p, "w", encoding="utf-8") as f:
        f.write(SHL_CT_EDGE_SRC)
    elf = _compile_single_elf(p, "shl_ct_edge", is_x86)
    vx, vy = (2, 3) if is_x86 else (1, 2)
    pre = [
        _r_ge(_r_var(vx), _r_const(0)), _r_le(_r_var(vx), _r_const(255)),
        _r_ge(_r_var(vy), _r_const(0)), _r_le(_r_var(vy), _r_const(255)),
    ]
    want = [0] * 32
    want[vx] = 2 + 4 + 256
    want[vy] = 65536 + 16777216
    pub = _m(vx - 1)  # `x` in trace, `y` KEPT OUT OF TRACE!
    cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8) if is_x86 else _m(0, 7, 8, 9, 10, 11, 12, 13, 14)
    fn_spec = {
        "sym_name": "shl_ct_edge", "n_args": 2, "clobber_mask": cm,
        "init_pub_mask": pub, "ret_pub_req": 0, "bufs": [],
        "use_range_want": False, "want": want, "want_row": want, "pre_facts": pre,
    }
    b, c, t, meta = build_stage18_module_bundle(elf, [fn_spec], is_x86)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract16(is_x86, "shl_ct_edge", 2, cm, pub, 0, [], 0, 0, 0, want, pre)
    return elf, proof, expect, (b, c, t, meta)


def _build_mini_verifier_subject(is_x86, tmpdir):
    """Real compiled 3-fn dual-ISA ELF64+Farkas verifier (`verifier_mini_farkas.ode`)."""
    arch = "x86_64" if is_x86 else "arm64"
    with open(MINI_VERIFIER_SRC, "r", encoding="utf-8") as f:
        src = f.read()
    elf, syms = _compile_multi_elf(
        src, ["v_mini_elf64_hdr", "v_mini_farkas_check", "v_mini_verifier"],
        "v_mini_verifier", arch, tmpdir,
    )
    h0_sym, h1_sym, top_sym = syms[0], syms[1], syms[2]
    b0, l0 = (2, 3) if is_x86 else (1, 2)
    h0_pre = _buf_pre_facts(b0, l0) + [_r_ge(_r_var(l0), _r_const(0)), _r_le(_r_var(l0), _r_const(65536))]
    h0_pub = _m(b0 - 1, l0 - 1)
    h0_cm = _m(0, 3, 4, 7, 8) if is_x86 else _m(0, 8, 9, 12, 13, 14)
    h0_spec = {
        "sym_name": h0_sym, "n_args": 2, "clobber_mask": h0_cm,
        "init_pub_mask": h0_pub, "ret_pub_req": 1, "bufs": [(b0, l0, 1)],
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": h0_pre,
    }
    def _h0_places(insns):
        h0_spec["ldrb_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDRB_MEM}
        h0_spec["ldr32_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM}
        return {}
    h0_spec["build_places"] = _h0_places

    h1_pre = _buf_pre_facts(b0, l0) + [_r_ge(_r_var(l0), _r_const(0)), _r_le(_r_var(l0), _r_const(4096))]
    h1_pub = _m(b0 - 1, l0 - 1)
    h1_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8) if is_x86 else _m(0, 6, 7, 8, 9, 10, 11, 12, 13, 14)
    h1_spec = {
        "sym_name": h1_sym, "n_args": 2, "clobber_mask": h1_cm,
        "init_pub_mask": h1_pub, "ret_pub_req": 1, "bufs": [(b0, l0, 1)],
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": h1_pre,
    }
    def _h1_places(insns):
        h1_spec["ldr32_buf_idx"] = {i: 0 for i, x in enumerate(insns) if x[0] == OP_LDR_U32_MEM}
        back_tgt = [x[3] for i, x in enumerate(insns) if x[0] == 11 and x[3] <= i][0]
        r_k = 8
        r_acc = 2 if is_x86 else 9
        r_i = 3 if is_x86 else 10
        v_k, v_acc, v_i = l0 + 1, l0 + 2, l0 + 3
        h_regs = [[0] * 32 for _ in range(16)]
        h_regs[b0 - 1] = _r_var(b0)
        if not is_x86:
            h_regs[l0 - 1] = _r_var(l0)
        h_regs[r_k] = _r_var(v_k)
        h_regs[r_acc] = _r_var(v_acc)
        h_regs[r_i] = _r_var(v_i)
        h_invs = h1_pre + [
            _r_ge(_r_var(l0), _r_const(72)),
            _r_ge(_r_var(v_k), _r_const(1)), _r_le(_r_var(v_k), _r_const(8)),
            _r_ge(_r_var(v_i), _r_const(0)), _r_le(_r_var(v_i), _r_var(v_k)),
            _r_ge(_r_var(v_acc), _r_const(0)), _r_le(_r_var(v_acc), _r_scale(_r_var(v_i), 1020)),
        ]
        def _sub(regs, _facts):
            out = [_r_var(k) for k in range(1, 17)]
            out[v_k - 1] = list(regs[r_k])
            out[v_acc - 1] = list(regs[r_acc])
            out[v_i - 1] = list(regs[r_i])
            return out
        rv_mask = _m(b0 - 1, r_k, r_acc, r_i) if is_x86 else _m(b0 - 1, l0 - 1, r_k, r_acc, r_i)
        return {
            back_tgt: {
                "n_vars": v_i, "head_regs": h_regs,
                "head_rv": rv_mask, "head_pm": rv_mask,
                "invs": h_invs, "meas_row": _r_sub(_r_var(v_k), _r_var(v_i)),
                "subst_fn": _sub,
            },
        }
    h1_spec["build_places"] = _h1_places

    te, tn, tc, tcn = (2, 3, 4, 5) if is_x86 else (1, 2, 3, 4)
    top_pre = (
        _buf_pre_facts(te, tn) + _buf_pre_facts(tc, tcn)
        + [_r_ge(_r_var(tn), _r_const(0)), _r_le(_r_var(tn), _r_const(65536)),
           _r_ge(_r_var(tcn), _r_const(0)), _r_le(_r_var(tcn), _r_const(4096))]
    )
    top_pub = _m(te - 1, tn - 1, tc - 1, tcn - 1)
    top_cm = _m(0, 1, 2, 3, 4, 5, 6, 7, 8) if is_x86 else _m(0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14)
    top_spec = {
        "sym_name": top_sym, "n_args": 4, "clobber_mask": top_cm,
        "init_pub_mask": top_pub, "ret_pub_req": 1,
        "bufs": [(te, tn, 1), (tc, tcn, 1)],
        "use_range_want": True, "want_lo": 0, "want_hi": 1, "pre_facts": top_pre,
    }
    def _top_places(insns):
        call_pcs = [i for i, x in enumerate(insns) if x[0] == 18]
        assert len(call_pcs) == 2, f"expected 2 calls in top, got {call_pcs}"
        top_spec["call_buf_map"] = {call_pcs[0]: [0], call_pcs[1]: [1]}
        return {}
    top_spec["build_places"] = _top_places

    b, c, t, meta = build_stage18_module_bundle(elf, [h0_spec, h1_spec, top_spec], is_x86)
    proof = pack_stage16_proof_container(b, c, t)
    expect = build_expected_contract16(
        is_x86, top_sym, 4, top_cm, top_pub, 1,
        [(te, tn, 1), (tc, tcn, 1)], 1, 0, 1, None, top_pre,
    )
    return elf, proof, expect, top_sym, (b, c, t, meta)


def _pack_stage18_arch(args):
    src_path, arch, out_o, out_proof = args
    prebuilt = os.environ.get("ODE_STAGE18_PREBUILT_DIR")
    if prebuilt:
        cand_o = os.path.join(prebuilt, f"s18_{arch}.o")
        cand_p = os.path.join(prebuilt, f"s18_{arch}.o.proof")
        cand_b = os.path.join(prebuilt, f"s18_{arch}.src.b3")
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
    res = ode_audit.pack_verified(
        src_path, None, out_o, out_proof,
        fn_name="v_verify_selfhost18_elf64",
        target=arch, c_abi=True, verifier="both",
        stores=[VER, TASKS, os.path.join(ROOT, "std")],
    )
    return arch, out_o, res


def _run_mini_verifier_native_oracle(mini_elf, top_sym, td):
    """Execute the Stage-18-verified `verifier_mini_farkas.o` binary live on host silicon."""
    parsed = ode_audit.parse_elf64(mini_elf)
    tsec = parsed["by_name"][".text"][0]
    code = bytearray(mini_elf[tsec["offset"]:tsec["offset"] + tsec["size"]])
    syms = parsed["symbols"]
    top_off = [s["value"] for s in syms if s["name"] == top_sym][0]
    for rsec in parsed["by_name"].get(".rela.text") or []:
        rd = mini_elf[rsec["offset"]:rsec["offset"] + rsec["size"]]
        for off in range(0, len(rd), 24):
            r_off, r_info, r_add = struct.unpack_from("<QQq", rd, off)
            s_idx, r_type = r_info >> 32, r_info & 0xFFFFFFFF
            tgt = syms[s_idx]["value"]
            if IS_LINUX_X86:
                rel32 = (tgt + r_add) - r_off
                struct.pack_into("<i", code, r_off, rel32)
            else:
                disp26 = ((tgt - r_off) >> 2) & 0x03FFFFFF
                w = struct.unpack_from("<I", code, r_off)[0]
                struct.pack_into("<I", code, r_off, (w & 0xFC000000) | disp26)
    f_code = os.path.join(td, "mini_ver_code.bin")
    with open(f_code, "wb") as f:
        f.write(code)
    c_src = os.path.join(td, "mini_ver_oracle.c")
    bin_p = os.path.join(td, "mini_ver_oracle")
    with open(c_src, "w", encoding="utf-8") as f:
        f.write("""#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#ifdef __APPLE__
#include <pthread.h>
#include <libkern/OSCacheControl.h>
#endif
static void *load_exec(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); exit(2); }
    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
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
typedef uint64_t (*fn_mini_t)(const uint8_t *, uint64_t, const uint8_t *, uint64_t);
static void wr32(uint8_t *b, size_t off, uint32_t v) {
    b[off] = (uint8_t)(v & 255); b[off+1] = (uint8_t)((v>>8)&255);
    b[off+2] = (uint8_t)((v>>16)&255); b[off+3] = (uint8_t)((v>>24)&255);
}
int main(int argc, char **argv) {
    uint8_t *m = (uint8_t *)load_exec(argv[1]);
    fn_mini_t fn = (fn_mini_t)(m + strtoull(argv[2], NULL, 10));
    uint8_t elf[256] = {0};
    elf[0]=127; elf[1]='E'; elf[2]='L'; elf[3]='F'; elf[4]=2; elf[5]=1; elf[6]=1;
    elf[16]=1; elf[18]=62; wr32(elf, 40, 64); elf[60]=3;
    uint8_t cert[72] = {0};
    wr32(cert, 0, 3);
    wr32(cert, 4, 170);
    wr32(cert, 8, 1); wr32(cert, 12, 2); wr32(cert, 16, 4);
    wr32(cert, 40, 10); wr32(cert, 44, 20); wr32(cert, 48, 30);
    if (fn(elf, 256, cert, 72) != 1) return 10;
    elf[18] = 183;
    if (fn(elf, 256, cert, 72) != 1) return 11;
    elf[0] = 0;
    if (fn(elf, 256, cert, 72) != 0) return 12;
    elf[0] = 127;
    if (fn(elf, 63, cert, 72) != 0) return 13;
    if (fn(elf, 255, cert, 72) != 0) return 14;
    elf[18] = 99;
    if (fn(elf, 256, cert, 72) != 0) return 15;
    elf[18] = 62;
    wr32(cert, 4, 171);
    if (fn(elf, 256, cert, 72) != 0) return 16;
    wr32(cert, 4, 170); wr32(cert, 0, 0);
    if (fn(elf, 256, cert, 72) != 0) return 17;
    wr32(cert, 0, 9);
    if (fn(elf, 256, cert, 72) != 0) return 18;
    wr32(cert, 0, 3);
    if (fn(elf, 256, cert, 71) != 0) return 19;
    printf("MINI_VERIFIER_ORACLE_OK 10/10\\n");
    return 0;
}
""")
    cc = "clang" if IS_MAC_ARM else "gcc"
    r = subprocess.run([cc, "-O2", c_src, "-o", bin_p], capture_output=True, text=True)
    assert r.returncode == 0, f"mini oracle cc failed: {r.stderr}"
    r2 = subprocess.run([bin_p, f_code, str(top_off)], capture_output=True, text=True)
    assert r2.returncode == 0 and "MINI_VERIFIER_ORACLE_OK 10/10" in r2.stdout, f"mini oracle failed: {r2.stdout}\n{r2.stderr}"


def _state_reg_row_off(bundle_bytes, fi, si, reg_idx):
    tbl_off = struct.unpack_from("<I", bundle_bytes, 16)[0]
    p_off, _, s_off, _ = struct.unpack_from("<4I", bundle_bytes, tbl_off + fi * 64 + 20)
    rows_off = struct.unpack_from("<I", bundle_bytes, p_off + 24)[0]
    reg_row = struct.unpack_from("<I", bundle_bytes, s_off + si * 64 + 8)[0]
    return s_off + rows_off + (reg_row + reg_idx) * 512


class TestVerifierStage18(unittest.TestCase):
    """End-to-end dual-ISA + native-silicon self-hosting suite for Verifier Stage 18."""

    def test_stage18_dual_verify_and_native_selfhost_audit(self):
        with tempfile.TemporaryDirectory(prefix="stage18_") as td:
            pack_jobs = [
                (STAGE18_SRC, "x86_64", os.path.join(td, "s18_x86.o"), os.path.join(td, "s18_x86.proof")),
                (STAGE18_SRC, "arm64", os.path.join(td, "s18_arm.o"), os.path.join(td, "s18_arm.proof")),
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                packed = dict((a, (o, r)) for a, o, r in pool.map(_pack_stage18_arch, pack_jobs))

            for arch in ("x86_64", "arm64"):
                _, res = packed[arch]
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], EXPECTED_STAGE18_CONTRACT)
                self.assertEqual(res["coverage"]["hooks"], 0)
                self.assertEqual(res["coverage"]["undef_symbols"], 0)
                self.assertEqual(res["coverage"]["extra_exec_sections"], 0)
            self.assertEqual(packed["x86_64"][1]["symbol"], packed["arm64"][1]["symbol"])

            for arch in ("x86_64", "arm64"):
                mr = ode_audit.pack_verified(
                    MINI_VERIFIER_SRC, None,
                    os.path.join(td, f"mini_{arch}.o"), os.path.join(td, f"mini_{arch}.proof"),
                    fn_name="v_mini_verifier", target=arch, c_abi=True, verifier="both",
                )
                self.assertEqual(mr["verdict"], "shown", f"mini {arch}: {mr}")
                self.assertEqual(mr["contract_b32"], EXPECTED_MINI_VERIFIER_CONTRACT)

            if not (IS_LINUX_X86 or IS_MAC_ARM):
                self.skipTest("Native Stage-18 execution requires Linux x86-64 or macOS arm64")

            host_obj = packed["x86_64"][0] if IS_LINUX_X86 else packed["arm64"][0]
            host_is_x86 = 1 if IS_LINUX_X86 else 0
            cases = []
            host_mini_elf, host_mini_top = None, None

            for is_x86, tag in ((0, "arm64"), (1, "x86_64")):
                elf_s, prf_s, exp_s, (bs, cs, ts, ms) = _build_shl_ct_edge_subject(is_x86, td)
                cases.append((f"pos_shl_ct_edge_{tag}", elf_s, prf_s, exp_s, 1))

                elf_op = bytearray(elf_s)
                tsec = ode_audit.parse_elf64(elf_s)["by_name"][".text"][0]
                toff, tsz = tsec["offset"], tsec["size"]
                shl_irs = [i for i, x in enumerate(ms["fn_metas"][0]["insns"]) if x[0] == OP_SHL_IMM]
                self.assertGreaterEqual(len(shl_irs), 5)
                shl8_ir = [i for i in shl_irs if ms["fn_metas"][0]["insns"][i][3] == 8][0]
                if is_x86 == 0:
                    w_idx = shl8_ir // 2
                    elf_op[toff + w_idx * 4 + 3] ^= 0x10
                else:
                    code_s = bytes(elf_op[toff:toff + tsz])
                    px = 0
                    for _k in range(shl8_ir):
                        px += _x86_ilen18(code_s, px)
                    elf_op[toff + px + 1] ^= 0x04
                cases.append((f"neg_shl_opcode_tamper_{tag}", bytes(elf_op), prf_s, exp_s, 0))

                elf_im = bytearray(elf_s)
                if is_x86 == 0:
                    w_idx = shl8_ir // 2
                    w = struct.unpack_from("<I", elf_im, toff + w_idx * 4)[0]
                    immr, imms = (w >> 16) & 0x3F, (w >> 10) & 0x3F
                    w2 = (w & ~(0x3F << 16) & ~(0x3F << 10)) | (((immr - 1) & 0x3F) << 16) | (((imms - 1) & 0x3F) << 10)
                    struct.pack_into("<I", elf_im, toff + w_idx * 4, w2)
                else:
                    code_s = bytes(elf_im[toff:toff + tsz])
                    px = 0
                    for _k in range(shl8_ir):
                        px += _x86_ilen18(code_s, px)
                    elf_im[toff + px + 3] = 9
                cases.append((f"neg_shl_imm_tamper_{tag}", bytes(elf_im), prf_s, exp_s, 0))

                bs_rc = bytearray(bs)
                shl8_si = [i for i, nd in enumerate(ms["fn_metas"][0]["nodes"]) if nd["pc"] == shl8_ir][0]
                shl8_nd = ms["fn_metas"][0]["nodes"][shl8_si]
                dst_r = ms["fn_metas"][0]["insns"][shl8_ir][1]
                vx = 2 if is_x86 else 1
                rc_off = _state_reg_row_off(bs_rc, 0, shl8_nd["succ0"], dst_r) + vx * 16
                self.assertEqual(_read_cell95(bs_rc, rc_off), 256)
                _write_cell95(bs_rc, rc_off, 255)
                cases.append((f"neg_shl_row_coeff_tamper_{tag}", elf_s, pack_stage16_proof_container(bytes(bs_rc), cs, ts), exp_s, 0))

                tbl_o = struct.unpack_from("<I", bs, 16)[0]
                s_off_s = struct.unpack_from("<I", bs, tbl_o + 28)[0]
                for cname, foff in (("cert0", 32), ("cert1", 36)):
                    bs_c = _patch_u32(bs, s_off_s + shl8_si * 64 + foff, 0)
                    cases.append((f"neg_shl_{cname}_tamper_{tag}", elf_s, pack_stage16_proof_container(bs_c, cs, ts), exp_s, 0))

                shl16_ir = [i for i in shl_irs if ms["fn_metas"][0]["insns"][i][3] == 16][0]
                shl16_si = [i for i, nd in enumerate(ms["fn_metas"][0]["nodes"]) if nd["pc"] == shl16_ir][0]
                shl16_succ = ms["fn_metas"][0]["nodes"][shl16_si]["succ0"]
                dst16 = ms["fn_metas"][0]["insns"][shl16_ir][1]
                st_off_s = struct.unpack_from("<I", ts, 16 + 12)[0]
                old_pm = struct.unpack_from("<I", ts, st_off_s + shl16_succ * 16)[0]
                self.assertEqual((old_pm >> dst16) & 1, 0)
                ts_pub = _patch_u32(ts, st_off_s + shl16_succ * 16, old_pm | (1 << dst16))
                cases.append((f"neg_shl_pub_forge_{tag}", elf_s, pack_stage16_proof_container(bs, cs, ts_pub), exp_s, 0))

                bs_fv = _patch_u32(bs, s_off_s + shl8_nd["succ0"] * 64 + 20, 1)
                cases.append((f"neg_shl_flags_forge_{tag}", elf_s, pack_stage16_proof_container(bs_fv, cs, ts), exp_s, 0))

                elf_m, prf_m, exp_m, top_m, (bm, cm, tm, mm) = _build_mini_verifier_subject(is_x86, td)
                cases.append((f"pos_mini_verifier_{tag}", elf_m, prf_m, exp_m, 1))
                if is_x86 == host_is_x86:
                    host_mini_elf, host_mini_top = elf_m, top_m

                elf_mt = bytearray(elf_m)
                mparsed = ode_audit.parse_elf64(elf_m)
                mtsec = mparsed["by_name"][".text"][0]
                h1_sym = [s for s in mparsed["symbols"] if s["name"] == "h1"][0]
                elf_mt[mtsec["offset"] + h1_sym["value"] + 8] ^= 0x01
                cases.append((f"neg_mini_text_tamper_{tag}", bytes(elf_mt), prf_m, exp_m, 0))

                elf_mr = bytearray(elf_m)
                rsec = mparsed["by_name"][".rela.text"][0]
                r_off0, r_info0, r_add0 = struct.unpack_from("<QQq", elf_mr, rsec["offset"])
                struct.pack_into("<Q", elf_mr, rsec["offset"] + 8, ((r_info0 >> 32) ^ 1) << 32 | (r_info0 & 0xFFFFFFFF))
                cases.append((f"neg_mini_rela_tamper_{tag}", bytes(elf_mr), prf_m, exp_m, 0))

                exp_m_bad = _patch_u32(exp_m, 36, 0)
                cases.append((f"neg_mini_contract_tamper_{tag}", elf_m, prf_m, exp_m_bad, 0))

                elf_ms = bytearray(elf_m)
                h1_insns = mm["fn_metas"][1]["insns"]
                loop_shl_ir = [i for i, x in enumerate(h1_insns) if x[0] == OP_SHL_IMM and x[3] == 2][-1]
                h1_off = mtsec["offset"] + h1_sym["value"]
                if is_x86 == 0:
                    w_i = loop_shl_ir // 2
                    elf_ms[h1_off + w_i * 4 + 2] ^= 0x01
                else:
                    h1_code = bytes(elf_ms[h1_off:h1_off + h1_sym["size"]])
                    px = 0
                    for _k in range(loop_shl_ir):
                        px += _x86_ilen18(h1_code, px)
                    elf_ms[h1_off + px + 3] = 3
                cases.append((f"neg_mini_shl_loop_tamper_{tag}", bytes(elf_ms), prf_m, exp_m, 0))

            summary = _run_native_cases(host_obj, packed["x86_64"][1]["symbol"], cases, td)
            self.assertIn(f"{len(cases)}/{len(cases)} fails=0", summary, summary)

            _run_mini_verifier_native_oracle(host_mini_elf, host_mini_top, td)


if __name__ == "__main__":
    unittest.main()
